/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MinorDecomp.Flpsz.RegretCycles

/-!
# `[FLPSZ]` Regret Shortcut Extraction, Flap Expansion, and Cost-Decreasing Rerouting

This file proves the three technical ingredients of `[FLPSZ, Claim 11.3]`:
1. `FlpszInstance.exists_regret_shortcut_chord`: given a regret cycle `D` whose regret path `D.Q`
   hits a vertex `v_hit = D.Q[k_hit]` on the far side of an oriented column `P_cut` (`c_cut`),
   extracts indices `0 < p_idx < k_hit < q_idx < D.Q.length` and a simple subpath `R` of `P_cut`
   (or `P_cut.reverse`) from `D.Q[p_idx]` to `D.Q[q_idx]` whose internal vertices lie in
   `InStrictInner D.C` and in `vacantRow q ℓ d₁ α` of quadrant `y`.
2. `FlpszInstance.expand_plane_walk_to_G`: lifts any simple path `R` in `I.D.plane` staying in
   `W.verts` to a walk `R_G` in `I.G.graph` (avoiding `I.A`) whose vertices all lie in `R.support`
   or in `I.D.interior F` for flaps `F` having two distinct ports in `R.support`.
3. `FlpszInstance.reroute_witness_decreases_cost`: when every internal vertex of `R` avoids
   `(I.repWitness M).realization.verts`, rerouting `M` along `R_G` produces a valid witness `M_new`
   preserving `phi`, `(ℓ, d₁)`-terminal-freeness, `(ℓ, d₁, α)`-vacancy, crossing bounds, exterior
   vertices/edges outside `I.extRegion (W.frameBandVerts ℓ d₁)`, and strictly decreasing
   `regretCostOfWitness` under `costLt`.
-/

namespace MinorDecomp

namespace FlpszInstance

/-! ## Part 1: Walk & Planar Cycle Helpers -/

private theorem walk_support_zero' {V : Type*} {G : SimpleGraph V} {u v : V} (w : G.Walk u v) :
    w.support[0]'(by rw [SimpleGraph.Walk.length_support]; omega) = u := by
  cases w <;> rfl

private theorem walk_support_last' {V : Type*} {G : SimpleGraph V} {u v : V} (w : G.Walk u v) :
    w.support[w.length]'(by rw [SimpleGraph.Walk.length_support]; omega) = v := by
  have h := SimpleGraph.Walk.getLast_support w
  rw [List.getLast_eq_getElem] at h
  simpa only [SimpleGraph.Walk.length_support, Nat.add_sub_cancel] using h

private theorem walk_step_adj' {V : Type*} {G : SimpleGraph V} {u v : V}
    (w : G.Walk u v) (i : ℕ) (hi : i < w.length) :
    G.Adj (w.support[i]'(by rw [SimpleGraph.Walk.length_support]; omega))
          (w.support[i + 1]'(by rw [SimpleGraph.Walk.length_support]; omega)) := by
  induction w generalizing i with
  | nil => simp at hi
  | @cons x y z hxy rest ih =>
    cases i with
    | zero =>
      simp only [SimpleGraph.Walk.support_cons, List.getElem_cons_zero, List.getElem_cons_succ]
      rw [walk_support_zero' rest]; exact hxy
    | succ i' =>
      simp only [SimpleGraph.Walk.support_cons, List.getElem_cons_succ]
      exact ih i' (by simp at hi; omega)

private theorem walk_mem_edges_iff_adj_idx {V : Type*} {G : SimpleGraph V} {u v : V}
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
        rw [walk_support_zero' rest]
      · refine ⟨m + 1, by simp; omega, ?_⟩
        simp only [SimpleGraph.Walk.support_cons, List.getElem_cons_succ]
    · rintro ⟨m, hm, heq⟩
      cases m with
      | zero =>
        left
        simp only [SimpleGraph.Walk.support_cons, List.getElem_cons_zero, List.getElem_cons_succ] at heq
        rwa [walk_support_zero' rest] at heq
      | succ m' =>
        right
        simp only [SimpleGraph.Walk.support_cons, List.getElem_cons_succ] at heq
        exact ⟨m', by simp at hm; omega, heq⟩

/-- In a simple path `P`, any internal vertex `P[m]` (`0 < m < P.length`) has ONLY the two
incident edges `s(P[m-1], P[m])` and `s(P[m], P[m+1])` in `P.edges`. -/
private theorem path_incident_edges_of_internal {V : Type*} {G : SimpleGraph V} {u v : V}
    (P : G.Walk u v) (hP : P.IsPath) {m : ℕ} (hm0 : 0 < m) (hmL : m < P.length)
    {e : Sym2 V} (he : e ∈ P.edges)
    (hmem : P.support[m]'(by rw [SimpleGraph.Walk.length_support]; omega) ∈ e) :
    e = s(P.support[m - 1]'(by rw [SimpleGraph.Walk.length_support]; omega),
          P.support[m]'(by rw [SimpleGraph.Walk.length_support]; omega)) ∨
    e = s(P.support[m]'(by rw [SimpleGraph.Walk.length_support]; omega),
          P.support[m + 1]'(by rw [SimpleGraph.Walk.length_support]; omega)) := by
  obtain ⟨k, hk, rfl⟩ := (walk_mem_edges_iff_adj_idx P e).mp he
  have hinj := List.nodup_iff_injective_getElem.mp hP.support_nodup
  rcases Sym2.mem_iff.mp hmem with h1 | h2
  · have hkm : m = k := Fin.mk.inj (hinj (a₁ := ⟨m, by rw [SimpleGraph.Walk.length_support]; omega⟩)
      (a₂ := ⟨k, by rw [SimpleGraph.Walk.length_support]; omega⟩) h1)
    subst hkm; exact Or.inr rfl
  · have hkm : m = k + 1 := Fin.mk.inj (hinj (a₁ := ⟨m, by rw [SimpleGraph.Walk.length_support]; omega⟩)
      (a₂ := ⟨k + 1, by rw [SimpleGraph.Walk.length_support]; omega⟩) h2)
    left
    have h1 : P.support[k]'(by rw [SimpleGraph.Walk.length_support]; omega) =
        P.support[m - 1]'(by rw [SimpleGraph.Walk.length_support]; omega) := by congr 1; omega
    have h2' : P.support[k + 1]'(by rw [SimpleGraph.Walk.length_support]; omega) =
        P.support[m]'(by rw [SimpleGraph.Walk.length_support]; omega) := by congr 1; omega
    rw [h1, h2']

private theorem lift_walk_le {V : Type*} {G₁ G₂ : SimpleGraph V} (hle : G₁ ≤ G₂)
    {u v : V} (p : G₁.Walk u v) :
    ∃ p' : G₂.Walk u v, p'.support = p.support ∧ p'.edges = p.edges ∧ p'.length = p.length := by
  induction p with
  | nil => exact ⟨.nil, rfl, rfl, rfl⟩
  | @cons a b c hab rest ih =>
    obtain ⟨p', hs, he, hl⟩ := ih
    exact ⟨.cons (hle hab) p', by simp [hs], by simp [he], by simp [hl]⟩

private theorem walk_verts_sub_T' {T : FinSimpleGraph} {u v : ℕ}
    (p : T.adj.Walk u v) (hu : u ∈ T.verts) : ∀ z ∈ p.support, z ∈ T.verts := by
  induction p with
  | nil =>
    intro z hz; simp only [SimpleGraph.Walk.support_nil, List.mem_singleton] at hz; rwa [hz]
  | @cons a b c hab rest ih =>
    intro z hz
    rw [SimpleGraph.Walk.support_cons, List.mem_cons] at hz
    rcases hz with rfl | hz
    · exact hu
    · exact ih (T.adj_verts a b hab).2 z hz

/-- Monotonicity of `InStrictInner` under `InsideFlag` inclusion! -/
private theorem inStrictInner_of_insideFlag_sub (Γ : PlaneGraph)
    {H C : List (Fin Γ.map.F)} (hH : Γ.IsRealCycle H) (hC : Γ.IsRealCycle C)
    (hsub : ∀ f, Γ.InsideFlag H f → Γ.InsideFlag C f)
    {x : ℕ} (hx : Γ.InStrictInner H x) : Γ.InStrictInner C x := by
  rcases hx with ⟨hxv, hxnotH, f₀, hlf₀, hf₀_inH⟩
  have hnotC : ¬ Γ.OnCycleVert C x := by
    rintro ⟨c, hc, hlc⟩
    have htwo := Map.cycle_two_sides Γ.map_valid.1.1 Γ.map_sphere hC.1
    rcases htwo.2.2 c hc Γ.outerFace with hout | hout
    · exact (hsub c (Γ.inStrictInner_forall hH.1 ⟨hxv, hxnotH, f₀, hlf₀, hf₀_inH⟩ hlc)) hout
    · have hl2 : Γ.map.lab (Γ.map.t2 c) = some x := (Γ.map_valid.1.2.1 c).2.trans hlc
      exact (hsub (Γ.map.t2 c) (Γ.inStrictInner_forall hH.1 ⟨hxv, hxnotH, f₀, hlf₀, hf₀_inH⟩ hl2)) hout
  exact ⟨hxv, hnotC, f₀, hlf₀, hsub f₀ hf₀_inH⟩

/-- Helper: if two real cycles `H, H'` have the exact same edges (`vCycleHasEdge`), they have the
exact same `InsideFlag`! -/
private theorem insideFlag_iff_of_same_edges (Γ : PlaneGraph)
    {L L' : List ℕ} {H H' : List (Fin Γ.map.F)}
    (_hL : Γ.IsVertexCycle L) (_hL' : Γ.IsVertexCycle L')
    (hH : Γ.IsRealCycle H) (hH' : Γ.IsRealCycle H')
    (hHlen : H.length = L.length)
    (hHlab : ∀ (i : ℕ) (hi : i < L.length), Γ.map.lab (H[i]'(hHlen.symm ▸ hi)) = some (L[i]'hi))
    (hH'len : H'.length = L'.length)
    (hH'lab : ∀ (i : ℕ) (hi : i < L'.length), Γ.map.lab (H'[i]'(hH'len.symm ▸ hi)) = some (L'[i]'hi))
    (hedges : ∀ e, PlaneGraph.vCycleHasEdge L e ↔ PlaneGraph.vCycleHasEdge L' e) :
    ∀ f, Γ.InsideFlag H f ↔ Γ.InsideFlag H' f := by
  intro f
  constructor
  · exact Γ.insideFlag_subset_of_edges_on_or_inside fun z hz => by
      left
      obtain ⟨e, heL, hfz⟩ := (Γ.onCycle_iff_vCycleHasEdge hH hHlen hHlab z).mp hz
      exact (Γ.onCycle_iff_vCycleHasEdge hH' hH'len hH'lab z).mpr ⟨e, (hedges e).mp heL, hfz⟩
  · exact Γ.insideFlag_subset_of_edges_on_or_inside fun z hz => by
      left
      obtain ⟨e, heL', hfz⟩ := (Γ.onCycle_iff_vCycleHasEdge hH' hH'len hH'lab z).mp hz
      exact (Γ.onCycle_iff_vCycleHasEdge hH hHlen hHlab z).mpr ⟨e, (hedges e).mpr heL', hfz⟩

/-- Helper for chord splitting: the outer cycle `L₂` (from `split_realCycle_by_chord`) has the
exact same vertex-cycle edges as `L' = A'.support.dropLast ++ P_plane.support.dropLast` where
`A' = p1 ++ γ ++ p2`. -/
private theorem chord_split_edges_eq {Γ : PlaneGraph} {u v : ℕ}
    (A : Γ.adj.Walk u v) (P_plane : Γ.adj.Walk v u)
    (hPp_pos : 1 ≤ P_plane.length)
    {L L₂ L' : List ℕ} {i₁ i₂ : ℕ}
    (hL_eq : L = A.support.dropLast ++ P_plane.support.dropLast)
    (hLlen_eq : L.length = A.length + P_plane.length)
    (hi1_0 : 0 < i₁) (hi12 : i₁ < i₂) (hi2_L : i₂ < A.length)
    (hLi1 : L[i₁]'(by omega) = A.support[i₁]'(by rw [SimpleGraph.Walk.length_support]; omega))
    (hLi2 : L[i₂]'(by omega) = A.support[i₂]'(by rw [SimpleGraph.Walk.length_support]; omega))
    (γ : Γ.adj.Walk (A.support[i₁]'(by rw [SimpleGraph.Walk.length_support]; omega))
                    (A.support[i₂]'(by rw [SimpleGraph.Walk.length_support]; omega)))
    (hγ_len : 1 ≤ γ.length)
    (γL : Γ.adj.Walk (L[i₁]'(by omega)) (L[i₂]'(by omega)))
    (hγL_eq : γL = γ.copy hLi1.symm hLi2.symm)
    (hL2_len : L₂.length = L.length - (i₂ - i₁) + γL.length)
    (hL2_arc : ∀ (i : ℕ) (hi : i < L.length - (i₂ - i₁)),
      L₂[i]'(by omega) = L[(i₂ + i) % L.length]'(Nat.mod_lt _ (by omega)))
    (hL2_γ : ∀ (i : ℕ) (hi : i < γL.length),
      L₂[L.length - (i₂ - i₁) + i]'(by omega) = γL.support[i]'(by rw [SimpleGraph.Walk.length_support]; omega))
    (p1 : Γ.adj.Walk u (A.support[i₁]'(by rw [SimpleGraph.Walk.length_support]; omega)))
    (p2 : Γ.adj.Walk (A.support[i₂]'(by rw [SimpleGraph.Walk.length_support]; omega)) v)
    (hp1_eq : p1 = (walkSlice A 0 i₁ (Nat.zero_le _) (by omega)).2.2.copy
      ((walkSlice_fst A 0 i₁ (Nat.zero_le _) (by omega)).trans (walk_support_zero' A))
      (walkSlice_snd A 0 i₁ (Nat.zero_le _) (by omega)))
    (hp2_eq : p2 = (walkSlice A i₂ A.length (by omega) le_rfl).2.2.copy
      (walkSlice_fst A i₂ A.length (by omega) le_rfl)
      ((walkSlice_snd A i₂ A.length (by omega) le_rfl).trans (walk_support_last' A)))
    (hL'_edges : ∀ e, PlaneGraph.vCycleHasEdge L' e ↔ e ∈ (p1.append (γ.append p2)).edges ∨ e ∈ P_plane.edges) :
    ∀ e, PlaneGraph.vCycleHasEdge L' e ↔ PlaneGraph.vCycleHasEdge L₂ e := by
  subst hγL_eq hp1_eq hp2_eq
  have hlenA := SimpleGraph.Walk.length_support A
  have hL₂_iff : ∀ e, PlaneGraph.vCycleHasEdge L₂ e ↔
      (∃ (k : ℕ) (hk : k < L.length - (i₂ - i₁)),
        e = s(L[(i₂ + k) % L.length]'(Nat.mod_lt _ (by omega)),
              L[(i₂ + k + 1) % L.length]'(Nat.mod_lt _ (by omega)))) ∨
      e ∈ γ.edges := by
    intro e
    have hlenγL : (γ.copy hLi1.symm hLi2.symm).length = γ.length := by simp
    constructor
    · rintro ⟨j, hj, rfl⟩
      by_cases hj1 : j < L.length - (i₂ - i₁)
      · by_cases hj_last : j + 1 < L.length - (i₂ - i₁)
        · left
          refine ⟨j, hj1, ?_⟩
          rw [hL2_arc j hj1]
          have hmod : (j + 1) % L₂.length = j + 1 := Nat.mod_eq_of_lt (by omega)
          have hget1 : L₂[(j + 1) % L₂.length]'(Nat.mod_lt _ (by omega)) = L₂[j + 1]'(by omega) := by congr 1
          rw [hget1, hL2_arc (j + 1) hj_last]; congr 1
        · left
          refine ⟨j, hj1, ?_⟩
          rw [hL2_arc j hj1]
          have hmod : (j + 1) % L₂.length = j + 1 := Nat.mod_eq_of_lt (by omega)
          have hget1 : L₂[(j + 1) % L₂.length]'(Nat.mod_lt _ (by omega)) =
              L₂[(L.length - (i₂ - i₁)) + 0]'(by omega) := by congr 1; omega
          rw [hget1, hL2_γ 0 (by omega)]
          have h0γ : (γ.copy hLi1.symm hLi2.symm).support[0]'(by rw [SimpleGraph.Walk.length_support]; omega) = L[i₁]'(by omega) :=
            walk_support_zero' _
          rw [h0γ]
          have hmod2 : (i₂ + j + 1) % L.length = i₁ := by
            have hsum : i₂ + j + 1 = i₁ + L.length := by omega
            rw [hsum, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
          congr 1; congr 1; exact hmod2.symm
      · right
        have hsub : j - (L.length - (i₂ - i₁)) < γ.length := by omega
        rw [walk_mem_edges_iff_adj_idx]
        refine ⟨j - (L.length - (i₂ - i₁)), hsub, ?_⟩
        have hget0 : L₂[j]'hj = L₂[(L.length - (i₂ - i₁)) + (j - (L.length - (i₂ - i₁)))]'(by omega) := by
          congr 1; omega
        rw [hget0, hL2_γ (j - (L.length - (i₂ - i₁))) (by omega)]
        have hcopy0 : (γ.copy hLi1.symm hLi2.symm).support[j - (L.length - (i₂ - i₁))]'(by rw [SimpleGraph.Walk.length_support]; omega) =
            γ.support[j - (L.length - (i₂ - i₁))]'(by rw [SimpleGraph.Walk.length_support γ]; omega) := by
          simp [SimpleGraph.Walk.support_copy]
        rw [hcopy0]
        by_cases hlast : j + 1 < L₂.length
        · have hget1 : L₂[(j + 1) % L₂.length]'(Nat.mod_lt _ (by omega)) =
              L₂[(L.length - (i₂ - i₁)) + (j - (L.length - (i₂ - i₁)) + 1)]'(by omega) := by
            congr 1; rw [Nat.mod_eq_of_lt hlast]; omega
          rw [hget1, hL2_γ (j - (L.length - (i₂ - i₁)) + 1) (by omega)]
          simp [SimpleGraph.Walk.support_copy]
        · have hmod0 : (j + 1) % L₂.length = 0 := by
            have : j + 1 = L₂.length := by omega
            rw [this, Nat.mod_self]
          have hget1 : L₂[(j + 1) % L₂.length]'(Nat.mod_lt _ (by omega)) = L₂[0]'(by omega) := by congr 1
          rw [hget1, hL2_arc 0 (by omega)]
          have hmod2 : (i₂ + 0) % L.length = i₂ := Nat.mod_eq_of_lt (by omega)
          have hlastγ : γ.support[j - (L.length - (i₂ - i₁)) + 1]'(by rw [SimpleGraph.Walk.length_support γ]; omega) =
              L[i₂]'(by omega) := by
            have h1 : γ.support[j - (L.length - (i₂ - i₁)) + 1]'(by rw [SimpleGraph.Walk.length_support γ]; omega) =
                γ.support[γ.length]'(by rw [SimpleGraph.Walk.length_support γ]; omega) := by congr 1; omega
            exact h1.trans ((walk_support_last' γ).trans hLi2.symm)
          rw [hlastγ]; congr 1; congr 1
    · rintro (⟨k, hk, rfl⟩ | heγ)
      · refine ⟨k, by omega, ?_⟩
        rw [hL2_arc k hk]
        by_cases hk1 : k + 1 < L.length - (i₂ - i₁)
        · have hget1 : L₂[(k + 1) % L₂.length]'(Nat.mod_lt _ (by omega)) = L₂[k + 1]'(by omega) := by
            congr 1; exact Nat.mod_eq_of_lt (by omega)
          rw [hget1, hL2_arc (k + 1) hk1]; congr 1
        · have hget1 : L₂[(k + 1) % L₂.length]'(Nat.mod_lt _ (by omega)) =
              L₂[(L.length - (i₂ - i₁)) + 0]'(by omega) := by
            congr 1; rw [Nat.mod_eq_of_lt (by omega)]; omega
          rw [hget1, hL2_γ 0 (by omega), walk_support_zero' _]
          have hmod2 : (i₂ + k + 1) % L.length = i₁ := by
            have hsum : i₂ + k + 1 = i₁ + L.length := by omega
            rw [hsum, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
          congr 1; congr 1
      · obtain ⟨t, ht, rfl⟩ := (walk_mem_edges_iff_adj_idx γ e).mp heγ
        refine ⟨(L.length - (i₂ - i₁)) + t, by omega, ?_⟩
        rw [hL2_γ t (by omega)]
        have hcopy0 : (γ.copy hLi1.symm hLi2.symm).support[t]'(by rw [SimpleGraph.Walk.length_support]; omega) =
            γ.support[t]'(by rw [SimpleGraph.Walk.length_support γ]; omega) := by
          simp [SimpleGraph.Walk.support_copy]
        rw [hcopy0]
        by_cases ht1 : t + 1 < γ.length
        · have hget1 : L₂[((L.length - (i₂ - i₁)) + t + 1) % L₂.length]'(Nat.mod_lt _ (by omega)) =
              L₂[(L.length - (i₂ - i₁)) + (t + 1)]'(by omega) := by
            congr 1; rw [Nat.mod_eq_of_lt (by omega)]; omega
          rw [hget1, hL2_γ (t + 1) (by omega)]; simp [SimpleGraph.Walk.support_copy]
        · have hmod0 : ((L.length - (i₂ - i₁)) + t + 1) % L₂.length = 0 := by
            have : (L.length - (i₂ - i₁)) + t + 1 = L₂.length := by omega
            rw [this, Nat.mod_self]
          have hget1 : L₂[((L.length - (i₂ - i₁)) + t + 1) % L₂.length]'(Nat.mod_lt _ (by omega)) = L₂[0]'(by omega) := by
            congr 1
          rw [hget1, hL2_arc 0 (by omega)]
          have hmod2 : (i₂ + 0) % L.length = i₂ := Nat.mod_eq_of_lt (by omega)
          have hlastγ : γ.support[t + 1]'(by rw [SimpleGraph.Walk.length_support γ]; omega) =
              L[i₂]'(by omega) := by
            have h1 : γ.support[t + 1]'(by rw [SimpleGraph.Walk.length_support γ]; omega) =
                γ.support[γ.length]'(by rw [SimpleGraph.Walk.length_support γ]; omega) := by congr 1; omega
            exact h1.trans ((walk_support_last' γ).trans hLi2.symm)
          rw [hlastγ]; congr 1; congr 1; exact hmod2.symm
  have harc_iff : ∀ e, (∃ (k : ℕ) (hk : k < L.length - (i₂ - i₁)),
        e = s(L[(i₂ + k) % L.length]'(Nat.mod_lt _ (by omega)),
              L[(i₂ + k + 1) % L.length]'(Nat.mod_lt _ (by omega)))) ↔
      e ∈ ((walkSlice A 0 i₁ (Nat.zero_le _) (by omega)).2.2.copy
            ((walkSlice_fst A 0 i₁ (Nat.zero_le _) (by omega)).trans (walk_support_zero' A))
            (walkSlice_snd A 0 i₁ (Nat.zero_le _) (by omega))).edges ∨
      e ∈ ((walkSlice A i₂ A.length (by omega) le_rfl).2.2.copy
            (walkSlice_fst A i₂ A.length (by omega) le_rfl)
            ((walkSlice_snd A i₂ A.length (by omega) le_rfl).trans (walk_support_last' A))).edges ∨
      e ∈ P_plane.edges := by
    intro e
    have hL_edge_at : ∀ (idx : ℕ) (hidx : idx < L.length),
        (∃ (_ : idx < A.length),
          s(L[idx]'hidx, L[(idx + 1) % L.length]'(Nat.mod_lt _ (by omega))) =
          s(A.support[idx]'(by omega), A.support[idx + 1]'(by omega))) ∨
        (∃ (_ : A.length ≤ idx),
          s(L[idx]'hidx, L[(idx + 1) % L.length]'(Nat.mod_lt _ (by omega))) =
          s(P_plane.support[idx - A.length]'(by rw [SimpleGraph.Walk.length_support]; omega),
            P_plane.support[idx - A.length + 1]'(by rw [SimpleGraph.Walk.length_support]; omega))) := by
      intro idx hidx
      have hdlA : A.support.dropLast.length = A.length := by
        rw [List.length_dropLast, SimpleGraph.Walk.length_support]; omega
      have hdlP : P_plane.support.dropLast.length = P_plane.length := by
        rw [List.length_dropLast, SimpleGraph.Walk.length_support]; omega
      have hgetL : ∀ (j : ℕ) (hj : j < L.length),
          L[j]'hj = if h : j < A.length then A.support[j]'(by omega)
            else P_plane.support[j - A.length]'(by rw [SimpleGraph.Walk.length_support]; omega) := by
        intro j hj
        have h1 : L[j]'hj = (A.support.dropLast ++ P_plane.support.dropLast)[j]'(by rw [← hL_eq]; exact hj) := by congr 1
        rw [h1]
        by_cases hjA : j < A.length
        · rw [dite_eq_left_of_eq_true (eq_true hjA), List.getElem_append_left (by rw [hdlA]; exact hjA)]
          exact List.getElem_dropLast (by rw [hdlA]; exact hjA)
        · rw [dite_eq_right_of_eq_false (eq_false hjA), List.getElem_append_right (by rw [hdlA]; omega)]
          have hsub : j - A.support.dropLast.length = j - A.length := by rw [hdlA]
          simpa only [hsub] using List.getElem_dropLast (xs := P_plane.support) (i := j - A.length) (by rw [hdlP]; omega)
      by_cases hA : idx < A.length
      · left; refine ⟨hA, ?_⟩
        rw [hgetL idx hidx, dite_eq_left_of_eq_true (eq_true hA)]
        have hmod : (idx + 1) % L.length = idx + 1 := Nat.mod_eq_of_lt (by omega)
        have hget1 : L[(idx + 1) % L.length]'(Nat.mod_lt _ (by omega)) = L[idx + 1]'(by omega) := by congr 1
        rw [hget1, hgetL (idx + 1) (by omega)]
        by_cases hA1 : idx + 1 < A.length
        · rw [dite_eq_left_of_eq_true (eq_true hA1)]
        · rw [dite_eq_right_of_eq_false (eq_false hA1)]
          have hsub0 : idx + 1 - A.length = 0 := by omega
          have h0P : P_plane.support[idx + 1 - A.length]'(by rw [SimpleGraph.Walk.length_support]; omega) = v := by
            have : P_plane.support[idx + 1 - A.length]'(by rw [SimpleGraph.Walk.length_support]; omega) =
                P_plane.support[0]'(by rw [SimpleGraph.Walk.length_support]; omega) := by congr 1
            exact this.trans (walk_support_zero' P_plane)
          have hLA : A.support[idx + 1]'(by omega) = v := by
            have : A.support[idx + 1]'(by omega) = A.support[A.length]'(by omega) := by congr 1; omega
            exact this.trans (walk_support_last' A)
          rw [h0P, hLA]
      · right; refine ⟨by omega, ?_⟩
        rw [hgetL idx hidx, dite_eq_right_of_eq_false (eq_false hA)]
        by_cases hlast : idx + 1 < L.length
        · have hget1 : L[(idx + 1) % L.length]'(Nat.mod_lt _ (by omega)) = L[idx + 1]'hlast := by
            congr 1; exact Nat.mod_eq_of_lt hlast
          rw [hget1, hgetL (idx + 1) hlast, dite_eq_right_of_eq_false (eq_false (by omega))]
          congr 1; congr 1; omega
        · have hmod0 : (idx + 1) % L.length = 0 := by
            have hEq : idx + 1 = L.length := by omega
            rw [hEq, Nat.mod_self]
          have hget1 : L[(idx + 1) % L.length]'(Nat.mod_lt _ (by omega)) = L[0]'(by omega) := by congr 1
          rw [hget1, hgetL 0 (by omega), dite_eq_left_of_eq_true (eq_true (by omega)), walk_support_zero' A]
          have hLP : P_plane.support[idx - A.length + 1]'(by rw [SimpleGraph.Walk.length_support]; omega) = u := by
            have : P_plane.support[idx - A.length + 1]'(by rw [SimpleGraph.Walk.length_support]; omega) =
                P_plane.support[P_plane.length]'(by rw [SimpleGraph.Walk.length_support]; omega) := by congr 1; omega
            exact this.trans (walk_support_last' P_plane)
          rw [hLP]
    let sl1 := walkSlice A 0 i₁ (Nat.zero_le _) (by omega)
    let sl2 := walkSlice A i₂ A.length (by omega) le_rfl
    have hp1_edges_iff : e ∈ (sl1.2.2.copy
          ((walkSlice_fst A 0 i₁ (Nat.zero_le _) (by omega)).trans (walk_support_zero' A))
          (walkSlice_snd A 0 i₁ (Nat.zero_le _) (by omega))).edges ↔ ∃ (m : ℕ) (hm : m < i₁),
        e = s(A.support[m]'(by omega), A.support[m + 1]'(by omega)) := by
      simp only [SimpleGraph.Walk.edges_copy, walk_mem_edges_iff_adj_idx]
      have hlen1 : sl1.2.2.length = i₁ := by
        have h1 := SimpleGraph.Walk.length_support sl1.2.2
        have h2 : sl1.2.2.support.length = i₁ + 1 := by
          rw [walkSlice_support, List.length_take, List.length_drop, SimpleGraph.Walk.length_support]; omega
        omega
      have hget1 : ∀ (t : ℕ) (ht : t ≤ i₁),
          sl1.2.2.support[t]'(by rw [SimpleGraph.Walk.length_support]; omega) = A.support[t]'(by omega) := by
        intro t ht
        have hsup := walkSlice_support A 0 i₁ (Nat.zero_le _) (by omega)
        have hlt : t < ((A.support.drop 0).take (i₁ - 0 + 1)).length := by
          rw [← hsup, SimpleGraph.Walk.length_support]; change t < sl1.2.2.length + 1; omega
        trans ((A.support.drop 0).take (i₁ - 0 + 1))[t]'hlt
        · congr 1
        · simp [List.getElem_take]
      constructor
      · rintro ⟨m, hm, rfl⟩
        have hm' : m < i₁ := by change m < sl1.2.2.length at hm; omega
        refine ⟨m, hm', ?_⟩
        rw [hget1 m (by omega), hget1 (m + 1) (by omega)]
      · rintro ⟨m, hm, rfl⟩
        refine ⟨m, show m < sl1.2.2.length by omega, ?_⟩
        rw [hget1 m (by omega), hget1 (m + 1) (by omega)]
    have hp2_edges_iff : e ∈ (sl2.2.2.copy
          (walkSlice_fst A i₂ A.length (by omega) le_rfl)
          ((walkSlice_snd A i₂ A.length (by omega) le_rfl).trans (walk_support_last' A))).edges ↔
        ∃ (m : ℕ) (hm : m < A.length), i₂ ≤ m ∧
        e = s(A.support[m]'(by omega), A.support[m + 1]'(by omega)) := by
      simp only [SimpleGraph.Walk.edges_copy, walk_mem_edges_iff_adj_idx]
      have hlen2 : sl2.2.2.length = A.length - i₂ := by
        have h1 := SimpleGraph.Walk.length_support sl2.2.2
        have h2 : sl2.2.2.support.length = A.length - i₂ + 1 := by
          rw [walkSlice_support, List.length_take, List.length_drop, SimpleGraph.Walk.length_support]; omega
        omega
      have hget2 : ∀ (t : ℕ) (ht : t ≤ A.length - i₂),
          sl2.2.2.support[t]'(by rw [SimpleGraph.Walk.length_support]; omega) = A.support[i₂ + t]'(by omega) := by
        intro t ht
        have hsup := walkSlice_support A i₂ A.length (by omega) le_rfl
        have hlt : t < ((A.support.drop i₂).take (A.length - i₂ + 1)).length := by
          rw [← hsup, SimpleGraph.Walk.length_support]; change t < sl2.2.2.length + 1; omega
        trans ((A.support.drop i₂).take (A.length - i₂ + 1))[t]'hlt
        · congr 1
        · simp only [List.getElem_take, List.getElem_drop]
      constructor
      · rintro ⟨m, hm, rfl⟩
        have hm' : m < A.length - i₂ := by change m < sl2.2.2.length at hm; omega
        refine ⟨i₂ + m, by omega, by omega, ?_⟩
        rw [hget2 m (by omega), hget2 (m + 1) (by omega)]; congr 1
      · rintro ⟨m, hm, hge, rfl⟩
        refine ⟨m - i₂, show m - i₂ < sl2.2.2.length by omega, ?_⟩
        rw [hget2 (m - i₂) (by omega), hget2 (m - i₂ + 1) (by omega)]
        congr 1 <;> [congr 1; congr 1] <;> omega
    rw [hp1_edges_iff, hp2_edges_iff, walk_mem_edges_iff_adj_idx P_plane]
    constructor
    · rintro ⟨k, hk, rfl⟩
      set idx := (i₂ + k) % L.length
      have hidx_lt : idx < L.length := Nat.mod_lt _ (by omega)
      have hnext_eq : (idx + 1) % L.length = (i₂ + k + 1) % L.length := by
        dsimp [idx]; rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
      have hstep : s(L[(i₂ + k) % L.length]'(Nat.mod_lt _ (by omega)),
                     L[(i₂ + k + 1) % L.length]'(Nat.mod_lt _ (by omega))) =
          s(L[idx]'hidx_lt, L[(idx + 1) % L.length]'(Nat.mod_lt _ (by omega))) := by
        congr 1; congr 1; exact hnext_eq.symm
      rw [hstep]
      rcases hL_edge_at idx hidx_lt with ⟨hA, heq⟩ | ⟨hP, heq⟩
      · rw [heq]
        by_cases hk1 : i₂ + k < L.length
        · have hidx_v : idx = i₂ + k := Nat.mod_eq_of_lt hk1
          right; left; exact ⟨idx, hA, by omega, rfl⟩
        · have hidx_v : idx = i₂ + k - L.length := by
            have hsub : i₂ + k = (i₂ + k - L.length) + L.length := by omega
            change (i₂ + k) % L.length = i₂ + k - L.length
            conv_lhs => rw [hsub]
            rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
          left; exact ⟨idx, by omega, rfl⟩
      · rw [heq]; right; right; exact ⟨idx - A.length, by omega, rfl⟩
    · rintro (⟨m, hm, rfl⟩ | ⟨m, hm, hge, rfl⟩ | ⟨m, hm, rfl⟩)
      · refine ⟨L.length - i₂ + m, by omega, ?_⟩
        have hmod1 : (i₂ + (L.length - i₂ + m)) % L.length = m := by
          have : i₂ + (L.length - i₂ + m) = m + L.length := by omega
          rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        have hmod2 : (i₂ + (L.length - i₂ + m) + 1) % L.length = (m + 1) % L.length := by
          have : i₂ + (L.length - i₂ + m) + 1 = (m + 1) + L.length := by omega
          rw [this, Nat.add_mod_right]
        have hstep : s(L[(i₂ + (L.length - i₂ + m)) % L.length]'(Nat.mod_lt _ (by omega)),
                       L[(i₂ + (L.length - i₂ + m) + 1) % L.length]'(Nat.mod_lt _ (by omega))) =
            s(L[m]'(by omega), L[(m + 1) % L.length]'(Nat.mod_lt _ (by omega))) := by
          congr 1 <;> [congr 1; congr 1]
        rw [hstep]
        rcases hL_edge_at m (by omega) with ⟨_, heq⟩ | ⟨hge, _⟩
        · exact heq.symm
        · omega
      · refine ⟨m - i₂, by omega, ?_⟩
        have hmod1 : (i₂ + (m - i₂)) % L.length = m := by
          have : i₂ + (m - i₂) = m := by omega
          rw [this, Nat.mod_eq_of_lt (by omega)]
        have hmod2 : (i₂ + (m - i₂) + 1) % L.length = (m + 1) % L.length :=
          congrArg (· % L.length) (by omega)
        have hstep : s(L[(i₂ + (m - i₂)) % L.length]'(Nat.mod_lt _ (by omega)),
                       L[(i₂ + (m - i₂) + 1) % L.length]'(Nat.mod_lt _ (by omega))) =
            s(L[m]'(by omega), L[(m + 1) % L.length]'(Nat.mod_lt _ (by omega))) := by
          congr 1 <;> [congr 1; congr 1]
        rw [hstep]
        rcases hL_edge_at m (by omega) with ⟨_, heq⟩ | ⟨hge', _⟩
        · exact heq.symm
        · omega
      · refine ⟨A.length - i₂ + m, by omega, ?_⟩
        have hmod1 : (i₂ + (A.length - i₂ + m)) % L.length = A.length + m := by
          have : i₂ + (A.length - i₂ + m) = A.length + m := by omega
          rw [this, Nat.mod_eq_of_lt (by omega)]
        have hmod2 : (i₂ + (A.length - i₂ + m) + 1) % L.length = (A.length + m + 1) % L.length :=
          congrArg (· % L.length) (by omega)
        have hstep : s(L[(i₂ + (A.length - i₂ + m)) % L.length]'(Nat.mod_lt _ (by omega)),
                       L[(i₂ + (A.length - i₂ + m) + 1) % L.length]'(Nat.mod_lt _ (by omega))) =
            s(L[A.length + m]'(by omega), L[(A.length + m + 1) % L.length]'(Nat.mod_lt _ (by omega))) := by
          congr 1 <;> [congr 1; congr 1]
        rw [hstep]
        rcases hL_edge_at (A.length + m) (by omega) with ⟨hlt, _⟩ | ⟨_, heq⟩
        · omega
        · rw [heq]; congr 1 <;> [congr 1; congr 1] <;> omega
  intro e
  rw [hL'_edges e, hL₂_iff e, harc_iff e]
  simp only [SimpleGraph.Walk.edges_append, List.mem_append]; tauto

/-- Helper for chord splitting: splicing a chord `γ` (whose internal vertices avoid `Q.support`)
into `A` between `i₁ < i₂` preserves the strict ordering of vertices shared with `Q`. -/
private theorem chord_splice_preserves_order {Γ : PlaneGraph} {u v : ℕ}
    (A Q : Γ.adj.Walk u v) {i₁ i₂ : ℕ}
    (hi12 : i₁ < i₂) (hi2_L : i₂ < A.length)
    (γ : Γ.adj.Walk (A.support[i₁]'(by rw [SimpleGraph.Walk.length_support]; omega))
                    (A.support[i₂]'(by rw [SimpleGraph.Walk.length_support]; omega)))
    (hγ_p : γ.IsPath) (hγ_len : 1 ≤ γ.length)
    (hγ_int_disjQ : ∀ x ∈ γ.support.tail.dropLast, x ∉ Q.support)
    (p1 : Γ.adj.Walk u (A.support[i₁]'(by rw [SimpleGraph.Walk.length_support]; omega)))
    (p2 : Γ.adj.Walk (A.support[i₂]'(by rw [SimpleGraph.Walk.length_support]; omega)) v)
    (hp1_eq : p1 = (walkSlice A 0 i₁ (Nat.zero_le _) (by omega)).2.2.copy
      ((walkSlice_fst A 0 i₁ (Nat.zero_le _) (by omega)).trans (walk_support_zero' A))
      (walkSlice_snd A 0 i₁ (Nat.zero_le _) (by omega)))
    (hp2_eq : p2 = (walkSlice A i₂ A.length (by omega) le_rfl).2.2.copy
      (walkSlice_fst A i₂ A.length (by omega) le_rfl)
      ((walkSlice_snd A i₂ A.length (by omega) le_rfl).trans (walk_support_last' A)))
    (hA_ord : ∀ (j₁ j₂ : ℕ) (hj1 : j₁ ≤ A.length) (hj2 : j₂ ≤ A.length), j₁ < j₂ →
      ∀ (q₁' q₂' : ℕ) (hq1' : q₁' ≤ Q.length) (hq2' : q₂' ≤ Q.length),
      A.support[j₁]'(by rw [SimpleGraph.Walk.length_support]; omega) =
        Q.support[q₁']'(by rw [SimpleGraph.Walk.length_support]; omega) →
      A.support[j₂]'(by rw [SimpleGraph.Walk.length_support]; omega) =
        Q.support[q₂']'(by rw [SimpleGraph.Walk.length_support]; omega) →
      q₁' < q₂') :
    let A' := p1.append (γ.append p2)
    ∀ (j₁ j₂ : ℕ) (hj1 : j₁ ≤ A'.length) (hj2 : j₂ ≤ A'.length), j₁ < j₂ →
      ∀ (q₁' q₂' : ℕ) (hq1' : q₁' ≤ Q.length) (hq2' : q₂' ≤ Q.length),
      A'.support[j₁]'(by rw [SimpleGraph.Walk.length_support]; omega) =
        Q.support[q₁']'(by rw [SimpleGraph.Walk.length_support]; omega) →
      A'.support[j₂]'(by rw [SimpleGraph.Walk.length_support]; omega) =
        Q.support[q₂']'(by rw [SimpleGraph.Walk.length_support]; omega) →
      q₁' < q₂' := by
  intro A'
  subst hp1_eq hp2_eq
  have hlenA := SimpleGraph.Walk.length_support A
  let sl1 := walkSlice A 0 i₁ (Nat.zero_le _) (by omega)
  let sl2 := walkSlice A i₂ A.length (by omega) le_rfl
  have hp1_l : (sl1.2.2.copy
      ((walkSlice_fst A 0 i₁ (Nat.zero_le _) (by omega)).trans (walk_support_zero' A))
      (walkSlice_snd A 0 i₁ (Nat.zero_le _) (by omega))).length = i₁ := by
    have h1 := SimpleGraph.Walk.length_support sl1.2.2
    have h2 : sl1.2.2.support.length = i₁ + 1 := by
      rw [walkSlice_support, List.length_take, List.length_drop, SimpleGraph.Walk.length_support]; omega
    simp only [SimpleGraph.Walk.length_copy]; omega
  have hp2_l : (sl2.2.2.copy
      (walkSlice_fst A i₂ A.length (by omega) le_rfl)
      ((walkSlice_snd A i₂ A.length (by omega) le_rfl).trans (walk_support_last' A))).length = A.length - i₂ := by
    have h1 := SimpleGraph.Walk.length_support sl2.2.2
    have h2 : sl2.2.2.support.length = A.length - i₂ + 1 := by
      rw [walkSlice_support, List.length_take, List.length_drop, SimpleGraph.Walk.length_support]; omega
    simp only [SimpleGraph.Walk.length_copy]; omega
  have hA'_len' : A'.length = i₁ + (γ.length + (A.length - i₂)) := by
    dsimp only [A']; rw [SimpleGraph.Walk.length_append, SimpleGraph.Walk.length_append]
    change (sl1.2.2.copy _ _).length + (γ.length + (sl2.2.2.copy _ _).length) = _; omega
  have hA'_get : ∀ (j : ℕ) (hj : j ≤ A'.length),
      A'.support[j]'(by rw [SimpleGraph.Walk.length_support]; omega) ∈ Q.support →
      (∃ (_ : j ≤ i₁), A'.support[j]'(by rw [SimpleGraph.Walk.length_support]; omega) = A.support[j]'(by omega)) ∨
      (∃ (_ : i₁ + γ.length ≤ j), A'.support[j]'(by rw [SimpleGraph.Walk.length_support]; omega) =
        A.support[i₂ + (j - (i₁ + γ.length))]'(by omega)) := by
    intro j hj hjQ
    set p1' := sl1.2.2.copy
      ((walkSlice_fst A 0 i₁ (Nat.zero_le _) (by omega)).trans (walk_support_zero' A))
      (walkSlice_snd A 0 i₁ (Nat.zero_le _) (by omega))
    set p2' := sl2.2.2.copy
      (walkSlice_fst A i₂ A.length (by omega) le_rfl)
      ((walkSlice_snd A i₂ A.length (by omega) le_rfl).trans (walk_support_last' A))
    have hsupA' : A'.support = p1'.support.dropLast ++ (γ.support.dropLast ++ p2'.support) := by
      dsimp only [A', p1', p2', sl1, sl2]
      simp only [SimpleGraph.Walk.support_append_eq_support_dropLast_append]
    have hgetA' : A'.support[j]'(by rw [SimpleGraph.Walk.length_support]; omega) =
        (p1'.support.dropLast ++ (γ.support.dropLast ++ p2'.support))[j]'(by rw [← hsupA', SimpleGraph.Walk.length_support]; omega) := by
      congr 1
    have hdl1 : p1'.support.dropLast.length = i₁ := by rw [List.length_dropLast, SimpleGraph.Walk.length_support]; omega
    have hdlγ : γ.support.dropLast.length = γ.length := by rw [List.length_dropLast, SimpleGraph.Walk.length_support γ]; omega
    by_cases hj1 : j < i₁
    · left; refine ⟨by omega, ?_⟩
      rw [hgetA', List.getElem_append_left (by rw [hdl1]; exact hj1), List.getElem_dropLast (by rw [hdl1]; exact hj1)]
      simp only [p1', SimpleGraph.Walk.support_copy]
      have hsup := walkSlice_support A 0 i₁ (Nat.zero_le _) (by omega)
      have hlt : j < ((A.support.drop 0).take (i₁ - 0 + 1)).length := by
        rw [List.length_take, List.length_drop]; omega
      trans ((A.support.drop 0).take (i₁ - 0 + 1))[j]'hlt
      · congr 1
      · simp [List.getElem_take]
    · by_cases hj2 : j = i₁
      · left; refine ⟨by omega, ?_⟩
        rw [hgetA', List.getElem_append_right (by rw [hdl1]; omega),
          List.getElem_append_left (by rw [hdl1, hdlγ]; omega),
          List.getElem_dropLast (by rw [hdl1, hdlγ]; omega)]
        have h0 : γ.support[j - p1'.support.dropLast.length]'(by rw [SimpleGraph.Walk.length_support γ, hdl1]; omega) =
            A.support[i₁]'(by omega) := by
          have : γ.support[j - p1'.support.dropLast.length]'(by rw [SimpleGraph.Walk.length_support γ, hdl1]; omega) =
              γ.support[0]'(by rw [SimpleGraph.Walk.length_support γ]; omega) := by congr 1; rw [hdl1]; omega
          exact this.trans (walk_support_zero' γ)
        rw [h0]; congr 1; omega
      · by_cases hj3 : j < i₁ + γ.length
        · exfalso
          rw [hgetA', List.getElem_append_right (by rw [hdl1]; omega),
            List.getElem_append_left (by rw [hdl1, hdlγ]; omega),
            List.getElem_dropLast (by rw [hdl1, hdlγ]; omega)] at hjQ
          have hm_int : γ.support[j - p1'.support.dropLast.length]'(by rw [SimpleGraph.Walk.length_support γ, hdl1]; omega) ∈
              γ.support.tail.dropLast := by
            have hinjγ := List.nodup_iff_injective_getElem.mp hγ_p.support_nodup
            have hne1 : γ.support[j - p1'.support.dropLast.length]'(by rw [SimpleGraph.Walk.length_support γ, hdl1]; omega) ≠ A.support[i₁]'(by omega) := by
              intro h; have := Fin.mk.inj (hinjγ (a₁ := ⟨j - p1'.support.dropLast.length, by rw [SimpleGraph.Walk.length_support γ, hdl1]; omega⟩)
                (a₂ := ⟨0, by rw [SimpleGraph.Walk.length_support γ]; omega⟩) (h.trans (walk_support_zero' γ).symm)); omega
            have hne2 : γ.support[j - p1'.support.dropLast.length]'(by rw [SimpleGraph.Walk.length_support γ, hdl1]; omega) ≠ A.support[i₂]'(by omega) := by
              intro h; have := Fin.mk.inj (hinjγ (a₁ := ⟨j - p1'.support.dropLast.length, by rw [SimpleGraph.Walk.length_support γ, hdl1]; omega⟩)
                (a₂ := ⟨γ.length, by rw [SimpleGraph.Walk.length_support γ]; omega⟩) (h.trans (walk_support_last' γ).symm)); omega
            exact mem_intern_of_mem_support (G := Γ.toFinSimpleGraph) γ hγ_p (List.getElem_mem _) hne1 hne2
          exact hγ_int_disjQ _ hm_int hjQ
        · right; refine ⟨by omega, ?_⟩
          rw [hgetA', List.getElem_append_right (by rw [hdl1]; omega),
            List.getElem_append_right (by rw [hdl1, hdlγ]; omega)]
          simp only [p2', SimpleGraph.Walk.support_copy]
          have hsup := walkSlice_support A i₂ A.length (by omega) le_rfl
          have hsub_eq : j - p1'.support.dropLast.length - γ.support.dropLast.length = j - (i₁ + γ.length) := by
            rw [hdl1, hdlγ]; omega
          have hlt : j - p1'.support.dropLast.length - γ.support.dropLast.length <
              ((A.support.drop i₂).take (A.length - i₂ + 1)).length := by
            rw [List.length_take, List.length_drop]; omega
          trans ((A.support.drop i₂).take (A.length - i₂ + 1))[j - p1'.support.dropLast.length - γ.support.dropLast.length]'hlt
          · congr 1
          · simp only [List.getElem_take, List.getElem_drop]; congr 1; omega
  intro j₁ j₂ hj1 hj2 h12 q₁' q₂' hq1' hq2' heq1 heq2
  have hj1_Q : A'.support[j₁]'(by rw [SimpleGraph.Walk.length_support]; omega) ∈ Q.support :=
    by rw [heq1]; exact List.getElem_mem _
  have hj2_Q : A'.support[j₂]'(by rw [SimpleGraph.Walk.length_support]; omega) ∈ Q.support :=
    by rw [heq2]; exact List.getElem_mem _
  rcases hA'_get j₁ hj1 hj1_Q with ⟨h1a, h1e⟩ | ⟨h1b, h1e⟩ <;>
  rcases hA'_get j₂ hj2 hj2_Q with ⟨h2a, h2e⟩ | ⟨h2b, h2e⟩
  · exact hA_ord j₁ j₂ (by omega) (by omega) h12 q₁' q₂' hq1' hq2' (h1e.symm.trans heq1) (h2e.symm.trans heq2)
  · exact hA_ord j₁ (i₂ + (j₂ - (i₁ + γ.length))) (by omega) (by omega)
      (by omega) q₁' q₂' hq1' hq2' (h1e.symm.trans heq1) (h2e.symm.trans heq2)
  · omega
  · exact hA_ord (i₂ + (j₁ - (i₁ + γ.length))) (i₂ + (j₂ - (i₁ + γ.length)))
      (by omega) (by omega) (by omega) q₁' q₂' hq1' hq2' (h1e.symm.trans heq1) (h2e.symm.trans heq2)

/-- Helper: splicing `γ` into `A` preserves the `2-edge` invariant for non-`Q` vertices on `P_cut`. -/
private theorem chord_splice_preserves_2edge {Γ : PlaneGraph} {u v uP vP : ℕ}
    (A Q : Γ.adj.Walk u v) (P_cut : Γ.adj.Walk uP vP)
    {i₁ i₂ : ℕ} (hi12 : i₁ < i₂) (hi2_L : i₂ < A.length)
    (hA_path : A.IsPath)
    (hi1_Q : A.support[i₁]'(by rw [SimpleGraph.Walk.length_support]; omega) ∈ Q.support)
    (hi2_Q : A.support[i₂]'(by rw [SimpleGraph.Walk.length_support]; omega) ∈ Q.support)
    (γ : Γ.adj.Walk (A.support[i₁]'(by rw [SimpleGraph.Walk.length_support]; omega))
                    (A.support[i₂]'(by rw [SimpleGraph.Walk.length_support]; omega)))
    (hγ_p : γ.IsPath)
    (hγ_2e : ∀ x ∈ γ.support.tail.dropLast, ∀ e ∈ P_cut.edges, x ∈ e → e ∈ γ.edges)
    (hA_2edge : ∀ w ∈ A.support, w ∉ Q.support → ∀ e ∈ P_cut.edges, w ∈ e → e ∈ A.edges)
    (p1 : Γ.adj.Walk u (A.support[i₁]'(by rw [SimpleGraph.Walk.length_support]; omega)))
    (p2 : Γ.adj.Walk (A.support[i₂]'(by rw [SimpleGraph.Walk.length_support]; omega)) v)
    (hp1_eq : p1 = (walkSlice A 0 i₁ (Nat.zero_le _) (by omega)).2.2.copy
      ((walkSlice_fst A 0 i₁ (Nat.zero_le _) (by omega)).trans (walk_support_zero' A))
      (walkSlice_snd A 0 i₁ (Nat.zero_le _) (by omega)))
    (hp2_eq : p2 = (walkSlice A i₂ A.length (by omega) le_rfl).2.2.copy
      (walkSlice_fst A i₂ A.length (by omega) le_rfl)
      ((walkSlice_snd A i₂ A.length (by omega) le_rfl).trans (walk_support_last' A))) :
    let A' := p1.append (γ.append p2)
    ∀ w ∈ A'.support, w ∉ Q.support → ∀ e ∈ P_cut.edges, w ∈ e → e ∈ A'.edges := by
  intro A' w hw hnotQ e heP hwe
  subst hp1_eq hp2_eq
  have hlenA := SimpleGraph.Walk.length_support A
  let sl1 := walkSlice A 0 i₁ (Nat.zero_le _) (by omega)
  let sl2 := walkSlice A i₂ A.length (by omega) le_rfl
  have hp1_supp : ∀ x, x ∈ (sl1.2.2.copy
      ((walkSlice_fst A 0 i₁ (Nat.zero_le _) (by omega)).trans (walk_support_zero' A))
      (walkSlice_snd A 0 i₁ (Nat.zero_le _) (by omega))).support ↔
      ∃ (k : ℕ) (hk : k ≤ A.length), k ≤ i₁ ∧ A.support[k]'(by omega) = x := by
    intro x; simp only [SimpleGraph.Walk.support_copy, sl1, mem_walkSlice_support_iff]
    exact ⟨fun ⟨k, hk, _, h2, h3⟩ => ⟨k, hk, h2, h3⟩, fun ⟨k, hk, h2, h3⟩ => ⟨k, hk, Nat.zero_le _, h2, h3⟩⟩
  have hp2_supp : ∀ x, x ∈ (sl2.2.2.copy
      (walkSlice_fst A i₂ A.length (by omega) le_rfl)
      ((walkSlice_snd A i₂ A.length (by omega) le_rfl).trans (walk_support_last' A))).support ↔
      ∃ (k : ℕ) (hk : k ≤ A.length), i₂ ≤ k ∧ A.support[k]'(by omega) = x := by
    intro x; simp only [SimpleGraph.Walk.support_copy, sl2, mem_walkSlice_support_iff]
    exact ⟨fun ⟨k, hk, h1, _, h3⟩ => ⟨k, hk, h1, h3⟩, fun ⟨k, hk, h1, h3⟩ => ⟨k, hk, h1, hk, h3⟩⟩
  simp only [A', SimpleGraph.Walk.edges_append, List.mem_append]
  rcases (SimpleGraph.Walk.mem_support_append_iff _ _).mp hw with h1 | h2
  · rcases (hp1_supp w).mp h1 with ⟨k, hk, hle, rfl⟩
    have hne1 : k ≠ i₁ := fun h => hnotQ (by convert hi1_Q using 2)
    have heA : e ∈ A.edges := hA_2edge _ (List.getElem_mem _) hnotQ e heP hwe
    obtain ⟨j, hj, rfl⟩ := (walk_mem_edges_iff_adj_idx A e).mp heA
    have hinjA := List.nodup_iff_injective_getElem.mp hA_path.support_nodup
    have hj_lt : j < i₁ := by
      rcases Sym2.mem_iff.mp hwe with h | h
      · have := Fin.mk.inj (hinjA (a₁ := ⟨k, by omega⟩) (a₂ := ⟨j, by omega⟩) h); omega
      · have := Fin.mk.inj (hinjA (a₁ := ⟨k, by omega⟩) (a₂ := ⟨j + 1, by omega⟩) h); omega
    left
    have hlen1 : sl1.2.2.length = i₁ := by
      have h1' := SimpleGraph.Walk.length_support sl1.2.2
      have h2' : sl1.2.2.support.length = i₁ + 1 := by
        rw [walkSlice_support, List.length_take, List.length_drop, SimpleGraph.Walk.length_support]; omega
      omega
    simp only [SimpleGraph.Walk.edges_copy, walk_mem_edges_iff_adj_idx]
    refine ⟨j, show j < sl1.2.2.length by omega, ?_⟩
    have hget1 : ∀ (t : ℕ) (ht : t ≤ i₁),
        sl1.2.2.support[t]'(by rw [SimpleGraph.Walk.length_support]; omega) = A.support[t]'(by omega) := by
      intro t ht
      have hsup := walkSlice_support A 0 i₁ (Nat.zero_le _) (by omega)
      have hlt : t < ((A.support.drop 0).take (i₁ - 0 + 1)).length := by
        rw [List.length_take, List.length_drop]; omega
      trans ((A.support.drop 0).take (i₁ - 0 + 1))[t]'hlt
      · congr 1
      · simp [List.getElem_take]
    rw [hget1 j (by omega), hget1 (j + 1) (by omega)]
  · rcases (SimpleGraph.Walk.mem_support_append_iff _ _).mp h2 with hγ | h2'
    · right; left
      have hne1 : w ≠ A.support[i₁]'(by omega) := fun h => hnotQ (h ▸ hi1_Q)
      have hne2 : w ≠ A.support[i₂]'(by omega) := fun h => hnotQ (h ▸ hi2_Q)
      exact hγ_2e w (mem_intern_of_mem_support (G := Γ.toFinSimpleGraph) γ hγ_p hγ hne1 hne2) e heP hwe
    · rcases (hp2_supp w).mp h2' with ⟨k, hk, hge, rfl⟩
      have hne2 : k ≠ i₂ := fun h => hnotQ (by convert hi2_Q using 2)
      have heA : e ∈ A.edges := hA_2edge _ (List.getElem_mem _) hnotQ e heP hwe
      obtain ⟨j, hj, rfl⟩ := (walk_mem_edges_iff_adj_idx A e).mp heA
      have hinjA := List.nodup_iff_injective_getElem.mp hA_path.support_nodup
      have hj_ge : i₂ ≤ j := by
        rcases Sym2.mem_iff.mp hwe with h | h
        · have := Fin.mk.inj (hinjA (a₁ := ⟨k, by omega⟩) (a₂ := ⟨j, by omega⟩) h); omega
        · have := Fin.mk.inj (hinjA (a₁ := ⟨k, by omega⟩) (a₂ := ⟨j + 1, by omega⟩) h); omega
      right; right
      have hlen2 : sl2.2.2.length = A.length - i₂ := by
        have h1' := SimpleGraph.Walk.length_support sl2.2.2
        have h2' : sl2.2.2.support.length = A.length - i₂ + 1 := by
          rw [walkSlice_support, List.length_take, List.length_drop, SimpleGraph.Walk.length_support]; omega
        omega
      simp only [SimpleGraph.Walk.edges_copy, walk_mem_edges_iff_adj_idx]
      refine ⟨j - i₂, show j - i₂ < sl2.2.2.length by omega, ?_⟩
      have hget2 : ∀ (t : ℕ) (ht : t ≤ A.length - i₂),
          sl2.2.2.support[t]'(by rw [SimpleGraph.Walk.length_support]; omega) = A.support[i₂ + t]'(by omega) := by
        intro t ht
        have hsup := walkSlice_support A i₂ A.length (by omega) le_rfl
        have hlt : t < ((A.support.drop i₂).take (A.length - i₂ + 1)).length := by
          rw [List.length_take, List.length_drop]; omega
        trans ((A.support.drop i₂).take (A.length - i₂ + 1))[t]'hlt
        · congr 1
        · simp only [List.getElem_take, List.getElem_drop]
      rw [hget2 (j - i₂) (by omega), hget2 (j - i₂ + 1) (by omega)]
      congr 1 <;> [congr 1; congr 1] <;> omega

/-! ## Part 2: Chord Extraction along `P_cut` (`exists_regret_shortcut_chord`) -/

/-- Extract a shortcut chord `R` along `P_cut` (`c_cut`) separating `v_hit = D.Q[k_hit]` (on the
far side of `c_cut`) from `D.P_T` (on column `c_bnd`, near side of `c_cut`). -/
public theorem exists_regret_shortcut_chord (I : FlpszInstance) {q : ℕ}
    (W : Workspace I.D.plane (2 * q)) {ℓ d₁ d₂ α : ℕ}
    (hℓd₁ : ℓ + d₁ < q) (hd₂d₁ : d₂ < d₁) (hd₁α : d₁ + α < ℓ)
    (side : Workspace.SegmentSide) (y : Workspace.Quadrant)
    {H : RootedGraph} {M : RootedTopoMinor H I.G}
    (hvac : I.IsWitnessVacant W ℓ d₁ α M)
    {T : FinSimpleGraph}
    (hTv : T.verts = colVerts W ⟨regretBndCol q ℓ d₁ side y, regretBndCol_lt hℓd₁ (by omega) side y⟩)
    (hTadj : T.adj ≤ I.D.plane.adj)
    {seg : (ℕ × ℕ) × ℕ × ℕ}
    (hseg : seg ∈ I.regretSegs W ℓ d₁ d₂ side y (I.repWitness M))
    (D : I.RegretCycleData W ℓ d₁ d₂ side y (I.repWitness M) T seg)
    {c_cut : Fin (2 * q)} (hc0 : 0 < c_cut.1) (hc1 : c_cut.1 + 1 < 2 * q)
    {uP vP : ℕ} (P_cut : I.D.plane.adj.Walk uP vP)
    (hP_cut : W.IsOrientedColumn (by omega) c_cut P_cut)
    (hcut_side : match regretGoesRight side y with
      | true => regretBndCol q ℓ d₁ side y < c_cut.1
      | false => c_cut.1 < regretBndCol q ℓ d₁ side y)
    {k_hit : ℕ} (_hk_lo : 0 < k_hit) (hk_hi : k_hit < D.Q.length)
    {r_hit c_hit : Fin (2 * q)}
    (hv_hit_cell : D.Q.support[k_hit]'(by rw [SimpleGraph.Walk.length_support]; omega) ∈ W.cell r_hit c_hit)
    (hhit_far : match regretGoesRight side y with
      | true => c_cut.1 < c_hit.1
      | false => c_hit.1 < c_cut.1) :
    ∃ (p_idx q_idx : ℕ) (_ : 0 < p_idx) (_ : p_idx < k_hit) (_ : k_hit < q_idx)
      (_ : q_idx < D.Q.length)
      (R : I.D.plane.adj.Walk
        (D.Q.support[p_idx]'(by rw [SimpleGraph.Walk.length_support]; omega))
        (D.Q.support[q_idx]'(by rw [SimpleGraph.Walk.length_support]; omega))),
      R.IsPath ∧ 1 ≤ R.length ∧
      (∀ x ∈ R.support, x ∈ P_cut.support) ∧
      (∀ x ∈ R.support, ∃ rx : Fin (2 * q),
        Workspace.inQuadrant q y rx c_cut ∧ Workspace.vacantRow q ℓ d₁ α rx ∧ x ∈ W.cell rx c_cut) ∧
      (∀ m (hm : m ≤ R.length), 0 < m → m < R.length →
        I.D.plane.InStrictInner D.C (R.support[m]'(by rw [SimpleGraph.Walk.length_support]; omega))) := by
  classical
  let Γ := I.D.plane
  let M' := I.repWitness M
  set v_hit := D.Q.support[k_hit]'(by rw [SimpleGraph.Walk.length_support]; omega)
  have hQ_vac : ∀ w ∈ D.Q.support, ∃ rx cx : Fin (2 * q),
      Workspace.inQuadrant q y rx cx ∧ Workspace.vacantRow q ℓ d₁ α rx ∧ w ∈ W.cell rx cx := by
    intro w hw
    obtain ⟨rx, cx, hqy, hwc⟩ := D.hQ_quad w hw
    have hw_seg : w ∈ I.segVerts M' seg := (D.hQ_supp w).mp hw
    have hreg := (I.mem_regretSegs_iff W ℓ d₁ d₂ side y M' seg.1 seg.2.1 seg.2.2).mp hseg
    obtain ⟨hp, hab_s, hbL, _, ha_end, hb_end, _, hint⟩ := hreg.1.1
    obtain ⟨k, hk, hak, hkb, hk_eq⟩ := (I.mem_segVerts_iff M' hp (le_of_lt hab_s) hbL w).mp hw_seg
    have hwM' : w ∈ M'.realization.verts := by
      rw [← hk_eq]
      refine Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨seg.1, ?_, ?_⟩)
      · simp only [FinSimpleGraph.edgePairs, Finset.mem_filter, Finset.mem_product]
        exact ⟨⟨(H.graph.adj_verts _ _ hp.2).1, (H.graph.adj_verts _ _ hp.2).2⟩, hp.1, hp.2⟩
      · rw [dite_eq_left_of_eq_true (eq_true hp), List.mem_toFinset]; exact List.getElem_mem _
    have hband : w ∈ W.frameBandVerts ℓ d₁ := by
      rw [← hk_eq]
      by_cases hka : k = seg.2.1
      · subst hka
        rcases Finset.mem_union.mp ha_end with h1 | h2
        · exact (W.mem_frameBandVerts_iff ℓ d₁ _).mpr ⟨ℓ - d₁, le_rfl, by omega, h1⟩
        · exact (W.mem_frameBandVerts_iff ℓ d₁ _).mpr ⟨ℓ + d₁, by omega, le_rfl, h2⟩
      · by_cases hkb' : k = seg.2.2
        · subst hkb'
          rcases Finset.mem_union.mp hb_end with h1 | h2
          · exact (W.mem_frameBandVerts_iff ℓ d₁ _).mpr ⟨ℓ - d₁, le_rfl, by omega, h1⟩
          · exact (W.mem_frameBandVerts_iff ℓ d₁ _).mpr ⟨ℓ + d₁, by omega, le_rfl, h2⟩
        · rcases (W.mem_strictBandVerts_iff ℓ d₁ _).mp
            (hint k hk (Nat.lt_of_le_of_ne hak (Ne.symm hka)) (Nat.lt_of_le_of_ne hkb hkb')) with ⟨t, ht1, ht2, hvt⟩
          exact (W.mem_frameBandVerts_iff ℓ d₁ _).mpr ⟨t, by omega, by omega, hvt⟩
    rcases (W.mem_frameBandVerts_iff ℓ d₁ w).mp hband with ⟨t, ht1, ht2, hwt⟩
    rcases (W.mem_frameVerts_iff t w).mp hwt with ⟨r', c', hfr', hwc'⟩
    have : (r', c') = (rx, cx) := by
      by_contra hne; exact Finset.disjoint_left.mp (W.cell_disj _ _ _ _ hne) hwc' hwc
    rcases Prod.mk.inj this with ⟨hr', hc'⟩; rw [hr', hc'] at hfr'
    exact ⟨rx, cx, hqy, hvac w hwM' rx cx ⟨t, ht1, ht2, hfr'⟩ hwc, hwc⟩
  have hvr_interior : ∀ rx : Fin (2 * q), Workspace.vacantRow q ℓ d₁ α rx → 1 ≤ rx.1 ∧ rx.1 + 1 < 2 * q := by
    intro rx hvr; dsimp only [Workspace.vacantRow] at hvr; omega
  have hrhit_int : 0 < r_hit.1 ∧ r_hit.1 + 1 < 2 * q := by
    obtain ⟨rx, cx, _, hvr, hwc⟩ := hQ_vac v_hit (List.getElem_mem _)
    have : (rx, cx) = (r_hit, c_hit) := by
      by_contra hne; exact Finset.disjoint_left.mp (W.cell_disj _ _ _ _ hne) hwc hv_hit_cell
    rcases Prod.mk.inj this with ⟨hr', _⟩; rw [hr'] at hvr
    have := hvr_interior r_hit hvr; omega
  obtain ⟨r_u, c_u, hqu, hvru, huc⟩ := hQ_vac D.u D.Q.start_mem_support
  have hcu_bnd : c_u.1 = regretBndCol q ℓ d₁ side y := by
    have huT' := D.huT; rw [hTv, mem_colVerts_iff] at huT'
    rcases huT' with ⟨r', _, _, hvr'⟩
    have : (r_u, c_u) = (r', ⟨regretBndCol q ℓ d₁ side y, regretBndCol_lt hℓd₁ (by omega) side y⟩) := by
      by_contra hne; exact Finset.disjoint_left.mp (W.cell_disj _ _ _ _ hne) huc hvr'
    exact congrArg (fun p => p.2.1) this
  obtain ⟨_, _, LeftC, RightC, _, _, hLC, hRC, _, _, _, _, hsepL, hsepR, hLC_edges, hRC_edges⟩ :=
    W.exists_column_chord_split (by omega : 3 ≤ 2 * q) c_cut hc0 hc1 P_cut hP_cut
  have hFar : ∃ FarC : List (Fin Γ.map.F),
      Γ.IsRealCycle FarC ∧ Γ.InStrictInner FarC v_hit ∧ ¬ Γ.InClosedInner FarC D.u ∧
      (∀ z : Fin Γ.map.F, Γ.map.toMap.OnCycle FarC z →
        (∃ e ∈ P_cut.edges, Γ.flagOfEdge e z) ∨
        (∃ v, Γ.map.lab z = some v ∧
          ∃ p : Fin (2 * q + 4) × Fin (2 * q + 4),
            (p.1.1 ≤ 2 ∨ 2 * q + 1 ≤ p.1.1 ∨ p.2.1 ≤ 1 ∨ 2 * q + 2 ≤ p.2.1) ∧
            v ∈ W.ambient.cell p.1 p.2)) := by
    cases hgr : regretGoesRight side y
    · rw [hgr] at hcut_side hhit_far
      have hru_int := hvr_interior r_u hvru
      exact ⟨LeftC, hLC,
        (hsepL r_hit c_hit hrhit_int.1 hrhit_int.2 hhit_far v_hit hv_hit_cell).1,
        (hsepR r_u c_u (by omega) hru_int.2 (by omega) D.u huc).2, hLC_edges⟩
    · rw [hgr] at hcut_side hhit_far
      have hru_int := hvr_interior r_u hvru
      exact ⟨RightC, hRC,
        (hsepR r_hit c_hit hrhit_int.1 hrhit_int.2 hhit_far v_hit hv_hit_cell).1,
        (hsepL r_u c_u (by omega) hru_int.2 (by omega) D.u huc).2, hRC_edges⟩
  obtain ⟨FarC, hFar_real, hhit_in_Far, hu_out_Far, hFar_edges⟩ := hFar
  have hPcut_disj_T : ∀ x ∈ P_cut.support, x ∉ T.verts := by
    intro x hx hxT
    obtain ⟨rx, hxc⟩ := hP_cut.1.2.1 x hx
    rw [hTv, mem_colVerts_iff] at hxT
    rcases hxT with ⟨r', _, _, hvr'⟩
    have heq : (rx, c_cut) = (r', ⟨regretBndCol q ℓ d₁ side y, regretBndCol_lt hℓd₁ (by omega) side y⟩) := by
      by_contra hne; exact Finset.disjoint_left.mp (W.cell_disj _ _ _ _ hne) hxc hvr'
    have hceq : c_cut.1 = regretBndCol q ℓ d₁ side y := congrArg (fun p => p.2.1) heq
    cases hgr : regretGoesRight side y <;> rw [hgr] at hcut_side <;> omega
  have hhit_not_Pcut : v_hit ∉ P_cut.support := by
    intro hmem
    obtain ⟨rx, hxc⟩ := hP_cut.1.2.1 v_hit hmem
    have heq : (rx, c_cut) = (r_hit, c_hit) := by
      by_contra hne; exact Finset.disjoint_left.mp (W.cell_disj _ _ _ _ hne) hxc hv_hit_cell
    have hceq : c_cut.1 = c_hit.1 := congrArg (fun p => p.2.1) heq
    cases hgr : regretGoesRight side y <;> rw [hgr] at hhit_far <;> omega
  have hR_rows_of_ends : ∀ {uR vR : ℕ} (R : Γ.adj.Walk uR vR),
      uR ∈ D.Q.support → vR ∈ D.Q.support →
      (∃ (m₁ m₂ : ℕ) (_ : m₁ ≤ m₂) (_ : m₂ ≤ P_cut.length),
        (∀ x ∈ R.support, ∃ (k : ℕ) (hk : k ≤ P_cut.length), m₁ ≤ k ∧ k ≤ m₂ ∧
          P_cut.support[k]'(by rw [SimpleGraph.Walk.length_support]; omega) = x) ∧
        ((P_cut.support[m₁]'(by rw [SimpleGraph.Walk.length_support]; omega) = uR ∧
          P_cut.support[m₂]'(by rw [SimpleGraph.Walk.length_support]; omega) = vR) ∨
         (P_cut.support[m₁]'(by rw [SimpleGraph.Walk.length_support]; omega) = vR ∧
          P_cut.support[m₂]'(by rw [SimpleGraph.Walk.length_support]; omega) = uR))) →
      ∀ x ∈ R.support, ∃ rx : Fin (2 * q),
        Workspace.inQuadrant q y rx c_cut ∧ Workspace.vacantRow q ℓ d₁ α rx ∧ x ∈ W.cell rx c_cut := by
    intro uR vR R huQ hvQ ⟨m₁, m₂, h12, hm2, hsub, hends⟩ x hx
    obtain ⟨ru, cu, hqu', hvru', huc'⟩ := hQ_vac uR huQ
    obtain ⟨rv, cv, hqv', hvrv', hvc'⟩ := hQ_vac vR hvQ
    obtain ⟨k, hk, hm1k, hkm2, rfl⟩ := hsub x hx
    have hcell_eq : ∀ {w : ℕ} {rw cw : Fin (2 * q)}, w ∈ W.cell rw cw →
        ∀ (m : ℕ) (hm : m ≤ P_cut.length), P_cut.support[m]'(by rw [SimpleGraph.Walk.length_support]; omega) = w →
        cw = c_cut ∧ P_cut.support[m]'(by rw [SimpleGraph.Walk.length_support]; omega) ∈ W.cell rw c_cut := by
      intro w rw cw hwc m hm hmeq
      obtain ⟨r', hr'⟩ := hP_cut.1.2.1 _ (List.getElem_mem _)
      rw [hmeq] at hr'
      have heq : (r', c_cut) = (rw, cw) := by
        by_contra hne; exact Finset.disjoint_left.mp (W.cell_disj _ _ _ _ hne) hr' hwc
      rcases Prod.mk.inj heq with ⟨hr'', hc''⟩; rw [hr''] at hr'
      exact ⟨hc''.symm, hmeq.symm ▸ hr'⟩
    have hr_between : ∀ (r₁ r₂ : Fin (2 * q)),
        Workspace.inQuadrant q y r₁ c_cut → Workspace.inQuadrant q y r₂ c_cut →
        Workspace.vacantRow q ℓ d₁ α r₁ → Workspace.vacantRow q ℓ d₁ α r₂ →
        P_cut.support[m₁]'(by rw [SimpleGraph.Walk.length_support]; omega) ∈ W.cell r₁ c_cut →
        P_cut.support[m₂]'(by rw [SimpleGraph.Walk.length_support]; omega) ∈ W.cell r₂ c_cut →
        ∃ rx : Fin (2 * q), Workspace.inQuadrant q y rx c_cut ∧
          Workspace.vacantRow q ℓ d₁ α rx ∧
          P_cut.support[k]'(by rw [SimpleGraph.Walk.length_support]; omega) ∈ W.cell rx c_cut := by
      intro r₁ r₂ hq1 hq2 hvr1 hvr2 hm1c hm2c
      obtain ⟨rx, hrx1, hrx2, hrx_c⟩ :=
        hP_cut.subpath_rows_between W (by omega) c_cut h12 hm2 hm1c hm2c (min_le_left r₁.1 r₂.1) (le_max_right r₁.1 r₂.1) hm1k hkm2
      refine ⟨rx, ?_, ?_, hrx_c⟩
      · cases y <;> dsimp only [Workspace.inQuadrant] at hq1 hq2 ⊢ <;> omega
      · cases y <;> dsimp only [Workspace.inQuadrant] at hq1 hq2 <;>
          dsimp only [Workspace.vacantRow] at hvr1 hvr2 ⊢ <;> omega
    rcases hends with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · obtain ⟨hcu, hm1c⟩ := hcell_eq huc' m₁ (by omega) h1
      obtain ⟨hcv, hm2c⟩ := hcell_eq hvc' m₂ hm2 h2
      rw [hcu] at hqu'; rw [hcv] at hqv'
      exact hr_between ru rv hqu' hqv' hvru' hvrv' hm1c hm2c
    · obtain ⟨hcv, hm1c⟩ := hcell_eq hvc' m₁ (by omega) h1
      obtain ⟨hcu, hm2c⟩ := hcell_eq huc' m₂ hm2 h2
      rw [hcu] at hqu'; rw [hcv] at hqv'
      exact hr_between rv ru hqv' hqu' hvrv' hvru' hm1c hm2c
  obtain ⟨P_plane, hPp_supp, hPp_edges, hPp_len⟩ := lift_walk_le hTadj D.P_T
  have hPp_path : P_plane.IsPath := by rw [SimpleGraph.Walk.isPath_def, hPp_supp]; exact D.hP_T_path.support_nodup
  have hwalk_len_pos : ∀ {x y : ℕ} (w : Γ.adj.Walk x y), x ≠ y → 1 ≤ w.length := fun w h => by
    cases w with | nil => exact absurd rfl h | cons _ _ => simp
  have hPp_pos : 1 ≤ P_plane.length := hwalk_len_pos P_plane D.huv.symm
  -- Strong induction on `N = #{f | InsideFlag H f}` maintaining `A : Γ.adj.Walk D.u D.v`!
  suffices hind : ∀ (N : ℕ) (A : Γ.adj.Walk D.u D.v) (L : List ℕ) (H : List (Fin Γ.map.F)),
      (Finset.univ.filter fun f : Fin Γ.map.F => Γ.InsideFlag H f).card = N →
      A.IsPath →
      (∀ x ∈ A.support.tail.dropLast, x ∉ P_plane.support) →
      L = A.support.dropLast ++ P_plane.support.dropLast →
      Γ.IsVertexCycle L → Γ.IsRealCycle H →
      (∃ hlen : H.length = L.length,
        ∀ (i : ℕ) (hi : i < L.length), Γ.map.lab (H[i]'(hlen.symm ▸ hi)) = some (L[i]'hi)) →
      (∀ w, Γ.OnCycleVert H w ↔ w ∈ L) →
      (∀ f, Γ.InsideFlag H f → Γ.InsideFlag D.C f) →
      v_hit ∈ A.support →
      (∀ w ∈ A.support, w ∈ D.Q.support ∨ w ∈ P_cut.support) →
      (∀ w ∈ A.support, ∃ rx cx : Fin (2 * q), 1 ≤ rx.1 ∧ rx.1 + 1 < 2 * q ∧ w ∈ W.cell rx cx) →
      (∀ w ∈ A.support, w ∉ D.Q.support → ∀ e ∈ P_cut.edges, w ∈ e → e ∈ A.edges) →
      (∀ (i₁ i₂ : ℕ) (hi1 : i₁ ≤ A.length) (hi2 : i₂ ≤ A.length), i₁ < i₂ →
        ∀ (q₁ q₂ : ℕ) (hq1 : q₁ ≤ D.Q.length) (hq2 : q₂ ≤ D.Q.length),
        A.support[i₁]'(by rw [SimpleGraph.Walk.length_support]; omega) =
          D.Q.support[q₁]'(by rw [SimpleGraph.Walk.length_support]; omega) →
        A.support[i₂]'(by rw [SimpleGraph.Walk.length_support]; omega) =
          D.Q.support[q₂]'(by rw [SimpleGraph.Walk.length_support]; omega) →
        q₁ < q₂) →
      ∃ (p_idx q_idx : ℕ) (_ : 0 < p_idx) (_ : p_idx < k_hit) (_ : k_hit < q_idx)
        (_ : q_idx < D.Q.length)
        (R : Γ.adj.Walk
          (D.Q.support[p_idx]'(by rw [SimpleGraph.Walk.length_support]; omega))
          (D.Q.support[q_idx]'(by rw [SimpleGraph.Walk.length_support]; omega))),
        R.IsPath ∧ 1 ≤ R.length ∧
        (∀ x ∈ R.support, x ∈ P_cut.support) ∧
        (∀ x ∈ R.support, ∃ rx : Fin (2 * q),
          Workspace.inQuadrant q y rx c_cut ∧ Workspace.vacantRow q ℓ d₁ α rx ∧ x ∈ W.cell rx c_cut) ∧
        (∀ m (hm : m ≤ R.length), 0 < m → m < R.length →
          Γ.InStrictInner D.C (R.support[m]'(by rw [SimpleGraph.Walk.length_support]; omega))) by
    have hdisj0 : ∀ x ∈ D.Q.support.tail.dropLast, x ∉ P_plane.support := by
      intro x hx hxP
      rw [hPp_supp] at hxP
      have hxT : x ∈ T.verts := walk_verts_sub_T' D.P_T D.hvT x hxP
      have hx_sup : x ∈ D.Q.support := List.mem_of_mem_tail (List.dropLast_subset _ hx)
      have hne := walk_mem_intern_ne_ends (G := Γ.toFinSimpleGraph) D.Q D.hQ_path hx
      obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hx_sup
      have hlenQ := SimpleGraph.Walk.length_support D.Q
      have hk0 : 0 < k := by
        by_contra h; have : k = 0 := by omega
        exact hne.1 ((by congr 1 : D.Q.support[k]'hk = D.Q.support[0]'(by omega)).trans (walk_support_zero' D.Q))
      have hkL : k < D.Q.length := by
        by_contra h; have : k = D.Q.length := by omega
        exact hne.2 ((by congr 1 : D.Q.support[k]'hk = D.Q.support[D.Q.length]'(by omega)).trans (walk_support_last' D.Q))
      exact D.hQ_int_notT k (by omega) hk0 hkL hxT
    obtain ⟨hL₀, _, hL₀_edges⟩ :=
      PlaneGraph.isVertexCycle_of_two_paths D.Q P_plane D.hQ_path hPp_path D.huv hdisj0 (by have := D.hQ_len; omega)
    set L₀ := D.Q.support.dropLast ++ P_plane.support.dropLast
    obtain ⟨H₀, hH₀, hH₀_len, hH₀_lab, hH₀_on⟩ := Γ.realCycle_of_cycleVerts L₀ hL₀.1 hL₀.2.1 (fun i => hL₀.2.2 i.1 i.2)
    have hH₀_sub_DC : ∀ f, Γ.InsideFlag H₀ f → Γ.InsideFlag D.C f := fun f hf =>
      (insideFlag_iff_of_same_edges Γ hL₀ D.hL hH₀ D.hC hH₀_len hH₀_lab D.hC_len D.hC_lab
        (fun e => by rw [hL₀_edges e, D.hL_edges e, hPp_edges]) f).mp hf
    have hQ_rows : ∀ w ∈ D.Q.support, ∃ rx cx : Fin (2 * q), 1 ≤ rx.1 ∧ rx.1 + 1 < 2 * q ∧ w ∈ W.cell rx cx := by
      intro w hw; obtain ⟨rx, cx, _, hvr, hwc⟩ := hQ_vac w hw
      have hi := hvr_interior rx hvr; exact ⟨rx, cx, hi.1, hi.2, hwc⟩
    refine hind _ D.Q L₀ H₀ rfl D.hQ_path hdisj0 rfl hL₀ hH₀ ⟨hH₀_len, hH₀_lab⟩ hH₀_on hH₀_sub_DC
      (List.getElem_mem _) (fun w hw => Or.inl hw) hQ_rows (fun w hw hnot => absurd hw hnot) ?_
    intro i₁ i₂ hi1 hi2 h12 q₁ q₂ hq1 hq2 h1 h2
    have hinj := List.nodup_iff_injective_getElem.mp D.hQ_path.support_nodup
    have h1' : i₁ = q₁ := Fin.mk.inj (hinj (a₁ := ⟨i₁, by rw [SimpleGraph.Walk.length_support]; omega⟩)
      (a₂ := ⟨q₁, by rw [SimpleGraph.Walk.length_support]; omega⟩) h1)
    have h2' : i₂ = q₂ := Fin.mk.inj (hinj (a₁ := ⟨i₂, by rw [SimpleGraph.Walk.length_support]; omega⟩)
      (a₂ := ⟨q₂, by rw [SimpleGraph.Walk.length_support]; omega⟩) h2)
    omega
  intro N
  induction N using Nat.strong_induction_on with
  | _ N ih =>
    intro A L H hcard hA_path hA_disj hL_eq hL hH ⟨hH_len, hH_lab⟩ hH_on hH_sub hv_hit_A hA_sub hA_rows hA_2edge hA_ord
    have hA_pos : 1 ≤ A.length := hwalk_len_pos A D.huv
    have hLlen_eq : L.length = A.length + P_plane.length := by
      rw [hL_eq, List.length_append, List.length_dropLast, List.length_dropLast,
        SimpleGraph.Walk.length_support, SimpleGraph.Walk.length_support]; omega
    obtain ⟨_, hL_verts, hL_edges⟩ :=
      PlaneGraph.isVertexCycle_of_two_paths A P_plane hA_path hPp_path D.huv hA_disj (by have := hL.1; omega)
    rw [← hL_eq] at hL_verts hL_edges
    -- Every vertex of `L` lies in ambient box `[3, 2 * q] × [2, 2 * q + 1]`.
    have hH_box : ∀ w, Γ.OnCycleVert H w →
        ∃ p : Fin (2 * q + 4) × Fin (2 * q + 4),
          3 ≤ p.1.1 ∧ p.1.1 ≤ 2 * q ∧ 2 ≤ p.2.1 ∧ p.2.1 ≤ 2 * q + 1 ∧ w ∈ W.ambient.cell p.1 p.2 := by
      intro w hw
      rcases (hL_verts w).mp ((hH_on w).mp hw) with hwA | hwP
      · obtain ⟨rx, cx, hr1, hr2, hwc⟩ := hA_rows w hwA
        exact ⟨(⟨rx.1 + 2, by omega⟩, ⟨cx.1 + 2, by omega⟩),
          by dsimp; omega, by dsimp; omega, by dsimp; omega, by dsimp; omega, hwc⟩
      · rw [hPp_supp] at hwP
        have hwT := walk_verts_sub_T' D.P_T D.hvT w hwP
        rw [hTv, mem_colVerts_iff] at hwT
        rcases hwT with ⟨rx, hr1, hr2, hwc⟩
        exact ⟨(⟨rx.1 + 2, by omega⟩, ⟨regretBndCol q ℓ d₁ side y + 2, by have := regretBndCol_lt hℓd₁ (by omega) side y; omega⟩),
          by dsimp; omega, by dsimp; omega, by dsimp; omega,
          by dsimp; have := regretBndCol_lt hℓd₁ (by omega) side y; omega, hwc⟩
    have hv0_out_H : ∃ v₀ ∈ W.ambient.cell ⟨0, by omega⟩ ⟨0, by omega⟩, ¬ Γ.InClosedInner H v₀ := by
      obtain ⟨v₀, hv₀_c, _⟩ := W.ambient.outer_cell
      refine ⟨v₀, hv₀_c, ?_⟩
      rintro (hon | ⟨_, _, x, hlabx, hinx⟩)
      · obtain ⟨p, h1, _, _, _, hvp⟩ := hH_box v₀ hon
        exact Finset.disjoint_left.mp (W.ambient.cell_disj _ _ _ _
          (by intro h; have := congrArg (fun p => p.1.1) h; dsimp only at this; omega)) hv₀_c hvp
      · exact Γ.not_insideFlag_of_not_inClosedInner (D.hv00_out v₀ hv₀_c) hlabx (hH_sub x hinx)
    have hOuter := W.not_inClosedInner_outside_ambient_rect hH (ar_lo := 3) (ar_hi := 2 * q)
      (ac_lo := 2) (ac_hi := 2 * q + 1) (by omega) (by omega) (by omega) (by omega) hH_box hv0_out_H
    -- Step 1: Some edge of `P_cut` lies in `InsideFlag H \ OnCycle H`!
    have hex_cut : ∃ (m : ℕ) (hm : m < P_cut.length) (z : Fin Γ.map.F),
        Γ.flagOfEdge (s(P_cut.support[m]'(by rw [SimpleGraph.Walk.length_support]; omega),
                        P_cut.support[m + 1]'(by rw [SimpleGraph.Walk.length_support]; omega))) z ∧
        ¬ Γ.map.toMap.OnCycle H z ∧ Γ.InsideFlag H z := by
      by_contra hno_cut
      push Not at hno_cut
      have hno_Far : ∀ z, ¬ Γ.map.toMap.OnCycle H z → Γ.InsideFlag H z → ¬ Γ.map.toMap.OnCycle FarC z := by
        intro z hnot hinz hzFar
        rcases hFar_edges z hzFar with ⟨e, heP, hfz⟩ | ⟨u, hlabu, p, hpout, hup⟩
        · obtain ⟨m, hm, rfl⟩ := (walk_mem_edges_iff_adj_idx P_cut e).mp heP
          exact hno_cut m hm z hfz hnot hinz
        · exact Γ.not_insideFlag_of_not_inClosedInner (hOuter p (by omega) u hup) hlabu hinz
      have hlift_sf : ∀ a b, Γ.map.toMap.SameFaceSide H a b → Γ.InsideFlag H a →
          Γ.map.toMap.SameFaceSide FarC a b := by
        intro a b hab
        induction hab with
        | refl _ => intro _; exact .refl _
        | symm u v huv ih' => intro hv; exact (ih' (fun h => hv (.trans _ _ _ h huv))).symm
        | trans u v t huv _ ih1 ih2 =>
          intro hu; exact .trans _ _ _ (ih1 hu) (ih2 (fun h => hu (.trans _ _ _ h huv.symm)))
        | rel u v huv =>
          intro hu
          rcases huv with hf | ⟨rfl, hnotu⟩
          · exact .rel _ _ (Or.inl hf)
          · exact .rel _ _ (Or.inr ⟨rfl, hno_Far u hnotu hu⟩)
      have hhit_onH : Γ.OnCycleVert H v_hit := (hH_on v_hit).mpr ((hL_verts v_hit).mpr (Or.inl hv_hit_A))
      have hu_onH : Γ.OnCycleVert H D.u := (hH_on D.u).mpr ((hL_verts D.u).mpr (Or.inl A.start_mem_support))
      obtain ⟨x_hit, hlab_hit, hxhit_in⟩ := Γ.exists_insideFlag_of_onCycleVert hH hhit_onH
      obtain ⟨x_u, hlab_u, hxu_in⟩ := Γ.exists_insideFlag_of_onCycleVert hH hu_onH
      have hsf_Far := hlift_sf x_hit x_u (Γ.sameFaceSide_of_insideFlags hH hxhit_in hxu_in) hxhit_in
      have hxu_out : Γ.map.toMap.SameFaceSide FarC Γ.outerFace x_u :=
        Classical.not_not.mp (Γ.not_insideFlag_of_not_inClosedInner hu_out_Far hlab_u)
      have hxhit_inFar : Γ.InsideFlag FarC x_hit :=
        Γ.inStrictInner_forall hFar_real.1 hhit_in_Far hlab_hit
      exact hxhit_inFar (.trans _ _ _ hxu_out hsf_Far.symm)
    obtain ⟨m, hm, z_cut, hfz_cut, hz_notH, hz_inH⟩ := hex_cut
    -- Step 2: Extend `(P_cut[m], P_cut[m+1])` to a maximal interior chord `γ_raw = P_cut[m₁..m₂]` of `H`!
    have hP0_out : ¬ Γ.InClosedInner H (P_cut.support[0]'(by rw [SimpleGraph.Walk.length_support]; omega)) := by
      rw [walk_support_zero' P_cut]
      exact hOuter (⟨2, by omega⟩, ⟨c_cut.1 + 2, by omega⟩) (Or.inl (by dsimp; omega)) uP hP_cut.2.1
    have hPL_out : ¬ Γ.InClosedInner H (P_cut.support[P_cut.length]'(by rw [SimpleGraph.Walk.length_support]; omega)) := by
      rw [walk_support_last' P_cut]
      have hvP_amb : vP ∈ W.ambient.cell ⟨2 * q + 1, by omega⟩ ⟨c_cut.1 + 2, by omega⟩ := by
        have h := hP_cut.2.2
        dsimp [Workspace.cell] at h
        convert h using 2
        ext; dsimp; omega
      exact hOuter (⟨2 * q + 1, by omega⟩, ⟨c_cut.1 + 2, by omega⟩) (Or.inr (Or.inl (by dsimp; omega))) vP hvP_amb
    have hPm_cl : Γ.InClosedInner H (P_cut.support[m]'(by rw [SimpleGraph.Walk.length_support]; omega)) ∧
        Γ.InClosedInner H (P_cut.support[m + 1]'(by rw [SimpleGraph.Walk.length_support]; omega)) := by
      rcases hfz_cut with ⟨_, x, y', hlx, hly, hxy_eq⟩
      have hx_cl : Γ.InClosedInner H x := by
        by_contra hnot; exact Γ.not_insideFlag_of_not_inClosedInner hnot hlx hz_inH
      have hy_cl : Γ.InClosedInner H y' := by
        by_contra hnot
        have ht0 : Γ.InsideFlag H (Γ.map.t0 z_cut) := fun hsf =>
          hz_inH (.trans _ _ _ hsf (.rel _ _ (Or.inl (Or.inl (Γ.map_valid.1.1.t0_t0 z_cut).symm))))
        exact Γ.not_insideFlag_of_not_inClosedInner hnot hly ht0
      rcases Sym2.eq_iff.mp hxy_eq with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact ⟨h1.symm ▸ hx_cl, h2.symm ▸ hy_cl⟩
      · exact ⟨h1.symm ▸ hy_cl, h2.symm ▸ hx_cl⟩
    -- Find `m₁ ≤ m` (last index `≤ m` on `L`) and `m₂ ≥ m + 1` (first index `≥ m + 1` on `L`).
    have hex_m1 : ∃ (m₁ : ℕ) (_ : m₁ ≤ m),
        P_cut.support[m₁]'(by rw [SimpleGraph.Walk.length_support]; omega) ∈ L ∧
        ∀ k (hk : k ≤ P_cut.length), m₁ < k → k ≤ m →
          Γ.InStrictInner H (P_cut.support[k]'(by rw [SimpleGraph.Walk.length_support]; omega)) := by
      let S := (Finset.range (m + 1)).filter fun k =>
        ∃ hk : k < P_cut.support.length, ¬ Γ.InStrictInner H (P_cut.support[k]'hk)
      have hS_ne : S.Nonempty := ⟨0, Finset.mem_filter.mpr
        ⟨Finset.mem_range.mpr (by omega), by rw [SimpleGraph.Walk.length_support]; omega,
          fun hs => hP0_out (Or.inr hs)⟩⟩
      let m₁ := S.max' hS_ne
      rcases Finset.mem_filter.mp (Finset.max'_mem S hS_ne) with ⟨hm1r, _, hm1_not⟩
      have hm1_le : m₁ ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm1r)
      have hall : ∀ k (hk : k ≤ P_cut.length), m₁ < k → k ≤ m →
          Γ.InStrictInner H (P_cut.support[k]'(by rw [SimpleGraph.Walk.length_support]; omega)) := by
        intro k hk h1 h2; by_contra hnot
        have hkS : k ∈ S := Finset.mem_filter.mpr
          ⟨Finset.mem_range.mpr (by omega), by rw [SimpleGraph.Walk.length_support]; omega, hnot⟩
        have := Finset.le_max' S k hkS; omega
      have hm1_on : P_cut.support[m₁]'(by rw [SimpleGraph.Walk.length_support]; omega) ∈ L := by
        rw [← hH_on]
        by_cases hmeq : m₁ = m
        · have hget : P_cut.support[m₁]'(by rw [SimpleGraph.Walk.length_support]; omega) =
              P_cut.support[m]'(by rw [SimpleGraph.Walk.length_support]; omega) := by congr 1
          rw [hget] at hm1_not ⊢
          exact hPm_cl.1.resolve_right hm1_not
        · by_contra hnoton
          have hnotcl : ¬ Γ.InClosedInner H (P_cut.support[m₁]'(by rw [SimpleGraph.Walk.length_support]; omega)) := by
            rintro (h | h); exact hnoton h; exact hm1_not h
          exact Γ.not_inStrictInner_of_adj_not_inClosedInner hH.1 hnotcl
            (walk_step_adj' P_cut m₁ (by omega)) (hall (m₁ + 1) (by omega) (by omega) (by omega))
      exact ⟨m₁, hm1_le, hm1_on, hall⟩
    have hex_m2 : ∃ (m₂ : ℕ) (_ : m + 1 ≤ m₂) (_ : m₂ ≤ P_cut.length),
        P_cut.support[m₂]'(by rw [SimpleGraph.Walk.length_support]; omega) ∈ L ∧
        ∀ k (hk : k ≤ P_cut.length), m + 1 ≤ k → k < m₂ →
          Γ.InStrictInner H (P_cut.support[k]'(by rw [SimpleGraph.Walk.length_support]; omega)) := by
      let S := (Finset.Icc (m + 1) P_cut.length).filter fun k =>
        ∃ hk : k < P_cut.support.length, ¬ Γ.InStrictInner H (P_cut.support[k]'hk)
      have hS_ne : S.Nonempty := ⟨P_cut.length, Finset.mem_filter.mpr
        ⟨Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩, by rw [SimpleGraph.Walk.length_support]; omega,
          fun hs => hPL_out (Or.inr hs)⟩⟩
      let m₂ := S.min' hS_ne
      rcases Finset.mem_filter.mp (Finset.min'_mem S hS_ne) with ⟨hm2i, _, hm2_not⟩
      rcases Finset.mem_Icc.mp hm2i with ⟨hm2_ge, hm2_le⟩
      have hall : ∀ k (hk : k ≤ P_cut.length), m + 1 ≤ k → k < m₂ →
          Γ.InStrictInner H (P_cut.support[k]'(by rw [SimpleGraph.Walk.length_support]; omega)) := by
        intro k hk h1 h2; by_contra hnot
        have hkS : k ∈ S := Finset.mem_filter.mpr
          ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by rw [SimpleGraph.Walk.length_support]; omega, hnot⟩
        have := Finset.min'_le S k hkS; omega
      have hm2_on : P_cut.support[m₂]'(by rw [SimpleGraph.Walk.length_support]; omega) ∈ L := by
        rw [← hH_on]
        by_cases hmeq : m₂ = m + 1
        · have hget : P_cut.support[m₂]'(by rw [SimpleGraph.Walk.length_support]; omega) =
              P_cut.support[m + 1]'(by rw [SimpleGraph.Walk.length_support]; omega) := by congr 1
          rw [hget] at hm2_not ⊢
          exact hPm_cl.2.resolve_right hm2_not
        · by_contra hnoton
          have hnotcl : ¬ Γ.InClosedInner H (P_cut.support[m₂]'(by rw [SimpleGraph.Walk.length_support]; omega)) := by
            rintro (h | h); exact hnoton h; exact hm2_not h
          have hadj : Γ.adj.Adj (P_cut.support[m₂]'(by rw [SimpleGraph.Walk.length_support]; omega))
              (P_cut.support[m₂ - 1]'(by rw [SimpleGraph.Walk.length_support]; omega)) := by
            have h := walk_step_adj' P_cut (m₂ - 1) (by omega)
            have hget : P_cut.support[m₂ - 1 + 1]'(by rw [SimpleGraph.Walk.length_support]; omega) =
                P_cut.support[m₂]'(by rw [SimpleGraph.Walk.length_support]; omega) := by congr 1; omega
            exact (hget ▸ h).symm
          exact Γ.not_inStrictInner_of_adj_not_inClosedInner hH.1 hnotcl hadj
            (hall (m₂ - 1) (by omega) (by omega) (by omega))
      exact ⟨m₂, hm2_ge, hm2_le, hm2_on, hall⟩
    obtain ⟨m₁, hm1_le, hm1_L, hm1_int⟩ := hex_m1
    obtain ⟨m₂, hm2_ge, hm2_le, hm2_L, hm2_int⟩ := hex_m2
    have hγ_int_str : ∀ k (hk : k ≤ P_cut.length), m₁ < k → k < m₂ →
        Γ.InStrictInner H (P_cut.support[k]'(by rw [SimpleGraph.Walk.length_support]; omega)) := by
      intro k hk h1 h2
      by_cases hle : k ≤ m
      · exact hm1_int k hk h1 hle
      · exact hm2_int k hk (by omega) h2
    -- Every edge of `P_cut[m₁..m₂]` is NOT on `L` and has all flags in `InsideFlag H`!
    have hγ_edge_props : ∀ k (hk : k < P_cut.length), m₁ ≤ k → k < m₂ →
        ¬ PlaneGraph.vCycleHasEdge L (s(P_cut.support[k]'(by rw [SimpleGraph.Walk.length_support]; omega),
                             P_cut.support[k + 1]'(by rw [SimpleGraph.Walk.length_support]; omega))) ∧
        ∀ z : Fin Γ.map.F,
          Γ.flagOfEdge (s(P_cut.support[k]'(by rw [SimpleGraph.Walk.length_support]; omega),
                          P_cut.support[k + 1]'(by rw [SimpleGraph.Walk.length_support]; omega))) z →
          Γ.InsideFlag H z := by
      intro k hk h1 h2
      by_cases hk_in1 : m₁ < k
      · have hstr := hγ_int_str k (by omega) hk_in1 (by omega)
        constructor
        · intro heL
          have hmem_L : P_cut.support[k]'(by rw [SimpleGraph.Walk.length_support]; omega) ∈ L := by
            rcases heL with ⟨i, hi, heq⟩
            rcases Sym2.eq_iff.mp heq with ⟨h, _⟩ | ⟨h, _⟩
            · exact h.symm ▸ List.getElem_mem hi
            · exact h.symm ▸ List.getElem_mem (Nat.mod_lt _ (by have := hL.1; omega))
          exact hstr.2.1 ((hH_on _).mpr hmem_L)
        · intro z ⟨hreal_z, a', b', hla, hlb, hpair⟩
          rcases Sym2.eq_iff.mp hpair with ⟨ha', hb'⟩ | ⟨ha', hb'⟩
          · exact (Γ.insideFlag_of_endpoint_inStrictInner
              (v := P_cut.support[k + 1]'(by rw [SimpleGraph.Walk.length_support]; omega)) hH.1 hstr hreal_z
              (Or.inl ⟨hla.trans (congrArg some ha'.symm), hlb.trans (congrArg some hb'.symm)⟩)).2
          · exact (Γ.insideFlag_of_endpoint_inStrictInner
              (v := P_cut.support[k + 1]'(by rw [SimpleGraph.Walk.length_support]; omega)) hH.1 hstr hreal_z
              (Or.inr ⟨hla.trans (congrArg some hb'.symm), hlb.trans (congrArg some ha'.symm)⟩)).2
      · by_cases hk_in2 : k + 1 < m₂
        · have hstr := hγ_int_str (k + 1) (by omega) (by omega) hk_in2
          constructor
          · intro heL
            have hmem_L : P_cut.support[k + 1]'(by rw [SimpleGraph.Walk.length_support]; omega) ∈ L := by
              rcases heL with ⟨i, hi, heq⟩
              rcases Sym2.eq_iff.mp heq with ⟨_, h⟩ | ⟨_, h⟩
              · exact h.symm ▸ List.getElem_mem (Nat.mod_lt _ (by have := hL.1; omega))
              · exact h.symm ▸ List.getElem_mem hi
            exact hstr.2.1 ((hH_on _).mpr hmem_L)
          · intro z ⟨hreal_z, a', b', hla, hlb, hpair⟩
            rcases Sym2.eq_iff.mp hpair with ⟨ha', hb'⟩ | ⟨ha', hb'⟩
            · exact (Γ.insideFlag_of_endpoint_inStrictInner
                (v := P_cut.support[k]'(by rw [SimpleGraph.Walk.length_support]; omega)) hH.1 hstr hreal_z
                (Or.inr ⟨hla.trans (congrArg some ha'.symm), hlb.trans (congrArg some hb'.symm)⟩)).2
            · exact (Γ.insideFlag_of_endpoint_inStrictInner
                (v := P_cut.support[k]'(by rw [SimpleGraph.Walk.length_support]; omega)) hH.1 hstr hreal_z
                (Or.inl ⟨hla.trans (congrArg some hb'.symm), hlb.trans (congrArg some ha'.symm)⟩)).2
        · -- Single-edge chord: `k = m₁ = m` and `m₂ = m + 1`!
          have hkm : k = m := by omega
          subst hkm
          constructor
          · intro heL
            exact hz_notH ((Γ.onCycle_iff_vCycleHasEdge hH hH_len hH_lab z_cut).mpr ⟨_, heL, hfz_cut⟩)
          · intro z hfz
            rcases hfz_cut with ⟨hreal1, u1, v1, hu1, hv1, hp1⟩
            rcases hfz with ⟨hreal2, u2, v2, hu2, hv2, hp2⟩
            have hse : Γ.map.toMap.SameEdge z_cut z := by
              refine Γ.map_valid.2.2.2 z_cut z hreal1 hreal2 ?_
              rw [hu1, hv1, hu2, hv2, Sym2.eq_iff]
              rcases Sym2.eq_iff.mp (hp1.symm.trans hp2) with ⟨h1, h2⟩ | ⟨h1, h2⟩
              · exact Or.inl ⟨congrArg some h1, congrArg some h2⟩
              · exact Or.inr ⟨congrArg some h1, congrArg some h2⟩
            have hsfs : Γ.map.toMap.SameFaceSide H z_cut z := by
              rcases (Γ.map.toMap.sameEdge_iff Γ.map_valid.1.1).mp hse with rfl | rfl | rfl | rfl
              · exact .refl _
              · exact .rel _ _ (Or.inl (Or.inl rfl))
              · exact .rel _ _ (Or.inr ⟨rfl, hz_notH⟩)
              · exact .trans _ _ _ (.rel _ _ (Or.inl (Or.inl rfl)))
                  (.rel _ _ (Or.inr ⟨Γ.map_valid.1.1.t0_t2 z_cut, fun h => hz_notH (by
                    rcases h with ⟨c, hc, hse'⟩; exact ⟨c, hc, hse'.trans (Γ.map.toMap.sameEdge_t0 z_cut).symm⟩)⟩))
            exact fun h => hz_inH (.trans _ _ _ h hsfs.symm)
    -- Step 3: Both endpoints `P_cut[m₁], P_cut[m₂]` lie in `A.support ∩ D.Q.support` (strictly internal to `A`)!
    have hend_in_AQ : ∀ (idx : ℕ) (hidx : idx ≤ P_cut.length),
        P_cut.support[idx]'(by rw [SimpleGraph.Walk.length_support]; omega) ∈ L →
        (∃ e ∈ P_cut.edges, P_cut.support[idx]'(by rw [SimpleGraph.Walk.length_support]; omega) ∈ e ∧ ¬ PlaneGraph.vCycleHasEdge L e) →
        P_cut.support[idx]'(by rw [SimpleGraph.Walk.length_support]; omega) ∈ A.support ∧
        P_cut.support[idx]'(by rw [SimpleGraph.Walk.length_support]; omega) ∈ D.Q.support := by
      intro idx hidx hmemL ⟨e, heP, hxe, henotL⟩
      have hxA : P_cut.support[idx]'(by rw [SimpleGraph.Walk.length_support]; omega) ∈ A.support := by
        rcases (hL_verts _).mp hmemL with hA | hP
        · exact hA
        · rw [hPp_supp] at hP
          exact absurd (walk_verts_sub_T' D.P_T D.hvT _ hP) (hPcut_disj_T _ (List.getElem_mem _))
      have hxQ : P_cut.support[idx]'(by rw [SimpleGraph.Walk.length_support]; omega) ∈ D.Q.support := by
        by_contra hnotQ
        exact henotL ((hL_edges e).mpr (Or.inl (hA_2edge _ hxA hnotQ e heP hxe)))
      exact ⟨hxA, hxQ⟩
    have hm1_AQ := hend_in_AQ m₁ (by omega) hm1_L ⟨_, (walk_mem_edges_iff_adj_idx P_cut _).mpr ⟨m₁, by omega, rfl⟩,
      Sym2.mem_iff.mpr (Or.inl rfl), (hγ_edge_props m₁ (by omega) le_rfl (by omega)).1⟩
    have hm2_AQ := hend_in_AQ m₂ hm2_le hm2_L ⟨_, (walk_mem_edges_iff_adj_idx P_cut _).mpr ⟨m₂ - 1, by omega, rfl⟩,
      by have hget : P_cut.support[m₂ - 1 + 1]'(by rw [SimpleGraph.Walk.length_support]; omega) =
           P_cut.support[m₂]'(by rw [SimpleGraph.Walk.length_support]; omega) := by congr 1; omega
         rw [hget]; exact Sym2.mem_iff.mpr (Or.inr rfl),
      by have := (hγ_edge_props (m₂ - 1) (by omega) (by omega) (by omega)).1; exact this⟩
    -- Get indices `ia1, ia2` in `A.support` (`0 < ia1, ia2 < A.length`, `ia1 ≠ ia2`) and orient `γ` so `i₁ < i₂`!
    obtain ⟨ia1, hia1, hia1_eq⟩ := List.mem_iff_getElem.mp hm1_AQ.1
    obtain ⟨ia2, hia2, hia2_eq⟩ := List.mem_iff_getElem.mp hm2_AQ.1
    have hlenA := SimpleGraph.Walk.length_support A
    have hia_int : ∀ ia (hia : ia ≤ A.length), A.support[ia]'(by omega) ∈ P_cut.support → 0 < ia ∧ ia < A.length := by
      intro ia hia hmemP
      constructor
      · by_contra h; have : ia = 0 := by omega
        have hget : A.support[ia]'(by omega) = D.u :=
          (by congr 1 : A.support[ia]'(by omega) = A.support[0]'(by omega)).trans (walk_support_zero' A)
        exact hPcut_disj_T D.u (hget ▸ hmemP) D.huT
      · by_contra h; have : ia = A.length := by omega
        have hget : A.support[ia]'(by omega) = D.v :=
          (by congr 1 : A.support[ia]'(by omega) = A.support[A.length]'(by omega)).trans (walk_support_last' A)
        exact hPcut_disj_T D.v (hget ▸ hmemP) D.hvT
    have hia1_b := hia_int ia1 (by omega) (by rw [hia1_eq]; exact List.getElem_mem _)
    have hia2_b := hia_int ia2 (by omega) (by rw [hia2_eq]; exact List.getElem_mem _)
    have hia_ne : ia1 ≠ ia2 := by
      intro heq
      have hpeq : P_cut.support[m₁]'(by rw [SimpleGraph.Walk.length_support]; omega) =
          P_cut.support[m₂]'(by rw [SimpleGraph.Walk.length_support]; omega) := by
        rw [← hia1_eq, ← hia2_eq]; congr 1
      have hinj := List.nodup_iff_injective_getElem.mp hP_cut.1.1.support_nodup
      have := Fin.mk.inj (hinj (a₁ := ⟨m₁, by rw [SimpleGraph.Walk.length_support]; omega⟩)
        (a₂ := ⟨m₂, by rw [SimpleGraph.Walk.length_support]; omega⟩) hpeq); omega
    -- Build oriented simple chord `γ : Γ.adj.Walk A[i₁] A[i₂]` with `0 < i₁ < i₂ < A.length`!
    have hex_γ : ∃ (i₁ i₂ : ℕ) (_ : 0 < i₁) (_ : i₁ < i₂) (_ : i₂ < A.length)
        (γ : Γ.adj.Walk (A.support[i₁]'(by omega)) (A.support[i₂]'(by omega))),
        γ.IsPath ∧ 1 ≤ γ.length ∧
        A.support[i₁]'(by omega) ∈ D.Q.support ∧ A.support[i₂]'(by omega) ∈ D.Q.support ∧
        (∀ x ∈ γ.support, ∃ (k : ℕ) (hk : k ≤ P_cut.length), m₁ ≤ k ∧ k ≤ m₂ ∧
          P_cut.support[k]'(by rw [SimpleGraph.Walk.length_support]; omega) = x) ∧
        (∀ x ∈ γ.support.tail.dropLast, Γ.InStrictInner H x) ∧
        (∀ e ∈ γ.edges, e ∈ P_cut.edges ∧ ¬ PlaneGraph.vCycleHasEdge L e ∧ ∀ z, Γ.flagOfEdge e z → Γ.InsideFlag H z) ∧
        (∀ x ∈ γ.support.tail.dropLast, ∀ e ∈ P_cut.edges, x ∈ e → e ∈ γ.edges) ∧
        ((P_cut.support[m₁]'(by rw [SimpleGraph.Walk.length_support]; omega) = A.support[i₁]'(by omega) ∧
          P_cut.support[m₂]'(by rw [SimpleGraph.Walk.length_support]; omega) = A.support[i₂]'(by omega)) ∨
         (P_cut.support[m₁]'(by rw [SimpleGraph.Walk.length_support]; omega) = A.support[i₂]'(by omega) ∧
          P_cut.support[m₂]'(by rw [SimpleGraph.Walk.length_support]; omega) = A.support[i₁]'(by omega))) := by
      let sl := walkSlice P_cut m₁ m₂ (by omega) hm2_le
      have hsl_p : sl.2.2.IsPath := walkSlice_isPath P_cut m₁ m₂ (by omega) hm2_le hP_cut.1.1
      have hsl_len : sl.2.2.length = m₂ - m₁ := by
        have h1 := SimpleGraph.Walk.length_support sl.2.2
        have h2 : sl.2.2.support.length = m₂ - m₁ + 1 := by
          rw [walkSlice_support, List.length_take, List.length_drop, SimpleGraph.Walk.length_support]; omega
        omega
      have hsl_1 : sl.1 = P_cut.support[m₁]'(by rw [SimpleGraph.Walk.length_support]; omega) := walkSlice_fst _ _ _ _ _
      have hsl_2 : sl.2.1 = P_cut.support[m₂]'(by rw [SimpleGraph.Walk.length_support]; omega) := walkSlice_snd _ _ _ _ _
      have hsl_int : ∀ x ∈ sl.2.2.support.tail.dropLast, Γ.InStrictInner H x := by
        intro x hx
        have hne := walk_mem_intern_ne_ends (G := Γ.toFinSimpleGraph) sl.2.2 hsl_p hx
        obtain ⟨k, hk, h1, h2, rfl⟩ := (mem_walkSlice_support_iff P_cut m₁ m₂ (by omega) hm2_le x).mp
          (List.mem_of_mem_tail (List.dropLast_subset _ hx))
        have hk1 : m₁ < k := by
          by_contra h; have : k = m₁ := by omega
          exact hne.1 (hsl_1 ▸ by congr 1)
        have hk2 : k < m₂ := by
          by_contra h; have : k = m₂ := by omega
          exact hne.2 (hsl_2 ▸ by congr 1)
        exact hγ_int_str k hk hk1 hk2
      have hsl_edges : ∀ e ∈ sl.2.2.edges, e ∈ P_cut.edges ∧ ¬ PlaneGraph.vCycleHasEdge L e ∧
          ∀ z, Γ.flagOfEdge e z → Γ.InsideFlag H z := by
        intro e he
        have heP := walkSlice_edges_subset P_cut m₁ m₂ (by omega) hm2_le e he
        obtain ⟨j, hj, rfl⟩ := (walk_mem_edges_iff_adj_idx sl.2.2 e).mp he
        have hget_sl : ∀ (t : ℕ) (ht : t ≤ sl.2.2.length),
            sl.2.2.support[t]'(by rw [SimpleGraph.Walk.length_support]; omega) =
            P_cut.support[m₁ + t]'(by rw [SimpleGraph.Walk.length_support]; omega) := by
          intro t ht
          have hsup := walkSlice_support P_cut m₁ m₂ (by omega) hm2_le
          have hlt : t < ((P_cut.support.drop m₁).take (m₂ - m₁ + 1)).length := by
            rw [← hsup, SimpleGraph.Walk.length_support]; change t < sl.2.2.length + 1; omega
          trans ((P_cut.support.drop m₁).take (m₂ - m₁ + 1))[t]'hlt
          · congr 1
          · simp only [List.getElem_take, List.getElem_drop]
        have hadd : m₁ + (j + 1) = m₁ + j + 1 := by omega
        have hget1 : P_cut.support[m₁ + (j + 1)]'(by rw [SimpleGraph.Walk.length_support]; omega) =
            P_cut.support[m₁ + j + 1]'(by rw [SimpleGraph.Walk.length_support]; omega) := by congr 1
        rw [hget_sl j (by omega), hget_sl (j + 1) (by omega), hget1] at heP ⊢
        have hp := hγ_edge_props (m₁ + j) (by omega) (by omega) (by omega)
        exact ⟨heP, hp.1, hp.2⟩
      have hsl_2e : ∀ x ∈ sl.2.2.support.tail.dropLast, ∀ e ∈ P_cut.edges, x ∈ e → e ∈ sl.2.2.edges := by
        intro x hx e heP hxe
        have hne := walk_mem_intern_ne_ends (G := Γ.toFinSimpleGraph) sl.2.2 hsl_p hx
        obtain ⟨k, hk, h1, h2, rfl⟩ := (mem_walkSlice_support_iff P_cut m₁ m₂ (by omega) hm2_le x).mp
          (List.mem_of_mem_tail (List.dropLast_subset _ hx))
        have hk1 : m₁ < k := by
          by_contra h; have : k = m₁ := by omega
          exact hne.1 (hsl_1 ▸ by congr 1)
        have hk2 : k < m₂ := by
          by_contra h; have : k = m₂ := by omega
          exact hne.2 (hsl_2 ▸ by congr 1)
        have hget_sl : ∀ (t : ℕ) (ht : t ≤ sl.2.2.length),
            sl.2.2.support[t]'(by rw [SimpleGraph.Walk.length_support]; omega) =
            P_cut.support[m₁ + t]'(by rw [SimpleGraph.Walk.length_support]; omega) := by
          intro t ht
          have hsup := walkSlice_support P_cut m₁ m₂ (by omega) hm2_le
          have hlt : t < ((P_cut.support.drop m₁).take (m₂ - m₁ + 1)).length := by
            rw [← hsup, SimpleGraph.Walk.length_support]; change t < sl.2.2.length + 1; omega
          trans ((P_cut.support.drop m₁).take (m₂ - m₁ + 1))[t]'hlt
          · congr 1
          · simp only [List.getElem_take, List.getElem_drop]
        rcases path_incident_edges_of_internal P_cut hP_cut.1.1 (by omega) (by omega) heP hxe with rfl | rfl
        · rw [walk_mem_edges_iff_adj_idx]
          refine ⟨k - 1 - m₁, by omega, ?_⟩
          rw [hget_sl (k - 1 - m₁) (by omega), hget_sl (k - 1 - m₁ + 1) (by omega)]
          congr 1 <;> [congr 1; congr 1] <;> omega
        · rw [walk_mem_edges_iff_adj_idx]
          refine ⟨k - m₁, by omega, ?_⟩
          rw [hget_sl (k - m₁) (by omega), hget_sl (k - m₁ + 1) (by omega)]
          congr 1 <;> [congr 1; congr 1] <;> omega
      rcases lt_or_gt_of_ne hia_ne with hlt | hgt
      · refine ⟨ia1, ia2, hia1_b.1, hlt, hia2_b.2, sl.2.2.copy (hsl_1.trans hia1_eq.symm) (hsl_2.trans hia2_eq.symm),
          by simpa [SimpleGraph.Walk.isPath_copy] using hsl_p, by simp [hsl_len]; omega,
          hia1_eq ▸ hm1_AQ.2, hia2_eq ▸ hm2_AQ.2,
          fun x hx => (mem_walkSlice_support_iff P_cut m₁ m₂ (by omega) hm2_le x).mp (by simpa [SimpleGraph.Walk.support_copy] using hx),
          fun x hx => hsl_int x (by simpa [SimpleGraph.Walk.support_copy] using hx),
          fun e he => hsl_edges e (by simpa [SimpleGraph.Walk.edges_copy] using he),
          fun x hx e heP hxe => by simpa [SimpleGraph.Walk.edges_copy] using hsl_2e x (by simpa [SimpleGraph.Walk.support_copy] using hx) e heP hxe,
          Or.inl ⟨hia1_eq.symm, hia2_eq.symm⟩⟩
      · have hrev_int : ∀ x ∈ sl.2.2.reverse.support.tail.dropLast, x ∈ sl.2.2.support.tail.dropLast := by
          intro x hx
          have hne := walk_mem_intern_ne_ends (G := Γ.toFinSimpleGraph) sl.2.2.reverse (hsl_p.reverse) hx
          have hsup : x ∈ sl.2.2.support := by
            have := List.mem_of_mem_tail (List.dropLast_subset _ hx)
            rwa [SimpleGraph.Walk.support_reverse, List.mem_reverse] at this
          exact mem_intern_of_mem_support (G := Γ.toFinSimpleGraph) sl.2.2 hsl_p hsup hne.2 hne.1
        refine ⟨ia2, ia1, hia2_b.1, hgt, hia1_b.2,
          sl.2.2.reverse.copy (hsl_2.trans hia2_eq.symm) (hsl_1.trans hia1_eq.symm),
          by rw [SimpleGraph.Walk.isPath_copy]; exact hsl_p.reverse, by simp [hsl_len]; omega,
          hia2_eq ▸ hm2_AQ.2, hia1_eq ▸ hm1_AQ.2,
          fun x hx => by
            rw [SimpleGraph.Walk.support_copy, SimpleGraph.Walk.support_reverse, List.mem_reverse] at hx
            exact (mem_walkSlice_support_iff P_cut m₁ m₂ (by omega) hm2_le x).mp hx,
          fun x hx => hsl_int x (hrev_int x (by simpa [SimpleGraph.Walk.support_copy] using hx)),
          fun e he => by
            rw [SimpleGraph.Walk.edges_copy, SimpleGraph.Walk.edges_reverse, List.mem_reverse] at he
            exact hsl_edges e he,
          fun x hx e heP hxe => by
            rw [SimpleGraph.Walk.edges_copy, SimpleGraph.Walk.edges_reverse, List.mem_reverse]
            exact hsl_2e x (hrev_int x (by simpa [SimpleGraph.Walk.support_copy] using hx)) e heP hxe,
          Or.inr ⟨hia1_eq.symm, hia2_eq.symm⟩⟩
    obtain ⟨i₁, i₂, hi1_0, hi12, hi2_L, γ, hγ_p, hγ_len, hi1_Q, hi2_Q, hγ_Pcut, hγ_intH, hγ_edges, hγ_2e, hγ_ends⟩ := hex_γ
    -- Obtain `Q`-indices `q₁ < q₂` of `A[i₁], A[i₂]` and `A`-index `i_hit` of `v_hit`!
    obtain ⟨q₁, hq1_sup, hq1_eq⟩ := List.mem_iff_getElem.mp hi1_Q
    obtain ⟨q₂, hq2_sup, hq2_eq⟩ := List.mem_iff_getElem.mp hi2_Q
    have hlenQ := SimpleGraph.Walk.length_support D.Q
    have hq12 : q₁ < q₂ := hA_ord i₁ i₂ (by omega) (by omega) hi12 q₁ q₂ (by omega) (by omega) hq1_eq.symm hq2_eq.symm
    have hq1_0 : 0 < q₁ := by
      by_contra h; have : q₁ = 0 := by omega
      have hget : D.Q.support[q₁]'hq1_sup = D.u :=
        (by congr 1 : D.Q.support[q₁]'hq1_sup = D.Q.support[0]'(by omega)).trans (walk_support_zero' D.Q)
      have huP : D.u ∈ P_cut.support := by
        obtain ⟨k, _, _, _, hk⟩ := hγ_Pcut _ γ.start_mem_support
        rw [← hget, hq1_eq, ← hk]; exact List.getElem_mem _
      exact hPcut_disj_T D.u huP D.huT
    have hq2_L : q₂ < D.Q.length := by
      by_contra h; have : q₂ = D.Q.length := by omega
      have hget : D.Q.support[q₂]'hq2_sup = D.v :=
        (by congr 1 : D.Q.support[q₂]'hq2_sup = D.Q.support[D.Q.length]'(by omega)).trans (walk_support_last' D.Q)
      have hvP : D.v ∈ P_cut.support := by
        obtain ⟨k, _, _, _, hk⟩ := hγ_Pcut _ γ.end_mem_support
        rw [← hget, hq2_eq, ← hk]; exact List.getElem_mem _
      exact hPcut_disj_T D.v hvP D.hvT
    obtain ⟨i_hit, hihit_sup, hihit_eq⟩ := List.mem_iff_getElem.mp hv_hit_A
    have hihit_ne1 : i_hit ≠ i₁ := fun heq => by
      obtain ⟨k, _, _, _, hk⟩ := hγ_Pcut _ γ.start_mem_support
      have : v_hit = P_cut.support[k]'(by rw [SimpleGraph.Walk.length_support]; omega) := by
        rw [← hihit_eq, hk]; congr 1
      exact hhit_not_Pcut (this ▸ List.getElem_mem _)
    have hihit_ne2 : i_hit ≠ i₂ := fun heq => by
      obtain ⟨k, _, _, _, hk⟩ := hγ_Pcut _ γ.end_mem_support
      have : v_hit = P_cut.support[k]'(by rw [SimpleGraph.Walk.length_support]; omega) := by
        rw [← hihit_eq, hk]; congr 1
      exact hhit_not_Pcut (this ▸ List.getElem_mem _)
    -- Case 1: `i₁ < i_hit < i₂` → `q₁ < k_hit < q₂` → RETURN `γ`!
    by_cases hbetween : i₁ < i_hit ∧ i_hit < i₂
    · have hq1_hit : q₁ < k_hit :=
        hA_ord i₁ i_hit (by omega) (by omega) hbetween.1 q₁ k_hit (by omega) (by omega) hq1_eq.symm hihit_eq
      have hhit_q2 : k_hit < q₂ :=
        hA_ord i_hit i₂ (by omega) (by omega) hbetween.2 k_hit q₂ (by omega) (by omega) hihit_eq hq2_eq.symm
      refine ⟨q₁, q₂, hq1_0, hq1_hit, hhit_q2, hq2_L, γ.copy hq1_eq.symm hq2_eq.symm,
        by simpa [SimpleGraph.Walk.isPath_copy] using hγ_p, by simpa using hγ_len,
        fun x hx => by
          obtain ⟨k, _, _, _, rfl⟩ := hγ_Pcut x (by simpa [SimpleGraph.Walk.support_copy] using hx)
          exact List.getElem_mem _,
        fun x hx => hR_rows_of_ends γ hi1_Q hi2_Q ⟨m₁, m₂, by omega, hm2_le, hγ_Pcut, hγ_ends⟩ x
          (by simpa [SimpleGraph.Walk.support_copy] using hx),
        fun k hk hk0 hkL => ?_⟩
      have hmem_int : (γ.copy hq1_eq.symm hq2_eq.symm).support[k]'(by rw [SimpleGraph.Walk.length_support]; omega) ∈
          γ.support.tail.dropLast := by
        have hsup : γ.support[k]'(by rw [SimpleGraph.Walk.length_support]; simpa using hk) ∈ γ.support := List.getElem_mem _
        have hnd := hγ_p.support_nodup
        have hinj := List.nodup_iff_injective_getElem.mp hnd
        have hne1 : γ.support[k]'(by rw [SimpleGraph.Walk.length_support]; simpa using hk) ≠ A.support[i₁]'(by omega) := by
          intro h; have := Fin.mk.inj (hinj (a₁ := ⟨k, by rw [SimpleGraph.Walk.length_support]; simpa using hk⟩)
            (a₂ := ⟨0, by rw [SimpleGraph.Walk.length_support]; omega⟩) (h.trans (walk_support_zero' γ).symm)); omega
        have hne2 : γ.support[k]'(by rw [SimpleGraph.Walk.length_support γ]; simpa using hk) ≠ A.support[i₂]'(by omega) := by
          intro h; have := Fin.mk.inj (hinj (a₁ := ⟨k, by rw [SimpleGraph.Walk.length_support γ]; simpa using hk⟩)
            (a₂ := ⟨γ.length, by rw [SimpleGraph.Walk.length_support γ]; exact Nat.lt_succ_self _⟩) (h.trans (walk_support_last' γ).symm))
          simp only [SimpleGraph.Walk.length_copy] at hkL; omega
        have hcopy : (γ.copy hq1_eq.symm hq2_eq.symm).support[k]'(by rw [SimpleGraph.Walk.length_support]; omega) =
            γ.support[k]'(by rw [SimpleGraph.Walk.length_support]; simpa using hk) := by
          simp [SimpleGraph.Walk.support_copy]
        rw [hcopy]
        exact mem_intern_of_mem_support (G := Γ.toFinSimpleGraph) γ hγ_p hsup hne1 hne2
      exact inStrictInner_of_insideFlag_sub Γ hH D.hC hH_sub (hγ_intH _ hmem_int)
    · -- Case 2: `i_hit < i₁ ∨ i₂ < i_hit` → replace `A[i₁..i₂]` by `γ`, strictly reducing `#{InsideFlag H}`!
      have hhit_out : i_hit < i₁ ∨ i₂ < i_hit := by omega
      -- Match `L[i₁] = A[i₁]` and `L[i₂] = A[i₂]` for `split_realCycle_by_chord`.
      have hL_getA : ∀ (idx : ℕ) (hidx : idx < A.length),
          L[idx]'(by omega) = A.support[idx]'(by omega) := by
        intro idx hidx
        have hdl_len : A.support.dropLast.length = A.length := by
          rw [List.length_dropLast, SimpleGraph.Walk.length_support]; omega
        have h1 : L[idx]'(by omega) = (A.support.dropLast ++ P_plane.support.dropLast)[idx]'(by rw [← hL_eq]; omega) := by
          congr 1
        rw [h1, List.getElem_append_left (by rw [hdl_len]; exact hidx)]
        exact List.getElem_dropLast (by rw [hdl_len]; exact hidx)
      have hLi1 : L[i₁]'(by omega) = A.support[i₁]'(by omega) := hL_getA i₁ (by omega)
      have hLi2 : L[i₂]'(by omega) = A.support[i₂]'(by omega) := hL_getA i₂ hi2_L
      let γL : Γ.adj.Walk (L[i₁]'(by omega)) (L[i₂]'(by omega)) := γ.copy hLi1.symm hLi2.symm
      obtain ⟨L₁, L₂, C₁, C₂, _, hL₂, hC₁, hC₂, _, ⟨hC₂_len, hC₂_lab⟩, _, hL₂_m, _, _, hC₁_sub, hC₂_sub,
        hcov, hdisj, ⟨x1, hx1⟩, _, _, hC₂_edges, _, ⟨hL2_len, hL2_arc, hL2_γ⟩⟩ :=
        Γ.split_realCycle_by_chord hL hH hH_len hH_lab hi12 (by omega) γL
          (by simpa [γL, SimpleGraph.Walk.isPath_copy] using hγ_p)
          (fun x hx => by
            have hstr := hγ_intH x (by simpa [γL, SimpleGraph.Walk.support_copy] using hx)
            exact fun hmem => hstr.2.1 ((hH_on x).mpr hmem))
          (fun e he => (hγ_edges e (by simpa [γL, SimpleGraph.Walk.edges_copy] using he)).2.1)
          (fun e he z hfz => (hγ_edges e (by simpa [γL, SimpleGraph.Walk.edges_copy] using he)).2.2 z hfz)
      -- Construct the shortcutted path `A' = A[0..i₁] ++ γ ++ A[i₂..end]`!
      let sl1 := walkSlice A 0 i₁ (Nat.zero_le _) (by omega)
      let sl2 := walkSlice A i₂ A.length (by omega) le_rfl
      have hsl1_1 : sl1.1 = D.u := (walkSlice_fst A 0 i₁ _ _).trans (walk_support_zero' A)
      have hsl1_2 : sl1.2.1 = A.support[i₁]'(by omega) := walkSlice_snd A 0 i₁ _ _
      have hsl2_1 : sl2.1 = A.support[i₂]'(by omega) := walkSlice_fst A i₂ A.length _ _
      have hsl2_2 : sl2.2.1 = D.v := (walkSlice_snd A i₂ A.length _ _).trans (walk_support_last' A)
      let p1 : Γ.adj.Walk D.u (A.support[i₁]'(by omega)) := sl1.2.2.copy hsl1_1 hsl1_2
      let p2 : Γ.adj.Walk (A.support[i₂]'(by omega)) D.v := sl2.2.2.copy hsl2_1 hsl2_2
      let A' : Γ.adj.Walk D.u D.v := p1.append (γ.append p2)
      -- Verify `A'.IsPath`, `A'` disjoint from `P_plane`, and `vCycleHasEdge L' ↔ vCycleHasEdge L₂`!
      have hp1_supp : ∀ x, x ∈ p1.support ↔ ∃ (k : ℕ) (hk : k ≤ A.length), k ≤ i₁ ∧ A.support[k]'(by omega) = x := fun x => by
        simp only [p1, SimpleGraph.Walk.support_copy, sl1, mem_walkSlice_support_iff]; simp
      have hp2_supp : ∀ x, x ∈ p2.support ↔ ∃ (k : ℕ) (hk : k ≤ A.length), i₂ ≤ k ∧ A.support[k]'(by omega) = x := fun x => by
        simp only [p2, SimpleGraph.Walk.support_copy, sl2, mem_walkSlice_support_iff]
        exact ⟨fun ⟨k, hk, h1, _, h⟩ => ⟨k, hk, h1, h⟩, fun ⟨k, hk, h1, h⟩ => ⟨k, hk, h1, hk, h⟩⟩
      have hA'_path : A'.IsPath := by
        rw [SimpleGraph.Walk.isPath_def]
        have hp1_p : p1.IsPath := by simpa [p1, SimpleGraph.Walk.isPath_copy] using walkSlice_isPath A 0 i₁ _ _ hA_path
        have hp2_p : p2.IsPath := by simpa [p2, SimpleGraph.Walk.isPath_copy] using walkSlice_isPath A i₂ A.length _ _ hA_path
        have hinjA := List.nodup_iff_injective_getElem.mp hA_path.support_nodup
        -- `γ.append p2` is a path (only meet at `A[i₂]`).
        have hγp2_p : (γ.append p2).IsPath := by
          rw [SimpleGraph.Walk.isPath_def, SimpleGraph.Walk.support_append_eq_support_dropLast_append, List.nodup_append]
          refine ⟨hγ_p.support_nodup.sublist (List.dropLast_sublist _), hp2_p.support_nodup, fun x hx1 y' hy2 hxy => ?_⟩
          subst hxy
          rcases (hp2_supp x).mp hy2 with ⟨k, hk, hk2, rfl⟩
          by_cases hkeq : A.support[k]'(by omega) = A.support[i₁]'(by omega)
          · have := Fin.mk.inj (hinjA (a₁ := ⟨k, by omega⟩) (a₂ := ⟨i₁, by omega⟩) hkeq); omega
          · have hx_int : A.support[k]'(by omega) ∈ γ.support.tail.dropLast := by
              have hne2 : A.support[k]'(by omega) ≠ A.support[i₂]'(by omega) := by
                intro h
                have hndγ := hγ_p.support_nodup
                rw [← List.dropLast_append_getLast γ.support_ne_nil, SimpleGraph.Walk.getLast_support,
                  List.nodup_append] at hndγ
                exact hndγ.2.2 _ hx1 _ (List.mem_singleton_self _) h
              exact mem_intern_of_mem_support (G := Γ.toFinSimpleGraph) γ hγ_p (List.dropLast_subset _ hx1) hkeq hne2
            exact (hγ_intH _ hx_int).2.1 ((hH_on _).mpr ((hL_verts _).mpr (Or.inl (List.getElem_mem _))))
        rw [SimpleGraph.Walk.support_append_eq_support_dropLast_append, List.nodup_append]
        refine ⟨hp1_p.support_nodup.sublist (List.dropLast_sublist _), hγp2_p.support_nodup, fun x hx1 y' hy2 hxy => ?_⟩
        subst hxy
        have hx_ne_i1 : x ≠ A.support[i₁]'(by omega) := by
          intro h
          have hnd1 := hp1_p.support_nodup
          rw [← List.dropLast_append_getLast p1.support_ne_nil, SimpleGraph.Walk.getLast_support,
            List.nodup_append] at hnd1
          exact hnd1.2.2 _ hx1 _ (List.mem_singleton_self _) h
        rcases (hp1_supp x).mp (List.dropLast_subset _ hx1) with ⟨k1, hk1, hle1, rfl⟩
        have hk1_lt : k1 < i₁ := by
          by_contra h; have : k1 = i₁ := by omega
          exact hx_ne_i1 (by congr 1)
        rcases (SimpleGraph.Walk.mem_support_append_iff _ _).mp hy2 with hxγ | hxp2
        · have hx_ne_i2 : A.support[k1]'(by omega) ≠ A.support[i₂]'(by omega) := fun h => by
            have := Fin.mk.inj (hinjA (a₁ := ⟨k1, by omega⟩) (a₂ := ⟨i₂, by omega⟩) h); omega
          have hx_int := mem_intern_of_mem_support (G := Γ.toFinSimpleGraph) γ hγ_p hxγ hx_ne_i1 hx_ne_i2
          exact (hγ_intH _ hx_int).2.1 ((hH_on _).mpr ((hL_verts _).mpr (Or.inl (List.getElem_mem _))))
        · rcases (hp2_supp _).mp hxp2 with ⟨k2, hk2, hge2, hkeq⟩
          have := Fin.mk.inj (hinjA (a₁ := ⟨k1, by omega⟩) (a₂ := ⟨k2, by omega⟩) hkeq.symm); omega
      have hA'_disj : ∀ x ∈ A'.support.tail.dropLast, x ∉ P_plane.support := by
        intro x hx hxP
        have hne := walk_mem_intern_ne_ends (G := Γ.toFinSimpleGraph) A' hA'_path hx
        have hsup : x ∈ A'.support := List.mem_of_mem_tail (List.dropLast_subset _ hx)
        rcases (SimpleGraph.Walk.mem_support_append_iff _ _).mp hsup with hx1 | hx2
        · rcases (hp1_supp x).mp hx1 with ⟨k, hk, hle, rfl⟩
          exact hA_disj _ (mem_intern_of_mem_support (G := Γ.toFinSimpleGraph) A hA_path (List.getElem_mem _) hne.1 hne.2) hxP
        · rcases (SimpleGraph.Walk.mem_support_append_iff _ _).mp hx2 with hxγ | hxp2
          · obtain ⟨k, _, _, _, rfl⟩ := hγ_Pcut x hxγ
            rw [hPp_supp] at hxP
            exact hPcut_disj_T _ (List.getElem_mem _) (walk_verts_sub_T' D.P_T D.hvT _ hxP)
          · rcases (hp2_supp x).mp hxp2 with ⟨k, hk, hge, rfl⟩
            exact hA_disj _ (mem_intern_of_mem_support (G := Γ.toFinSimpleGraph) A hA_path (List.getElem_mem _) hne.1 hne.2) hxP
      have hA'_len_ge : 2 ≤ A'.length := by
        have : A'.length = p1.length + (γ.length + p2.length) := by simp [A']
        have hp1_l : p1.length = i₁ := by
          have h1 := SimpleGraph.Walk.length_support p1
          have h2 : sl1.2.2.support.length = i₁ + 1 := by
            rw [walkSlice_support, List.length_take, List.length_drop, SimpleGraph.Walk.length_support]; omega
          have h3 : p1.support.length = sl1.2.2.support.length := by simp [p1, SimpleGraph.Walk.support_copy]
          omega
        omega
      obtain ⟨hL', hL'_verts, hL'_edges⟩ :=
        PlaneGraph.isVertexCycle_of_two_paths A' P_plane hA'_path hPp_path D.huv hA'_disj (by omega)
      set L' := A'.support.dropLast ++ P_plane.support.dropLast
      obtain ⟨H', hH', hH'_len, hH'_lab, hH'_on⟩ := Γ.realCycle_of_cycleVerts L' hL'.1 hL'.2.1 (fun i => hL'.2.2 i.1 i.2)
      -- Prove `vCycleHasEdge L' e ↔ vCycleHasEdge L₂ e` via `chord_split_edges_eq`.
      have hL'_eq_L₂_edges : ∀ e, PlaneGraph.vCycleHasEdge L' e ↔ PlaneGraph.vCycleHasEdge L₂ e :=
        chord_split_edges_eq A P_plane hPp_pos hL_eq hLlen_eq hi1_0 hi12 hi2_L hLi1 hLi2 γ hγ_len γL rfl
          hL2_len hL2_arc hL2_γ p1 p2 rfl rfl hL'_edges
      have hH'_iff_C₂ : ∀ f, Γ.InsideFlag H' f ↔ Γ.InsideFlag C₂ f :=
        insideFlag_iff_of_same_edges Γ hL' hL₂ hH' hC₂ hH'_len hH'_lab hC₂_len hC₂_lab hL'_eq_L₂_edges
      -- Strict cardinality decrease: `#{InsideFlag H'} < #{InsideFlag H} = N`!
      have hcard_lt : (Finset.univ.filter fun f : Fin Γ.map.F => Γ.InsideFlag H' f).card < N := by
        rw [← hcard]
        refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨fun f hf => ?_, fun heq => ?_⟩)
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hf ⊢
          exact hC₂_sub f ((hH'_iff_C₂ f).mp hf)
        · have hx1_in : x1 ∈ Finset.univ.filter fun f : Fin Γ.map.F => Γ.InsideFlag H f := by
            simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact hC₁_sub x1 hx1
          rw [← heq] at hx1_in
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx1_in
          exact hdisj x1 ⟨hx1, (hH'_iff_C₂ x1).mp hx1_in⟩
      -- Verify all remaining invariants for `A'` and apply `ih`!
      have hA'_hit : v_hit ∈ A'.support := by
        rcases hhit_out with hlt | hgt
        · exact (SimpleGraph.Walk.mem_support_append_iff _ _).mpr (Or.inl ((hp1_supp v_hit).mpr ⟨i_hit, by omega, by omega, hihit_eq⟩))
        · exact (SimpleGraph.Walk.mem_support_append_iff _ _).mpr (Or.inr ((SimpleGraph.Walk.mem_support_append_iff _ _).mpr
            (Or.inr ((hp2_supp v_hit).mpr ⟨i_hit, by omega, by omega, hihit_eq⟩))))
      have hA'_sub : ∀ w ∈ A'.support, w ∈ D.Q.support ∨ w ∈ P_cut.support := by
        intro w hw
        rcases (SimpleGraph.Walk.mem_support_append_iff _ _).mp hw with h1 | h2
        · rcases (hp1_supp w).mp h1 with ⟨k, _, _, rfl⟩; exact hA_sub _ (List.getElem_mem _)
        · rcases (SimpleGraph.Walk.mem_support_append_iff _ _).mp h2 with hγ | h2'
          · obtain ⟨k, _, _, _, rfl⟩ := hγ_Pcut w hγ; exact Or.inr (List.getElem_mem _)
          · rcases (hp2_supp w).mp h2' with ⟨k, _, _, rfl⟩; exact hA_sub _ (List.getElem_mem _)
      have hA'_rows : ∀ w ∈ A'.support, ∃ rx cx : Fin (2 * q), 1 ≤ rx.1 ∧ rx.1 + 1 < 2 * q ∧ w ∈ W.cell rx cx := by
        intro w hw
        rcases (SimpleGraph.Walk.mem_support_append_iff _ _).mp hw with h1 | h2
        · rcases (hp1_supp w).mp h1 with ⟨k, _, _, rfl⟩; exact hA_rows _ (List.getElem_mem _)
        · rcases (SimpleGraph.Walk.mem_support_append_iff _ _).mp h2 with hγ | h2'
          · obtain ⟨rx, _, hvr, hwc⟩ := hR_rows_of_ends γ hi1_Q hi2_Q ⟨m₁, m₂, by omega, hm2_le, hγ_Pcut, hγ_ends⟩ w hγ
            have hi := hvr_interior rx hvr; exact ⟨rx, c_cut, hi.1, hi.2, hwc⟩
          · rcases (hp2_supp w).mp h2' with ⟨k, _, _, rfl⟩; exact hA_rows _ (List.getElem_mem _)
      have hA'_2edge : ∀ w ∈ A'.support, w ∉ D.Q.support → ∀ e ∈ P_cut.edges, w ∈ e → e ∈ A'.edges :=
        chord_splice_preserves_2edge A D.Q P_cut hi12 hi2_L hA_path hi1_Q hi2_Q γ hγ_p hγ_2e hA_2edge p1 p2 rfl rfl
      have hA'_ord : ∀ (j₁ j₂ : ℕ) (hj1 : j₁ ≤ A'.length) (hj2 : j₂ ≤ A'.length), j₁ < j₂ →
          ∀ (q₁' q₂' : ℕ) (hq1' : q₁' ≤ D.Q.length) (hq2' : q₂' ≤ D.Q.length),
          A'.support[j₁]'(by rw [SimpleGraph.Walk.length_support]; omega) =
            D.Q.support[q₁']'(by rw [SimpleGraph.Walk.length_support]; omega) →
          A'.support[j₂]'(by rw [SimpleGraph.Walk.length_support]; omega) =
            D.Q.support[q₂']'(by rw [SimpleGraph.Walk.length_support]; omega) →
          q₁' < q₂' :=
        chord_splice_preserves_order A D.Q hi12 hi2_L γ hγ_p hγ_len
          (fun x hx hxQ => (inStrictInner_of_insideFlag_sub Γ hH D.hC hH_sub (hγ_intH x hx)).2.1
            ((D.hC_on x).mpr ((D.hL_verts x).mpr (Or.inl hxQ))))
          p1 p2 rfl rfl hA_ord
      exact ih _ hcard_lt A' L' H' rfl hA'_path hA'_disj rfl hL' hH' ⟨hH'_len, hH'_lab⟩ hH'_on
        (fun f hf => hH_sub f (hC₂_sub f ((hH'_iff_C₂ f).mp hf)))
        hA'_hit hA'_sub hA'_rows hA'_2edge hA'_ord

/-! ## Part 3: Flap Expansion `expand_plane_walk_to_G` -/

/-- Lift any walk `R` in `I.D.plane` staying inside `W.verts` to a walk `R_G` in `I.G.graph`
whose vertices all lie in `R.support` or in `I.D.interior F` for flaps `F ∈ I.D.flaps` having
two distinct ports in `R.support`, and whose vertices all avoid `I.A`. -/
public theorem expand_plane_walk_to_G (I : FlpszInstance) {q : ℕ}
    (W : Workspace I.D.plane (2 * q)) {u v : ℕ} (R : I.D.plane.adj.Walk u v)
    (hR_W : ∀ x ∈ R.support, x ∈ W.verts) :
    ∃ R_G : I.G.graph.adj.Walk u v,
      (∀ x ∈ R_G.support, x ∈ R.support ∨
        ∃ F ∈ I.D.flaps, x ∈ I.D.interior F ∧
          ∃ a b : ℕ, a ≠ b ∧ a ∈ R.support ∧ b ∈ R.support ∧ a ∈ I.D.ports F ∧ b ∈ I.D.ports F) ∧
      (∀ x ∈ R_G.support, x ∉ I.A) := by
  classical
  -- Step 1: lift a single `I.D.plane`-edge `(x, y)` with `x, y ∈ W.verts` to `I.G.graph`.
  have hedge_lift : ∀ {x y : ℕ}, x ∈ W.verts → y ∈ W.verts → I.D.plane.adj.Adj x y →
      ∃ m : I.G.graph.adj.Walk x y,
        (∀ z ∈ m.support, z = x ∨ z = y ∨
          ∃ F ∈ I.D.flaps, z ∈ I.D.interior F ∧ x ∈ I.D.ports F ∧ y ∈ I.D.ports F) ∧
        (∀ z ∈ m.support, z ∉ I.A) := by
    intro x y hxW hyW hxy
    have hxA : x ∉ I.A := (I.plane_verts_sub_G (W.verts_sub hxW)).2
    have hyA : y ∉ I.A := (I.plane_verts_sub_G (W.verts_sub hyW)).2
    by_cases hG0 : I.D.G0.adj.Adj x y
    · have hBstar : I.Bstar.adj.Adj x y := I.D.G0_sub.2 hG0
      have hB' : I.B'.adj.Adj x y := by
        by_contra hnot
        have honC := (I.extra_in_C x y hBstar hnot).1
        have hxA' : x ∈ I.A'.verts := (Finset.mem_inter.mp ((I.sep_eq_C x).mpr honC)).1
        exact I.not_mem_A'_of_mem_workspace W hxW hxA'
      have hGA : (I.G.graph.deleteVerts I.A).adj.Adj x y := (I.sep.2.2.2.1 x y).mpr (Or.inr hB')
      have hG : I.G.graph.adj.Adj x y := (FinSimpleGraph.deleteVerts_adj_iff.mp hGA).1
      refine ⟨.cons hG .nil, fun z hz => ?_, fun z hz => ?_⟩
      · simp only [SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil, List.mem_cons, List.not_mem_nil, or_false] at hz
        rcases hz with rfl | rfl; exact Or.inl rfl; exact Or.inr (Or.inl rfl)
      · simp only [SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil, List.mem_cons, List.not_mem_nil, or_false] at hz
        rcases hz with rfl | rfl <;> assumption
    · obtain ⟨F, hF, hxP, hyP⟩ := I.norm.2.2.2 x y hxy hG0
      have hne_xy : x ≠ y := hxy.ne
      have hI_eq : F.verts \ I.D.ports F = I.D.interior F := by
        ext z; simp only [CFlatDecomp.ports, CFlatDecomp.interior, Finset.mem_sdiff, Finset.mem_inter]; tauto
      have hI_ne : (F.verts \ I.D.ports F).Nonempty := hI_eq.symm ▸ I.norm.1 F hF
      have hcond6 : ∀ a ∈ F.verts \ I.D.ports F, ∀ s ∈ I.D.ports F,
          ∃ p : F.adj.Walk a s, ∀ b ∈ p.support.dropLast, b ∈ F.verts \ I.D.ports F := fun a ha s hs => by
        rw [hI_eq] at ha
        obtain ⟨p, hp⟩ := I.norm.2.2.1 F hF a ha s hs
        exact ⟨p, fun b hb => hI_eq.symm ▸ hp b hb⟩
      obtain ⟨mF, _, hmF_int, hmF_edges⟩ := walk_bridge_via_I hI_ne hcond6 hxP hyP hne_xy
      -- Every edge of `mF` touches `I.D.interior F`, so cannot have both endpoints on `outerCycle`, hence is in `I.G.graph`!
      have hF_to_G : ∀ {a b : ℕ} (p : F.adj.Walk a b),
          (∀ s t, s(s, t) ∈ p.edges → s ∈ I.D.interior F ∨ t ∈ I.D.interior F) →
          ∃ pG : I.G.graph.adj.Walk a b, pG.support = p.support := by
        intro a b p
        induction p with
        | nil => intro _; exact ⟨.nil, rfl⟩
        | @cons s t c hst rest ih =>
          intro hedges
          have htouch := hedges s t (by rw [SimpleGraph.Walk.edges_cons]; exact List.mem_cons_self)
          have hBstar : I.Bstar.adj.Adj s t := (I.D.flaps_sub F hF).2 hst
          have hB' : I.B'.adj.Adj s t := by
            by_contra hnot
            have honC := I.extra_in_C s t hBstar hnot
            rcases htouch with hsI | htI
            · rcases honC.1 with ⟨z, _, hlab⟩
              have hsG0 : s ∈ I.D.G0.verts :=
                I.D.G0_verts_eq.symm ▸ (PlaneGraph.mem_verts_iff I.D.plane s).mpr ⟨z, hlab⟩
              exact (Finset.mem_sdiff.mp hsI).2 hsG0
            · rcases honC.2 with ⟨z, _, hlab⟩
              have htG0 : t ∈ I.D.G0.verts :=
                I.D.G0_verts_eq.symm ▸ (PlaneGraph.mem_verts_iff I.D.plane t).mpr ⟨z, hlab⟩
              exact (Finset.mem_sdiff.mp htI).2 htG0
          have hG : I.G.graph.adj.Adj s t :=
            (FinSimpleGraph.deleteVerts_adj_iff.mp ((I.sep.2.2.2.1 s t).mpr (Or.inr hB'))).1
          obtain ⟨pG, hpG⟩ := ih (fun a' b' he => hedges a' b' (by rw [SimpleGraph.Walk.edges_cons]; exact List.mem_cons_of_mem _ he))
          exact ⟨.cons hG pG, by simp [hpG]⟩
      obtain ⟨mG, hmG⟩ := hF_to_G mF (fun s t he => by
        rcases hmF_edges s t he with h1 | h2
        · exact Or.inl (hI_eq ▸ h1)
        · exact Or.inr (hI_eq ▸ h2))
      refine ⟨mG, fun z hz => ?_, fun z hz => ?_⟩
      · rw [hmG] at hz
        by_cases hzx : z = x
        · exact Or.inl hzx
        · by_cases hzy : z = y
          · exact Or.inr (Or.inl hzy)
          · right; right
            have hz_int := hmF_int z (mem_intern_of_mem_support mF (by assumption) hz hzx hzy)
            exact ⟨F, hF, hI_eq ▸ hz_int, hxP, hyP⟩
      · rw [hmG] at hz
        have hzF : z ∈ F.verts := by
          cases mF with
          | nil => exact absurd rfl hne_xy
          | cons hab _ =>
            have hwalkF : ∀ {a b : ℕ} (p : F.adj.Walk a b), a ∈ F.verts → ∀ r ∈ p.support, r ∈ F.verts := by
              intro a b p ha; induction p with
              | nil => intro r hr; simp at hr; rwa [hr]
              | @cons x₁ x₂ _ h12 rest' ih' =>
                intro r hr; rw [SimpleGraph.Walk.support_cons, List.mem_cons] at hr
                rcases hr with rfl | hr; exact ha; exact ih' (F.adj_verts _ _ h12).2 r hr
            exact hwalkF (.cons hab _) (F.adj_verts _ _ hab).1 z hz
        exact (I.flap_verts_sub_G hF hzF).2
  -- Step 2: Induct along `R`!
  induction R with
  | nil =>
    refine ⟨.nil, fun x hx => Or.inl hx, fun x hx => ?_⟩
    simp only [SimpleGraph.Walk.support_nil, List.mem_singleton] at hx
    subst hx; exact (I.plane_verts_sub_G (W.verts_sub (hR_W _ (SimpleGraph.Walk.start_mem_support _)))).2
  | @cons a b c hab rest ih =>
    have haW : a ∈ W.verts := hR_W a (SimpleGraph.Walk.start_mem_support _)
    have hbW : b ∈ W.verts := hR_W b (List.mem_cons_of_mem a (SimpleGraph.Walk.start_mem_support _))
    obtain ⟨mG, hmG_v, hmG_A⟩ := hedge_lift haW hbW hab
    obtain ⟨rG, hrG_v, hrG_A⟩ := ih (fun x hx => hR_W x (List.mem_cons_of_mem a hx))
    refine ⟨mG.append rG, fun x hx => ?_, fun x hx => ?_⟩
    · rcases (SimpleGraph.Walk.mem_support_append_iff _ _).mp hx with h1 | h2
      · rcases hmG_v x h1 with rfl | rfl | ⟨F, hF, hxI, haP, hbP⟩
        · exact Or.inl (SimpleGraph.Walk.start_mem_support _)
        · exact Or.inl (List.mem_cons_of_mem a (SimpleGraph.Walk.start_mem_support _))
        · exact Or.inr ⟨F, hF, hxI, a, b, hab.ne, SimpleGraph.Walk.start_mem_support _,
            List.mem_cons_of_mem a (SimpleGraph.Walk.start_mem_support _), haP, hbP⟩
      · rcases hrG_v x h2 with hsup | ⟨F, hF, hxI, s, t, hst, hs, ht, hsP, htP⟩
        · exact Or.inl (List.mem_cons_of_mem a hsup)
        · exact Or.inr ⟨F, hF, hxI, s, t, hst, List.mem_cons_of_mem a hs, List.mem_cons_of_mem a ht, hsP, htP⟩
    · rcases (SimpleGraph.Walk.mem_support_append_iff _ _).mp hx with h1 | h2
      · exact hmG_A x h1
      · exact hrG_A x h2

end FlpszInstance

end MinorDecomp
