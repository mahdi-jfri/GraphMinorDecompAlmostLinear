module

public import MinorDecomp.Wall.CrosscapNonFlatDetours
public import MinorDecomp.Nest.CycleSplit
public import MinorDecomp.Nest.InnerCrop
import Mathlib.Data.List.GetD
import Mathlib.Data.List.Rotate
import Mathlib.Data.Finset.Max
import Mathlib.Tactic
import MinorDecomp.Wram.FastArithHook

/-!
# Case 2 of `[GSW, Lemma 7.1]` for crosscap transactions: rectangle boundary cycles in `M_rim`

This file builds the boundary cycle-augmented traced map `M_rim` (via `NodeMap.addRimCycle` on
`T.map`) and the two vertex-disjoint simple boundary cycles `Γ_RecX` and `Γ_RecY` enclosing the
X-side and Y-side strips between `colCutL = sk + 16`, `colCutR = sk + 20 + w' + 2`, the outer
boundary cycle `S.sites`, and the innermost cycle `C 0`.
-/

namespace MinorDecomp

namespace Wall

/-! ## 1. General map, cycle, path-tracing, and splitting helpers -/

section MapCycleHelpers

/-- In a closed map `M`, a flag list `C` of length `≥ 3` with pairwise distinct start vertices and
matching consecutive vertices is a simple cycle (`Map.IsCycle`). -/
public lemma cc_isCycle_of_distinct_verts {M : Map} (hM : M.IsClosed) {C : List (Fin M.F)}
    (h3 : 3 ≤ C.length)
    (hdist : ∀ i j : Fin C.length, i ≠ j → ¬ M.SameVertex C[i] C[j])
    (hnext : ∀ i : Fin C.length,
      M.SameVertex (M.t0 C[i]) (C[(i.1 + 1) % C.length]'(Nat.mod_lt _ (by omega)))) :
    M.IsCycle C := by
  refine ⟨by omega, hdist, fun i j hij hse => ?_, hnext⟩
  rcases (M.sameEdge_iff hM).mp hse with h | h | h | h
  · exact hdist i j hij (h ▸ M.sameVertex_refl _)
  · have hsv1 : M.SameVertex (M.t0 C[i]) C[j] := h ▸ M.sameVertex_refl _
    have hsv2 : M.SameVertex C[i] (M.t0 C[j]) := by
      have := congrArg M.t0 h; rw [hM.t0_t0] at this; exact this ▸ M.sameVertex_refl _
    have h1 : (i.1 + 1) % C.length = j.1 := by
      by_contra hne
      exact hdist ⟨(i.1 + 1) % C.length, Nat.mod_lt _ (by omega)⟩ j
        (fun e => hne (congrArg Fin.val e)) ((hnext i).symm.trans hsv1)
    have h2 : (j.1 + 1) % C.length = i.1 := by
      by_contra hne
      exact hdist ⟨(j.1 + 1) % C.length, Nat.mod_lt _ (by omega)⟩ i
        (fun e => hne (congrArg Fin.val e)) ((hnext j).symm.trans hsv2.symm)
    have hi := i.2; have hj := j.2
    by_cases hci : i.1 + 1 < C.length <;> by_cases hcj : j.1 + 1 < C.length
    · rw [Nat.mod_eq_of_lt hci] at h1; rw [Nat.mod_eq_of_lt hcj] at h2; omega
    · rw [Nat.mod_eq_of_lt hci] at h1
      have : j.1 + 1 = C.length := by omega
      rw [this, Nat.mod_self] at h2; omega
    · rw [Nat.mod_eq_of_lt hcj] at h2
      have : i.1 + 1 = C.length := by omega
      rw [this, Nat.mod_self] at h1; omega
    · exact hij (Fin.ext (by omega))
  · exact hdist i j hij (h ▸ M.sameVertex_t2 C[i])
  · have ht02 : M.t0 (M.t2 C[i]) = C[j] := h.symm
    rw [hM.t0_t2] at ht02
    have hsv1 : M.SameVertex (M.t0 C[i]) C[j] := ht02 ▸ M.sameVertex_t2 (M.t0 C[i])
    have hsv2 : M.SameVertex C[i] (M.t0 C[j]) := by
      have := congrArg M.t0 ht02; rw [← hM.t0_t2, hM.t0_t0] at this
      exact this ▸ M.sameVertex_t2 C[i]
    have h1 : (i.1 + 1) % C.length = j.1 := by
      by_contra hne
      exact hdist ⟨(i.1 + 1) % C.length, Nat.mod_lt _ (by omega)⟩ j
        (fun e => hne (congrArg Fin.val e)) ((hnext i).symm.trans hsv1)
    have h2 : (j.1 + 1) % C.length = i.1 := by
      by_contra hne
      exact hdist ⟨(j.1 + 1) % C.length, Nat.mod_lt _ (by omega)⟩ i
        (fun e => hne (congrArg Fin.val e)) ((hnext j).symm.trans hsv2.symm)
    have hi := i.2; have hj := j.2
    by_cases hci : i.1 + 1 < C.length <;> by_cases hcj : j.1 + 1 < C.length
    · rw [Nat.mod_eq_of_lt hci] at h1; rw [Nat.mod_eq_of_lt hcj] at h2; omega
    · rw [Nat.mod_eq_of_lt hci] at h1
      have : j.1 + 1 = C.length := by omega
      rw [this, Nat.mod_self] at h2; omega
    · rw [Nat.mod_eq_of_lt hcj] at h2
      have : i.1 + 1 = C.length := by omega
      rw [this, Nat.mod_self] at h1; omega
    · exact hij (Fin.ext (by omega))

/-- In a closed sphere map `M` with simple cycle `C`, if `r_prev` and `r_next` are consecutive
edges of `C` sharing a vertex (`M.t1 r_next = M.t0 r_prev`), then every flag `z` at that vertex
not on `C` lies on the `M.t2 r_next`-side of `C`. -/
public lemma cc_sameFaceSide_off_two_t1_adj_cycle_edges {M : Map} (hM : M.IsClosed)
    (hχ : M.eulerChar = 2) {C : List (Fin M.F)} (hC : M.IsCycle C)
    {r_prev r_next : Fin M.F} (hp : r_prev ∈ C) (hn : r_next ∈ C)
    (ht1 : M.t1 r_next = M.t0 r_prev)
    {z : Fin M.F} (hsv : M.SameVertex z r_next) (hnot : ¬ M.OnCycle C z) :
    M.SameFaceSide C z (M.t2 r_next) := by
  have hon_at_v : ∀ w : Fin M.F, M.SameVertex w r_next → M.OnCycle C w →
      w = r_next ∨ w = M.t2 r_next ∨ w = M.t1 r_next ∨ w = M.t2 (M.t1 r_next) := by
    intro w hvw ⟨c, hc, hse⟩
    obtain ⟨ic, hic, rfl⟩ := List.mem_iff_getElem.mp hc
    obtain ⟨inext, hinext, hrn_eq⟩ := List.mem_iff_getElem.mp hn
    obtain ⟨iprev, hiprev, hrp_eq⟩ := List.mem_iff_getElem.mp hp
    rcases (M.sameEdge_iff hM).mp hse with rfl | rfl | rfl | rfl
    · have heq : ic = inext := by
        by_contra hne
        exact hC.2.1 ⟨ic, hic⟩ ⟨inext, hinext⟩ (fun e => hne (congrArg Fin.val e)) (hrn_eq ▸ hvw)
      left; exact (by subst heq; exact hrn_eq)
    · have hsv_next : M.SameVertex (C[(ic + 1) % C.length]'(Nat.mod_lt _ hC.1)) (C[inext]'hinext) :=
        (hC.2.2.2 ⟨ic, hic⟩).symm.trans (hrn_eq ▸ hvw)
      have heq_mod : (ic + 1) % C.length = inext := by
        by_contra hne
        exact hC.2.1 ⟨(ic + 1) % C.length, Nat.mod_lt _ hC.1⟩ ⟨inext, hinext⟩
          (fun e => hne (congrArg Fin.val e)) hsv_next
      have heq_p : (iprev + 1) % C.length = inext := by
        by_contra hne
        have h1 : M.SameVertex (M.t0 r_prev) r_next := ht1 ▸ (M.sameVertex_t1 r_next).symm
        exact hC.2.1 ⟨(iprev + 1) % C.length, Nat.mod_lt _ hC.1⟩ ⟨inext, hinext⟩
          (fun e => hne (congrArg Fin.val e))
          ((hC.2.2.2 ⟨iprev, hiprev⟩).symm.trans (hrp_eq.symm ▸ hrn_eq ▸ h1))
      have heq_c : ic = iprev := by
        have := hC.1
        by_cases h1 : ic + 1 < C.length <;> by_cases h2 : iprev + 1 < C.length
        · rw [Nat.mod_eq_of_lt h1] at heq_mod; rw [Nat.mod_eq_of_lt h2] at heq_p; omega
        · rw [Nat.mod_eq_of_lt h1] at heq_mod
          have : iprev + 1 = C.length := by omega
          rw [this, Nat.mod_self] at heq_p; omega
        · rw [Nat.mod_eq_of_lt h2] at heq_p
          have : ic + 1 = C.length := by omega
          rw [this, Nat.mod_self] at heq_mod; omega
        · omega
      right; right; left; exact (by subst heq_c; rw [hrp_eq, ht1])
    · have heq : ic = inext := by
        by_contra hne
        exact hC.2.1 ⟨ic, hic⟩ ⟨inext, hinext⟩ (fun e => hne (congrArg Fin.val e))
          ((M.sameVertex_t2 _).trans (hrn_eq ▸ hvw))
      right; left; exact (by subst heq; rw [hrn_eq])
    · have hsv_next : M.SameVertex (C[(ic + 1) % C.length]'(Nat.mod_lt _ hC.1)) (C[inext]'hinext) := by
        have h1 : M.SameVertex (M.t0 (C[ic]'hic)) (M.t0 (M.t2 (C[ic]'hic))) := by
          rw [hM.t0_t2]; exact M.sameVertex_t2 _
        exact (hC.2.2.2 ⟨ic, hic⟩).symm.trans (h1.trans (hrn_eq ▸ hvw))
      have heq_mod : (ic + 1) % C.length = inext := by
        by_contra hne
        exact hC.2.1 ⟨(ic + 1) % C.length, Nat.mod_lt _ hC.1⟩ ⟨inext, hinext⟩
          (fun e => hne (congrArg Fin.val e)) hsv_next
      have heq_p : (iprev + 1) % C.length = inext := by
        by_contra hne
        have h1 : M.SameVertex (M.t0 r_prev) r_next := ht1 ▸ (M.sameVertex_t1 r_next).symm
        exact hC.2.1 ⟨(iprev + 1) % C.length, Nat.mod_lt _ hC.1⟩ ⟨inext, hinext⟩
          (fun e => hne (congrArg Fin.val e))
          ((hC.2.2.2 ⟨iprev, hiprev⟩).symm.trans (hrp_eq.symm ▸ hrn_eq ▸ h1))
      have heq_c : ic = iprev := by
        have := hC.1
        by_cases h1 : ic + 1 < C.length <;> by_cases h2 : iprev + 1 < C.length
        · rw [Nat.mod_eq_of_lt h1] at heq_mod; rw [Nat.mod_eq_of_lt h2] at heq_p; omega
        · rw [Nat.mod_eq_of_lt h1] at heq_mod
          have : iprev + 1 = C.length := by omega
          rw [this, Nat.mod_self] at heq_p; omega
        · rw [Nat.mod_eq_of_lt h2] at heq_p
          have : ic + 1 = C.length := by omega
          rw [this, Nat.mod_self] at heq_mod; omega
        · omega
      right; right; right; exact (by subst heq_c; rw [hrp_eq, hM.t0_t2, ht1])
  have ht2_t1_side : M.SameFaceSide C (M.t2 (M.t1 r_next)) (M.t2 r_next) := by
    have htwo := M.cycle_two_sides hM hχ hC
    have hsf_rn : M.SameFaceSide C (M.t1 r_next) r_next :=
      Relation.EqvGen.rel _ _ (Or.inl (Or.inr (hM.t1_t1 r_next).symm))
    have hnot_same : ¬ M.SameFaceSide C (M.t2 (M.t1 r_next)) r_next := by
      intro h
      have h1 : M.SameFaceSide C (M.t2 (M.t0 r_prev)) (M.t0 r_prev) := by
        rw [← ht1]; exact Relation.EqvGen.trans _ _ _ h (Relation.EqvGen.symm _ _ hsf_rn)
      have h2 : M.SameFaceSide C (M.t2 r_prev) r_prev := by
        have ht0_1 : M.SameFaceSide C (M.t2 r_prev) (M.t0 (M.t2 r_prev)) :=
          Relation.EqvGen.rel _ _ (Or.inl (Or.inl rfl))
        have ht0_2 : M.SameFaceSide C (M.t0 r_prev) r_prev :=
          Relation.EqvGen.rel _ _ (Or.inl (Or.inl (hM.t0_t0 r_prev).symm))
        rw [← hM.t0_t2] at h1
        exact Relation.EqvGen.trans _ _ _ ht0_1 (Relation.EqvGen.trans _ _ _ h1 ht0_2)
      exact htwo.2.1 r_prev hp (Relation.EqvGen.symm _ _ h2)
    rcases htwo.2.2 r_next hn (M.t2 (M.t1 r_next)) with h | h
    · exact (hnot_same h).elim
    · exact h
  have hstep_hit : ∀ a b : Fin M.F, M.vStep a b → M.SameVertex b r_next →
      ¬ M.OnCycle C a → M.OnCycle C b → M.SameFaceSide C a (M.t2 r_next) := by
    intro a b hab hbr hna hb
    rcases hab with rfl | rfl
    · rcases hon_at_v (M.t1 a) hbr hb with h | h | h | h
      · have : a = M.t1 r_next := by rw [← h, hM.t1_t1]
        exact (hna (this ▸ ⟨r_prev, hp, ht1 ▸ M.sameEdge_t0 r_prev⟩)).elim
      · have hsf : M.SameFaceSide C a (M.t1 a) := Relation.EqvGen.rel _ _ (Or.inl (Or.inr rfl))
        exact h ▸ hsf
      · have : a = r_next := by rw [← hM.t1_t1 a, h, hM.t1_t1]
        exact (hna (this ▸ ⟨r_next, hn, M.sameEdge_refl _⟩)).elim
      · have hsf : M.SameFaceSide C a (M.t1 a) := Relation.EqvGen.rel _ _ (Or.inl (Or.inr rfl))
        exact Relation.EqvGen.trans _ _ _ (h ▸ hsf) ht2_t1_side
    · exact (hna (by rwa [show M.OnCycle C a ↔ M.OnCycle C (M.t2 a) from
        ⟨fun ⟨c, hc, hse⟩ => ⟨c, hc, hse.trans (M.sameEdge_t2 a)⟩,
         fun ⟨c, hc, hse⟩ => ⟨c, hc, hse.trans (M.sameEdge_t2 a).symm⟩⟩])).elim
  have hsym : ∀ a b : Fin M.F, M.vStep a b → M.vStep b a := by
    intro a b h; rcases h with rfl | rfl
    · exact Or.inl (hM.t1_t1 _).symm
    · exact Or.inr (hM.t2_t2 _).symm
  have hrt_symm : ∀ a b : Fin M.F, Relation.ReflTransGen M.vStep a b → Relation.ReflTransGen M.vStep b a := by
    intro a b h
    induction h with
    | refl => exact Relation.ReflTransGen.refl
    | tail _ hxy ih => exact Relation.ReflTransGen.head (hsym _ _ hxy) ih
  have heqv_to_rt : ∀ a b : Fin M.F, Relation.EqvGen M.vStep a b → Relation.ReflTransGen M.vStep a b := by
    intro a b h
    induction h with
    | rel _ _ hxy => exact Relation.ReflTransGen.single hxy
    | refl _ => exact Relation.ReflTransGen.refl
    | symm _ _ _ ih => exact hrt_symm _ _ ih
    | trans _ _ _ _ _ ih1 ih2 => exact Relation.ReflTransGen.trans ih1 ih2
  have hrt_to_eqv : ∀ a b : Fin M.F, Relation.ReflTransGen M.vStep a b → Relation.EqvGen M.vStep a b := by
    intro a b h
    induction h with
    | refl => exact Relation.EqvGen.refl _
    | tail _ hxy ih => exact Relation.EqvGen.trans _ _ _ ih (Relation.EqvGen.rel _ _ hxy)
  have hrt : Relation.ReflTransGen M.vStep z r_next :=
    heqv_to_rt z r_next (Map.sameVertex_iff_eqvGen.mp hsv)
  have hgo : ∀ a, Relation.ReflTransGen M.vStep a r_next → ¬ M.OnCycle C a →
      M.SameFaceSide C a (M.t2 r_next) := by
    intro a h
    induction h using Relation.ReflTransGen.head_induction_on with
    | refl => intro hna; exact (hna ⟨r_next, hn, M.sameEdge_refl _⟩).elim
    | @head a b hab hbr ih =>
      intro hna
      have hbr_sv : M.SameVertex b r_next :=
        Map.sameVertex_iff_eqvGen.mpr (hrt_to_eqv b r_next hbr)
      by_cases hb : M.OnCycle C b
      · exact hstep_hit a b hab hbr_sv hna hb
      · have hab_side : M.SameFaceSide C a b := by
          rcases hab with rfl | rfl
          · exact Relation.EqvGen.rel _ _ (Or.inl (Or.inr rfl))
          · exact Relation.EqvGen.rel _ _ (Or.inr ⟨rfl, hna⟩)
        exact Relation.EqvGen.trans _ _ _ hab_side (ih hb)
  exact hgo z hrt hnot

/-- Any two flags at a node `u ∉ bdry` lie on the same `SameFaceSide` of `Γ`. -/
public lemma cc_node_sameSide_off_bdry {M : NodeMap} (hM : M.IsValid)
    {Γ : List (Fin M.F)} {bdry : List ℕ}
    (hΓ_labs : ∀ q : Fin Γ.length,
      (∃ h1 : q.1 < bdry.length, M.lab Γ[q] = some (bdry[q.1]'h1)) ∧
      (∃ h2 : (q.1 + 1) % Γ.length < bdry.length,
        M.lab (M.t0 Γ[q]) = some (bdry[(q.1 + 1) % Γ.length]'h2)))
    (u : ℕ) (z₁ z₂ : Fin M.F)
    (hl1 : M.lab z₁ = some u) (hl2 : M.lab z₂ = some u) (hnotb : u ∉ bdry) :
    M.SameFaceSide Γ z₁ z₂ := by
  have hsv : M.SameVertex z₁ z₂ := hM.2.2 z₁ z₂ u hl1 hl2
  have hnot_on : ∀ w : Fin M.F, M.SameVertex z₁ w → ¬ M.OnCycle Γ w := by
    intro w hvw ⟨c, hc, hse⟩
    have hlw : M.lab w = some u := (hM.lab_eq_of_sameVertex hvw).symm.trans hl1
    obtain ⟨q, hq, rfl⟩ := List.mem_iff_getElem.mp hc
    obtain ⟨⟨h1, hlab1⟩, ⟨h2, hlab2⟩⟩ := hΓ_labs ⟨q, hq⟩
    have hmem_b : u ∈ bdry := by
      rcases (M.toMap.sameEdge_iff hM.1).mp hse with h | h | h | h
      · have heq := hlab1.symm.trans (h ▸ hlw); rw [Option.some.injEq] at heq
        exact heq ▸ List.getElem_mem h1
      · have heq := hlab2.symm.trans (h ▸ hlw); rw [Option.some.injEq] at heq
        exact heq ▸ List.getElem_mem h2
      · have heq := hlab1.symm.trans ((hM.2.1 _).2.symm.trans (h ▸ hlw)); rw [Option.some.injEq] at heq
        exact heq ▸ List.getElem_mem h1
      · have h3 : M.lab (M.t0 (M.t2 (Γ[q]'hq))) = some u := h ▸ hlw
        rw [hM.1.t0_t2, (hM.2.1 _).2] at h3
        have heq := hlab2.symm.trans h3; rw [Option.some.injEq] at heq
        exact heq ▸ List.getElem_mem h2
    exact hnotb hmem_b
  have hgen : ∀ a b : Fin M.F, Relation.EqvGen M.vStep a b → M.SameVertex z₁ a →
      M.SameFaceSide Γ a b := by
    intro a b h
    induction h with
    | refl _ => intro _; exact Relation.EqvGen.refl _
    | symm _ _ h' ih => intro hzb; exact (ih (hzb.trans (Map.sameVertex_iff_eqvGen.mpr h').symm)).symm
    | trans _ _ _ h1 _ ih1 ih2 =>
      intro hza
      exact Relation.EqvGen.trans _ _ _ (ih1 hza) (ih2 (hza.trans (Map.sameVertex_iff_eqvGen.mpr h1)))
    | rel a b hab =>
      intro hza
      rcases hab with rfl | rfl
      · exact Relation.EqvGen.rel _ _ (Or.inl (Or.inr rfl))
      · exact Relation.EqvGen.rel _ _ (Or.inr ⟨rfl, hnot_on a hza⟩)
  exact hgen z₁ z₂ (Map.sameVertex_iff_eqvGen.mp hsv) (M.toMap.sameVertex_refl _)

/-- Opaque existential wrapper around `NodeMap.addRimCycle` applied to `T.map` around `T.outerFlag`. -/
public theorem cc_addRimCycle_exists {S : Society} {R : Rendition} (T : TracedMap S R)
    (hS : S.IsValid) (hΩ_len4 : 4 ≤ S.sites.length) :
    ∃ (M_rim : NodeMap) (embR : Fin T.map.F → Fin M_rim.F) (r_rim : Fin M_rim.F),
      M_rim.IsValid ∧ M_rim.eulerChar = 2 ∧
      (∀ u, M_rim.IsNode u ↔ T.map.IsNode u) ∧
      (∀ z, M_rim.lab (embR z) = T.map.lab z) ∧
      (∀ z, M_rim.t0 (embR z) = embR (T.map.t0 z)) ∧
      (∀ z, M_rim.t2 (embR z) = embR (T.map.t2 z)) ∧
      (∀ z₁ z₂, M_rim.SameVertex (embR z₁) (embR z₂) ↔ T.map.SameVertex z₁ z₂) ∧
      (∀ z₁ z₂, M_rim.SameEdge (embR z₁) (embR z₂) ↔ T.map.SameEdge z₁ z₂) ∧
      (∀ z, ¬ T.map.SameFace T.outerFlag z →
        M_rim.faceStep (embR z) = embR (T.map.faceStep z) ∧
        M_rim.faceLength (embR z) = T.map.faceLength z ∧
        (∀ w, M_rim.SameFace (embR z) (embR w) ↔ T.map.SameFace z w) ∧
        (∀ ps, T.map.AppearsAround z ps → M_rim.AppearsAround (embR z) ps)) ∧
      M_rim.faceLength r_rim = S.sites.length ∧
      (∀ k (hk : k < S.sites.length), M_rim.lab (M_rim.faceStep^[k] r_rim) = some (S.sites[k]'hk)) ∧
      (∀ k, k < S.sites.length → ∀ z : Fin T.map.F,
        ¬ M_rim.SameEdge (M_rim.faceStep^[k] r_rim) (embR z)) := by
  classical
  obtain ⟨M_rim, embR, f_rim, hMr_val, hMr_chi, hMr_node, hMr_lab, hMr_t0, hMr_t2, hMr_sv, hMr_se,
    hMr_unt, hMr_fl, hMr_app, _, hMr_new, _⟩ :=
    NodeMap.addRimCycle T.valid hΩ_len4 hS.2.1 T.outer_appears
  obtain ⟨r_rim, hr_sf, pos_r, hpos_sm, hpos_lt, hpos_lab⟩ := hMr_app
  have hfl_r : M_rim.faceLength r_rim = S.sites.length :=
    (hMr_val.1.faceLength_eq_of_sameFace hr_sf).trans hMr_fl
  have hpos_eq : ∀ i : Fin S.sites.length, pos_r i = i.1 := by
    have hge : ∀ k (hk : k < S.sites.length), k ≤ pos_r ⟨k, hk⟩ := fun k => by
      induction k with
      | zero => intros; omega
      | succ k ih =>
        intro hk
        have := hpos_sm (show (⟨k, by omega⟩ : Fin S.sites.length) < ⟨k + 1, hk⟩ from Fin.mk_lt_mk.mpr (Nat.lt_succ_self _))
        have := ih (by omega); omega
    have hle : ∀ k (hk : k < S.sites.length),
        pos_r ⟨S.sites.length - 1 - k, by omega⟩ ≤ S.sites.length - 1 - k := fun k => by
      induction k with
      | zero =>
        intro _
        have h0 := hpos_lt ⟨S.sites.length - 1, by omega⟩
        rw [hfl_r] at h0; simp only [Nat.sub_zero]; omega
      | succ k ih =>
        intro hk
        have h1 := hpos_sm (show (⟨S.sites.length - 1 - (k + 1), by omega⟩ : Fin S.sites.length) <
          ⟨S.sites.length - 1 - k, by omega⟩ from Fin.mk_lt_mk.mpr (by omega))
        have h2 := ih (by omega); omega
    intro i
    have hi_lt := i.2
    have h1 := hge i.1 hi_lt
    have hEq1 : (⟨i.1, hi_lt⟩ : Fin S.sites.length) = i := Fin.ext rfl
    rw [hEq1] at h1
    have h2 := hle (S.sites.length - 1 - i.1) (by omega)
    have hEq2 : (⟨S.sites.length - 1 - (S.sites.length - 1 - i.1), by omega⟩ : Fin S.sites.length) = i :=
      Fin.ext (by dsimp only; omega)
    rw [hEq2] at h2
    omega
  have hr_lab : ∀ k (hk : k < S.sites.length),
      M_rim.lab (M_rim.faceStep^[k] r_rim) = some (S.sites[k]'hk) := fun k hk => by
    have := hpos_lab ⟨k, hk⟩; rwa [hpos_eq ⟨k, hk⟩] at this
  have hr_new : ∀ k, k < S.sites.length → ∀ z : Fin T.map.F,
      ¬ M_rim.SameEdge (M_rim.faceStep^[k] r_rim) (embR z) := by
    intro k hk z
    have hsf_k : M_rim.SameFace f_rim (M_rim.faceStep^[k] r_rim) :=
      hr_sf.trans (M_rim.toMap.sameFace_faceStep_iterate r_rim k)
    rcases hMr_val.1.corner_orbit_split hsf_k with ⟨ho1, _⟩ | ⟨_, ho2⟩
    · obtain ⟨j, hj, hjeq⟩ := hMr_val.1.exists_lt_faceLength_of_sameFaceOrbit ho1
      rw [← hjeq]; exact hMr_new ⟨j, hMr_fl ▸ hj⟩ z
    · obtain ⟨j, hj, hjeq⟩ := hMr_val.1.exists_lt_faceLength_of_sameFaceOrbit ho2
      let L := M_rim.faceLength f_rim
      have hLpos : 0 < L := hMr_val.1.faceLength_pos f_rim
      let jp := (j + L - 1) % L
      have hjp : jp < L := Nat.mod_lt _ hLpos
      have hstep : M_rim.faceStep (M_rim.faceStep^[jp] f_rim) = M_rim.faceStep^[j] f_rim := by
        rw [← Function.iterate_succ_apply' M_rim.faceStep, ← M_rim.toMap.faceStep_iterate_mod_faceLength f_rim]
        have hmod : (jp + 1) % L = j := by
          dsimp only [jp]; rw [Nat.mod_add_mod, show j + L - 1 + 1 = j + L by omega,
            Nat.add_mod_right, Nat.mod_eq_of_lt hj]
        simpa [Nat.succ_eq_add_one, L] using congrArg (fun n => M_rim.faceStep^[n] f_rim) hmod
      have ht0_eq : M_rim.t0 (M_rim.faceStep^[jp] f_rim) = M_rim.faceStep^[k] r_rim :=
        hMr_val.1.t1_injective (hstep.trans hjeq)
      rw [← ht0_eq]
      exact fun hse => hMr_new ⟨jp, hMr_fl ▸ hjp⟩ z ((M_rim.toMap.sameEdge_t0 _).trans hse)
  exact ⟨M_rim, embR, r_rim, hMr_val, hMr_chi.trans T.sphere, hMr_node, hMr_lab, hMr_t0, hMr_t2,
    hMr_sv, hMr_se, hMr_unt, hfl_r, hr_lab, hr_new⟩

private lemma tracePath_seg_cell {S : Society} {R : Rendition}
    (hR : R.IsRendition S) (hCyl : R.IsCylindrical)
    {P : Path} (hP : P.IsPathIn S.graph {v | v < S.graph.n} {e | e < S.graph.m})
    (hno_center : ∀ e ∈ P.edges, e ∉ (R.cells[R.center]'hCyl.1).edges)
    {a b : Fin P.verts.length} (hab : a < b)
    (hva_node : R.map.IsNode P.verts[a]) (hvb_node : R.map.IsNode P.verts[b])
    (hno_mid : ∀ t (ht : t < P.verts.length), a.1 < t → t < b.1 → ¬ R.map.IsNode (P.verts[t]'ht)) :
    ∃ (i : Fin R.cells.length) (hi : i.1 ≠ R.center),
      (∃ hka : a.1 < P.edges.length, P.edges[a.1]'hka ∈ R.cells[i].edges) ∧
      (∃ e ∈ P.edges, e ∈ R.cells[i].edges) ∧
      P.verts[a] ∈ R.cells[i].ports ∧ P.verts[b] ∈ R.cells[i].ports := by
  have hEL := hP.2.2.1
  have hea_lt : a.1 < P.edges.length := by have := b.2; have : a.1 < b.1 := hab; omega
  obtain ⟨helt_a, _, hJa⟩ := hP.2.2.2.2 ⟨a.1, hea_lt⟩
  let i := Rendition.cellOfEdge hR helt_a
  have hi_mem : P.edges[a.1]'hea_lt ∈ R.cells[i].edges := Rendition.cellOfEdge_mem hR helt_a
  have hi_ne : i.1 ≠ R.center := fun hctr => by
    have hcell_eq : R.cells[i] = R.cells[R.center]'hCyl.1 := by simp only [Fin.getElem_fin]; congr 1
    exact hno_center _ (List.getElem_mem hea_lt) (hcell_eq ▸ hi_mem)
  have hall_i : ∀ t (ht : t < P.edges.length), a.1 ≤ t → t < b.1 → P.edges[t]'ht ∈ R.cells[i].edges := by
    intro t
    induction t with
    | zero =>
      intro ht h1 _
      have ha0 : a.1 = 0 := by omega
      have heq : P.edges[0]'ht = P.edges[a.1]'hea_lt := by congr 1; exact ha0.symm
      rw [heq]; exact hi_mem
    | succ t ih =>
      intro ht h1 h2
      by_cases hbase : t + 1 = a.1
      · have heq : P.edges[t + 1]'ht = P.edges[a.1]'hea_lt := by congr 1
        rw [heq]; exact hi_mem
      · have hprev := ih (by omega) (by omega) (by omega)
        have ht1_lt : t + 1 < P.verts.length := by omega
        have hnot_node : ¬ R.map.IsNode (P.verts[t + 1]'ht1_lt) := hno_mid (t + 1) ht1_lt (by omega) h2
        obtain ⟨hlt_t1, _, hJ_t1⟩ := hP.2.2.2.2 ⟨t + 1, ht⟩
        obtain ⟨hlt_t, _, hJ_t⟩ := hP.2.2.2.2 ⟨t, by omega⟩
        rw [List.getD_eq_getElem _ _ (by omega : t < P.verts.length),
            List.getD_eq_getElem _ _ ht1_lt] at hJ_t
        rw [List.getD_eq_getElem _ _ ht1_lt,
            List.getD_eq_getElem _ _ (by omega : t + 1 + 1 < P.verts.length)] at hJ_t1
        have hv_in_i : P.verts[t + 1]'ht1_lt ∈ R.cells[i].verts := by
          obtain ⟨_, hv1, hv2⟩ := hR.edge_ends_in_cell (List.getElem_mem i.2) hprev
          rcases hJ_t with ⟨_, h2⟩ | ⟨h1, _⟩
          · exact h2.symm ▸ hv2
          · exact h1.symm ▸ hv1
        let j := Rendition.cellOfEdge hR hlt_t1
        have hj_mem : P.edges[t + 1]'ht ∈ R.cells[j].edges := Rendition.cellOfEdge_mem hR hlt_t1
        have hv_in_j : P.verts[t + 1]'ht1_lt ∈ R.cells[j].verts := by
          obtain ⟨_, hv1, hv2⟩ := hR.edge_ends_in_cell (List.getElem_mem j.2) hj_mem
          rcases hJ_t1 with ⟨h1, _⟩ | ⟨_, h2⟩
          · exact h1.symm ▸ hv1
          · exact h2.symm ▸ hv2
        have hij : i = j := by
          by_contra hne; exact hnot_node (hR.shared_vert_is_node hne hv_in_i hv_in_j)
        have hce : R.cells[i].edges = R.cells[j].edges := congrArg (fun x => R.cells[x].edges) hij
        rw [hce]; exact hj_mem
  have hva_in : P.verts[a] ∈ R.cells[i].verts := by
    obtain ⟨_, hv1, hv2⟩ := hR.edge_ends_in_cell (List.getElem_mem i.2) hi_mem
    rw [List.getD_eq_getElem _ _ a.2, List.getD_eq_getElem _ _ (by omega : a.1 + 1 < P.verts.length)] at hJa
    rcases hJa with ⟨h1, _⟩ | ⟨_, h2⟩
    · exact h1.symm ▸ hv1
    · exact h2.symm ▸ hv2
  have hvb_in : P.verts[b] ∈ R.cells[i].verts := by
    have heb_lt : b.1 - 1 < P.edges.length := by have := b.2; have : a.1 < b.1 := hab; omega
    have hbm : P.edges[b.1 - 1]'heb_lt ∈ R.cells[i].edges := hall_i (b.1 - 1) heb_lt (by have : a.1 < b.1 := hab; omega) (by have : a.1 < b.1 := hab; omega)
    obtain ⟨_, hv1, hv2⟩ := hR.edge_ends_in_cell (List.getElem_mem i.2) hbm
    obtain ⟨_, _, hJb⟩ := hP.2.2.2.2 ⟨b.1 - 1, heb_lt⟩
    rw [List.getD_eq_getElem _ _ (by omega : b.1 - 1 < P.verts.length),
        List.getD_eq_getElem _ _ (by omega : b.1 - 1 + 1 < P.verts.length)] at hJb
    have hidx : P.verts[b.1 - 1 + 1]'(by omega) = P.verts[b] := by congr 1; have : a.1 < b.1 := hab; omega
    rw [hidx] at hJb
    rcases hJb with ⟨_, h2⟩ | ⟨h1, _⟩
    · exact h2.symm ▸ hv2
    · exact h1.symm ▸ hv1
  exact ⟨i, hi_ne, ⟨hea_lt, hi_mem⟩, ⟨_, List.getElem_mem hea_lt, hi_mem⟩,
    hR.node_in_cell_is_port (List.getElem_mem i.2) hva_in hva_node,
    hR.node_in_cell_is_port (List.getElem_mem i.2) hvb_in hvb_node⟩

/-- Trace a simple path `P` avoiding `R.center` through its nodes in `T.map`, also proving
`nds.Sublist P.verts` so node order matches path order. -/
public theorem cc_tracePathInTracedMap {S : Society} {R : Rendition} (T : TracedMap S R)
    (hR : R.IsRendition S) (hCyl : R.IsCylindrical)
    {P : Path} (hP : P.IsPathIn S.graph {v | v < S.graph.n} {e | e < S.graph.m})
    (hP_len : 2 ≤ P.verts.length)
    (hfirst_node : R.map.IsNode P.first) (hlast_node : R.map.IsNode P.last)
    (hno_center : ∀ e ∈ P.edges, e ∉ (R.cells[R.center]'hCyl.1).edges) :
    ∃ (Φ : List (Fin T.map.F)) (nds : List ℕ) (_hΦ_pos : 0 < Φ.length)
      (hnds_len : nds.length = Φ.length + 1),
      nds.Nodup ∧
      nds.Sublist P.verts ∧
      nds.head? = some P.first ∧
      nds.getLast? = some P.last ∧
      (∀ v, v ∈ nds ↔ v ∈ P.verts ∧ R.map.IsNode v) ∧
      (∀ k : Fin Φ.length,
        T.map.lab Φ[k] = some (nds[k.1]'(by omega)) ∧
        T.map.lab (T.map.t0 Φ[k]) = some (nds[k.1 + 1]'(by omega)) ∧
        ∃ (i : Fin R.cells.length) (hi : i.1 ≠ R.center),
          (∃ (ka : ℕ) (hka_e : ka < P.edges.length) (hka_v : ka < P.verts.length),
            P.verts[ka]'hka_v = nds[k.1]'(by omega) ∧ P.edges[ka]'hka_e ∈ R.cells[i].edges) ∧
          (∃ e ∈ P.edges, e ∈ R.cells[i].edges) ∧
          nds[k.1]'(by omega) ∈ R.cells[i].ports ∧
          nds[k.1 + 1]'(by omega) ∈ R.cells[i].ports ∧
          Φ[k] = (T.cellData i hi).chord (nds[k.1]'(by omega)) (nds[k.1 + 1]'(by omega))) := by
  classical
  let nodeIdxs : List (Fin P.verts.length) :=
    (List.finRange P.verts.length).filter fun idx => decide (R.map.IsNode P.verts[idx])
  have hmem_idx : ∀ idx : Fin P.verts.length, idx ∈ nodeIdxs ↔ R.map.IsNode P.verts[idx] := fun idx => by
    simp [nodeIdxs]
  have h0_mem : (⟨0, by omega⟩ : Fin P.verts.length) ∈ nodeIdxs := by
    rw [hmem_idx]; simp only [Fin.getElem_fin]; rw [path_verts_zero_nf hP.1]; exact hfirst_node
  have hlast_mem : (⟨P.verts.length - 1, by omega⟩ : Fin P.verts.length) ∈ nodeIdxs := by
    rw [hmem_idx]; simp only [Fin.getElem_fin]; rw [path_verts_last_nf hP.1]; exact hlast_node
  have hsorted : ∀ a b : Fin nodeIdxs.length, a < b → nodeIdxs[a] < nodeIdxs[b] := by
    have hsub : nodeIdxs.Sublist (List.finRange P.verts.length) := List.filter_sublist
    have hpw : (List.finRange P.verts.length).Pairwise (· < ·) := by
      rw [List.pairwise_iff_getElem]; intro i j hi hj hij; simp [hij]
    have hpw_n := hpw.sublist hsub
    rw [List.pairwise_iff_getElem] at hpw_n
    intro a b hab; exact hpw_n a.1 b.1 a.2 b.2 hab
  have hlen2 : 2 ≤ nodeIdxs.length := by
    have hne : (⟨0, by omega⟩ : Fin P.verts.length) ≠ ⟨P.verts.length - 1, by omega⟩ := fun h => by
      have := congrArg Fin.val h; dsimp only at this; omega
    obtain ⟨a, ha, hga⟩ := List.mem_iff_getElem.mp h0_mem
    obtain ⟨b, hb, hgb⟩ := List.mem_iff_getElem.mp hlast_mem
    have hab : a ≠ b := fun h =>
      hne (hga.symm.trans ((by subst h; rfl : nodeIdxs[a]'ha = nodeIdxs[b]'hb).trans hgb))
    omega
  have hhead_idx : nodeIdxs[0]'(by omega) = ⟨0, by omega⟩ := by
    obtain ⟨a, ha, hga⟩ := List.mem_iff_getElem.mp h0_mem
    by_cases ha0 : a = 0
    · subst ha0; exact hga
    · have hlt := hsorted ⟨0, by omega⟩ ⟨a, ha⟩ (Fin.mk_lt_mk.mpr (by omega))
      simp only [Fin.getElem_fin, hga] at hlt
      exact absurd hlt (Nat.not_lt_zero _)
  have hlast_idx : nodeIdxs[nodeIdxs.length - 1]'(by omega) = ⟨P.verts.length - 1, by omega⟩ := by
    obtain ⟨b, hb, hgb⟩ := List.mem_iff_getElem.mp hlast_mem
    by_cases hbl : b = nodeIdxs.length - 1
    · subst hbl; exact hgb
    · have hlt := hsorted ⟨b, hb⟩ ⟨nodeIdxs.length - 1, by omega⟩ (Fin.mk_lt_mk.mpr (by omega))
      simp only [Fin.getElem_fin, hgb] at hlt
      have hlt2 := (nodeIdxs[nodeIdxs.length - 1]'(by omega)).2
      exact absurd hlt (by intro h; change P.verts.length - 1 < _ at h; omega)
  have hseg_cell : ∀ k : Fin (nodeIdxs.length - 1),
      let a := nodeIdxs[k.1]'(by omega)
      let b := nodeIdxs[k.1 + 1]'(by omega)
      ∃ (i : Fin R.cells.length) (hi : i.1 ≠ R.center),
        (∃ hka : a.1 < P.edges.length, P.edges[a.1]'hka ∈ R.cells[i].edges) ∧
        (∃ e ∈ P.edges, e ∈ R.cells[i].edges) ∧
        P.verts[a] ∈ R.cells[i].ports ∧ P.verts[b] ∈ R.cells[i].ports := by
    intro k
    let a := nodeIdxs[k.1]'(by omega)
    let b := nodeIdxs[k.1 + 1]'(by omega)
    refine tracePath_seg_cell hR hCyl hP hno_center
      (hsorted ⟨k.1, by omega⟩ ⟨k.1 + 1, by omega⟩ (Fin.mk_lt_mk.mpr (Nat.lt_succ_self _)))
      ((hmem_idx a).mp (List.getElem_mem _)) ((hmem_idx b).mp (List.getElem_mem _)) ?_
    intro t ht hta htb hnd_v
    obtain ⟨c, hc, hgc⟩ := List.mem_iff_getElem.mp ((hmem_idx ⟨t, ht⟩).mpr hnd_v)
    by_cases hck : c ≤ k.1
    · rcases lt_or_eq_of_le hck with hlt | rfl
      · have := hsorted ⟨c, hc⟩ ⟨k.1, by omega⟩ hlt
        simp only [Fin.getElem_fin, hgc] at this; change t < a.1 at this; omega
      · have := congrArg Fin.val hgc; change a.1 = t at this; omega
    · have hk1c : k.1 + 1 ≤ c := by omega
      rcases lt_or_eq_of_le hk1c with hlt | rfl
      · have := hsorted ⟨k.1 + 1, by omega⟩ ⟨c, hc⟩ hlt
        simp only [Fin.getElem_fin, hgc] at this; change b.1 < t at this; omega
      · have := congrArg Fin.val hgc; change b.1 = t at this; omega
  let getV : Fin P.verts.length → ℕ := fun idx => P.verts[idx]
  let nds : List ℕ := nodeIdxs.map getV
  let mkChord : Fin (nodeIdxs.length - 1) → Fin T.map.F := fun k =>
    let a := nodeIdxs[k.1]'(by omega)
    let b := nodeIdxs[k.1 + 1]'(by omega)
    (T.cellData (hseg_cell k).choose (hseg_cell k).choose_spec.choose).chord P.verts[a] P.verts[b]
  let Φ : List (Fin T.map.F) := List.ofFn mkChord
  have hΦ_len : Φ.length = nodeIdxs.length - 1 := List.length_ofFn
  have hnds_sub : nds.Sublist P.verts := by
    have h1 : nds.Sublist ((List.finRange P.verts.length).map getV) :=
      List.filter_sublist.map _
    have h2 : ((List.finRange P.verts.length).map getV) = P.verts :=
      List.ext_getElem (by simp) fun i hi1 _ => by simp [getV]
    rwa [h2] at h1
  refine ⟨Φ, nds, by omega, by rw [hΦ_len, List.length_map]; omega,
    hP.2.1.sublist hnds_sub, hnds_sub, ?_, ?_, ?_, ?_⟩
  · rw [List.head?_eq_getElem?, List.getElem?_eq_getElem (by simp [nds]; omega)]
    simp only [nds, getV, List.getElem_map, hhead_idx, Fin.getElem_fin, path_verts_zero_nf hP.1]
  · rw [List.getLast?_eq_getElem?, List.getElem?_eq_getElem (by simp [nds]; omega)]
    simp only [nds, getV, List.length_map, List.getElem_map, hlast_idx, Fin.getElem_fin, path_verts_last_nf hP.1]
  · intro v; simp only [nds, getV, List.mem_map, hmem_idx]
    constructor
    · rintro ⟨idx, hnd, rfl⟩; exact ⟨List.getElem_mem idx.2, hnd⟩
    · rintro ⟨hv, hnd⟩
      obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hv
      exact ⟨⟨j, hj⟩, hnd, rfl⟩
  · intro k
    have hk : k.1 < nodeIdxs.length - 1 := hΦ_len ▸ k.2
    let k' : Fin (nodeIdxs.length - 1) := ⟨k.1, hk⟩
    let a := nodeIdxs[k'.1]'(by omega)
    let b := nodeIdxs[k'.1 + 1]'(by omega)
    have hne : P.verts[a] ≠ P.verts[b] := fun h => by
      have hab := hsorted ⟨k'.1, by omega⟩ ⟨k'.1 + 1, by omega⟩ (Fin.mk_lt_mk.mpr (Nat.lt_succ_self _))
      exact absurd ((hP.2.1.getElem_inj_iff).mp h) (ne_of_lt hab)
    have hgeΦ : Φ[k] = mkChord k' := by
      show (List.ofFn mkChord)[k.1]'k.2 = mkChord k'
      exact List.getElem_ofFn (f := mkChord) k.2
    have hnds_len' : nds.length = nodeIdxs.length := List.length_map _
    have hk1 : k.1 < nds.length := hnds_len'.symm ▸ Nat.lt_of_lt_of_le hk (Nat.sub_le _ _)
    have hk2 : k.1 + 1 < nds.length := hnds_len'.symm ▸ Nat.add_lt_of_lt_sub hk
    have hge1 : nds[k.1]'hk1 = getV a := List.getElem_map (f := getV)
    have hge2 : nds[k.1 + 1]'hk2 = getV b := List.getElem_map (f := getV)
    have hsp := (hseg_cell k').choose_spec.choose_spec
    have hi := (hseg_cell k').choose_spec.choose
    have hlab := (T.cellData (hseg_cell k').choose hi).chord_lab _ hsp.2.2.1 _ hsp.2.2.2 hne
    rw [hgeΦ, hge1, hge2]
    exact ⟨hlab.1, hlab.2, (hseg_cell k').choose, hi, ⟨a.1, hsp.1.choose, a.2, hge1.symm, hsp.1.choose_spec⟩, hsp.2.1, hsp.2.2.1, hsp.2.2.2, rfl⟩

/-- If a path `P` in `S` has all interior vertices off `bdry` and its first edge's cell lies on
`targetSide` of `Γ`, then every cell owning an edge of `P` lies on `targetSide` of `Γ`. -/
public lemma cc_rail_cells_uniform_side
    {S : Society} {R : Rendition} (hR : R.IsRendition S)
    {M : NodeMap} {Γ : List (Fin M.F)} {bdry : List ℕ}
    (cellFace : Fin R.cells.length → Fin M.F)
    (hcell_app : ∀ i : Fin R.cells.length, M.AppearsAround (cellFace i) R.cells[i].ports)
    (hnode_sameSide_off_bdry : ∀ u z₁ z₂, M.lab z₁ = some u → M.lab z₂ = some u → u ∉ bdry →
      M.SameFaceSide Γ z₁ z₂)
    {P : Path} (hP : P.IsPathIn S.graph {v | v < S.graph.n} {e | e < S.graph.m})
    (hP_len2 : 2 ≤ P.verts.length)
    (hinner_not_b : ∀ u ∈ P.inner, u ∉ bdry)
    (targetSide : Fin M.F)
    (hstart : ∃ (i0 : Fin R.cells.length),
      P.edges[0]'(by have := hP.2.2.1; omega) ∈ R.cells[i0].edges ∧
      M.SameFaceSide Γ (cellFace i0) targetSide) :
    ∀ i : Fin R.cells.length, (∃ e ∈ P.edges, e ∈ R.cells[i].edges) →
      M.SameFaceSide Γ (cellFace i) targetSide := by
  obtain ⟨i0, hi0_e0, hi0_side⟩ := hstart
  have hall_t : ∀ t (ht : t < P.edges.length) (i : Fin R.cells.length),
      P.edges[t]'ht ∈ R.cells[i].edges → M.SameFaceSide Γ (cellFace i) targetSide := by
    intro t
    induction t with
    | zero =>
      intro ht i hi_mem
      have hi_eq : i = i0 := by
        obtain ⟨_, _, huniq⟩ := hR.2.2.2.2.2.2.2.2.1 _ (hP.2.2.2.2 ⟨0, ht⟩).1
        exact (huniq i hi_mem).trans (huniq i0 hi0_e0).symm
      exact hi_eq ▸ hi0_side
    | succ t ih =>
      intro ht i hi_mem
      have hprev_lt : t < P.edges.length := by omega
      obtain ⟨hlt_p, _, hJp⟩ := hP.2.2.2.2 ⟨t, hprev_lt⟩
      obtain ⟨hlt_c, _, hJc⟩ := hP.2.2.2.2 ⟨t + 1, ht⟩
      obtain ⟨ip, hip_mem, _⟩ := hR.2.2.2.2.2.2.2.2.1 _ hlt_p
      have hip_side : M.SameFaceSide Γ (cellFace ip) targetSide := ih hprev_lt ip hip_mem
      by_cases hsame : i = ip
      · exact hsame ▸ hip_side
      · have hEL := hP.2.2.1
        rw [List.getD_eq_getElem _ _ (by omega : t < P.verts.length),
            List.getD_eq_getElem _ _ (by omega : t + 1 < P.verts.length)] at hJp
        rw [List.getD_eq_getElem _ _ (by omega : t + 1 < P.verts.length),
            List.getD_eq_getElem _ _ (by omega : t + 1 + 1 < P.verts.length)] at hJc
        simp only [Fin.getElem_fin] at hJp hJc
        let w := P.verts[t + 1]'(by omega)
        have hw_ip : w ∈ R.cells[ip].verts := by
          obtain ⟨_, hv1, hv2⟩ := hR.edge_ends_in_cell (List.getElem_mem ip.2) hip_mem
          dsimp only [w]; rcases hJp with ⟨_, h2⟩ | ⟨h1, _⟩
          · exact h2 ▸ hv2
          · exact h1 ▸ hv1
        have hw_i : w ∈ R.cells[i].verts := by
          obtain ⟨_, hv1, hv2⟩ := hR.edge_ends_in_cell (List.getElem_mem i.2) hi_mem
          dsimp only [w]; rcases hJc with ⟨h1, _⟩ | ⟨_, h2⟩
          · exact h1 ▸ hv1
          · exact h2 ▸ hv2
        have hw_node : R.map.IsNode w := hR.shared_vert_is_node hsame hw_i hw_ip
        have hw_port_i : w ∈ R.cells[i].ports := hR.node_in_cell_is_port (List.getElem_mem i.2) hw_i hw_node
        have hw_port_ip : w ∈ R.cells[ip].ports := hR.node_in_cell_is_port (List.getElem_mem ip.2) hw_ip hw_node
        have hw_in : w ∈ P.inner := by
          refine (Path.mem_inner_iff hP.2.1 hP.1 w).mpr ⟨List.getElem_mem _, ?_, ?_⟩
          · intro hf; rw [← path_verts_zero_nf hP.1] at hf
            have := (List.Nodup.getElem_inj_iff hP.2.1).mp hf; omega
          · intro hl; rw [← path_verts_last_nf hP.1] at hl
            have := (List.Nodup.getElem_inj_iff hP.2.1).mp hl; omega
        obtain ⟨ri, hri_sf, posi, _, _, hlabi⟩ := hcell_app i
        obtain ⟨rip, hrip_sf, posip, _, _, hlabip⟩ := hcell_app ip
        obtain ⟨qi, hqi, hqi_eq⟩ := List.mem_iff_getElem.mp hw_port_i
        obtain ⟨qip, hqip, hqip_eq⟩ := List.mem_iff_getElem.mp hw_port_ip
        let zi := M.faceStep^[posi ⟨qi, hqi⟩] ri
        let zip := M.faceStep^[posip ⟨qip, hqip⟩] rip
        have hzi_sf : M.SameFaceSide Γ (cellFace i) zi :=
          (Map.sameFace_iff_eqvGen.mp (hri_sf.trans (M.toMap.sameFace_faceStep_iterate ri _))).mono
            fun _ _ f => Or.inl f
        have hzip_sf : M.SameFaceSide Γ zip (cellFace ip) :=
          (Map.sameFace_iff_eqvGen.mp (hrip_sf.trans (M.toMap.sameFace_faceStep_iterate rip _)).symm).mono
            fun _ _ f => Or.inl f
        have hzi_zip : M.SameFaceSide Γ zi zip :=
          hnode_sameSide_off_bdry w zi zip (hqi_eq ▸ hlabi ⟨qi, hqi⟩) (hqip_eq ▸ hlabip ⟨qip, hqip⟩)
            (hinner_not_b w hw_in)
        exact Relation.EqvGen.trans _ _ _ hzi_sf
          (Relation.EqvGen.trans _ _ _ hzi_zip (Relation.EqvGen.trans _ _ _ hzip_sf hip_side))
  intro i ⟨e, heP, hei⟩
  obtain ⟨t, ht, rfl⟩ := List.mem_iff_getElem.mp heP
  exact hall_t t ht i hei

/-- Two simple cycles in a graph `G` with the same vertex set and the same edge set have vertex
lists equal up to rotation and possible reversal. -/
public lemma cc_cycle_eq_rot_or_rev_rot {G : Graph} {C₁ C₂ : Cycle}
    (h1 : C₁.IsCycleIn G) (h2 : C₂.IsCycleIn G)
    (hV : ∀ v, v ∈ C₁.verts ↔ v ∈ C₂.verts)
    (hE : ∀ e, e ∈ C₁.edges ↔ e ∈ C₂.edges) :
    ∃ r : ℕ, C₁.verts = C₂.verts.rotate r ∨ C₁.verts = C₂.verts.reverse.rotate r := by
  have hlen : C₁.verts.length = C₂.verts.length := by
    have h1s : C₁.verts.toFinset = C₂.verts.toFinset := by
      ext v; simp only [List.mem_toFinset]; exact hV v
    rw [← List.toFinset_card_of_nodup h1.2.2.1, h1s, List.toFinset_card_of_nodup h2.2.2.1]
  have hLpos : 0 < C₂.verts.length := h2.1
  set L := C₂.verts.length
  have hnbr : ∀ (j : ℕ) (hj : j < L) (u : ℕ) (e : ℕ) (he : e < G.m),
      e ∈ C₂.edges → Joins (G.edge ⟨e, he⟩) (C₂.verts[j]'hj) u →
      u = C₂.verts[(j + 1) % L]'(Nat.mod_lt _ hLpos) ∨
      u = C₂.verts[(j + L - 1) % L]'(Nat.mod_lt _ hLpos) := by
    intro j hj u e he he_mem hjo
    obtain ⟨k, hk, hgk⟩ := List.mem_iff_getElem.mp he_mem
    have hk_lt : k < L := by have := h2.2.1; omega
    have hjo2 := h2.2.2.2.2.2 ⟨k, hk⟩
    have hge : G.edge ⟨C₂.edges[k]'hk, hjo2.1⟩ = G.edge ⟨e, he⟩ := by congr 1; exact Fin.ext hgk
    have hjo2' : Joins (G.edge ⟨e, he⟩) (C₂.verts[k]'hk_lt)
        (C₂.verts[(k + 1) % L]'(Nat.mod_lt _ hLpos)) := by
      rw [← hge]
      simpa only [List.getD_eq_getElem _ _ hk_lt, List.getD_eq_getElem _ _ (Nat.mod_lt _ hLpos),
        Fin.getElem_fin] using hjo2.2
    have hp : (C₂.verts[j]'hj = C₂.verts[k]'hk_lt ∧ u = C₂.verts[(k + 1) % L]'(Nat.mod_lt _ hLpos)) ∨
        (C₂.verts[j]'hj = C₂.verts[(k + 1) % L]'(Nat.mod_lt _ hLpos) ∧ u = C₂.verts[k]'hk_lt) := by
      rcases hjo with ⟨a1, a2⟩ | ⟨a1, a2⟩ <;> rcases hjo2' with ⟨b1, b2⟩ | ⟨b1, b2⟩
      · left; exact ⟨a1.symm.trans b1, a2.symm.trans b2⟩
      · right; exact ⟨a1.symm.trans b1, a2.symm.trans b2⟩
      · right; exact ⟨a2.symm.trans b2, a1.symm.trans b1⟩
      · left; exact ⟨a2.symm.trans b2, a1.symm.trans b1⟩
    rcases hp with ⟨hjk, hu⟩ | ⟨hjk, hu⟩
    · have hk_eq : j = k := (h2.2.2.1.getElem_inj_iff).mp hjk
      left; rw [hu]; congr 1; rw [hk_eq]
    · have hmod_eq : j = (k + 1) % L := (h2.2.2.1.getElem_inj_iff).mp hjk
      have hk_eq : k = (j + L - 1) % L := by
        rw [hmod_eq]
        by_cases h1lt : k + 1 < L
        · rw [Nat.mod_eq_of_lt h1lt, show k + 1 + L - 1 = k + L by omega, Nat.add_mod_right,
              Nat.mod_eq_of_lt hk_lt]
        · have : k + 1 = L := by omega
          rw [this, Nat.mod_self, Nat.zero_add, Nat.mod_eq_of_lt (by omega : L - 1 < L)]; omega
      right; rw [hu]; congr 1
  have h0_mem : C₁.verts[0]'(by omega) ∈ C₂.verts := (hV _).mp (List.getElem_mem _)
  obtain ⟨r, hr, hgr⟩ := List.mem_iff_getElem.mp h0_mem
  by_cases hL1 : L = 1
  · refine ⟨r, Or.inl ?_⟩
    apply List.ext_getElem (by simp [hlen, L])
    intro k hk1 _
    have hk0 : k = 0 := by omega
    subst hk0
    simp only [List.getElem_rotate, Nat.zero_add, Nat.mod_eq_of_lt hr]; exact hgr.symm
  · by_cases hL2 : L = 2
    · refine ⟨r, Or.inl ?_⟩
      apply List.ext_getElem (by simp [hlen, L])
      intro k hk1 _
      have hk_lt : k < 2 := by omega
      have h0e : C₁.verts[0]'(by omega) = C₂.verts[r]'hr := hgr.symm
      interval_cases k
      · simp only [List.getElem_rotate, Nat.zero_add, Nat.mod_eq_of_lt hr]; exact h0e
      · have h1_mem : C₁.verts[1]'(by omega) ∈ C₂.verts := (hV _).mp (List.getElem_mem _)
        obtain ⟨q, hq, hgq⟩ := List.mem_iff_getElem.mp h1_mem
        have hne01 : C₁.verts[0]'(by omega) ≠ C₁.verts[1]'(by omega) := fun h => by
          have := (h1.2.2.1.getElem_inj_iff).mp h; omega
        have hqr : q ≠ r := fun h =>
          hne01 (h0e.trans ((by subst h; exact hgq : C₂.verts[r]'hr = C₁.verts[1]'(by omega))))
        have hr2 : r < 2 := by omega
        have hq2 : q < 2 := by omega
        have hmod : (1 + r) % L = q := by rw [hL2]; omega
        rw [List.getElem_rotate, ← hgq]; congr 1; exact hmod.symm
    · have h3L : 3 ≤ L := by omega
      have hadj1 : ∀ k (hk : k < L),
          ∃ e : ℕ, ∃ he : e < G.m, e ∈ C₂.edges ∧
            Joins (G.edge ⟨e, he⟩) (C₁.verts[k]'(by omega))
              (C₁.verts[(k + 1) % L]'(by rw [hlen]; exact Nat.mod_lt _ hLpos)) := by
        intro k hk
        have hke : k < C₁.edges.length := by have := h1.2.1; omega
        have hjo := h1.2.2.2.2.2 ⟨k, hke⟩
        have h1lt : k < C₁.verts.length := by omega
        have h2lt : (k + 1) % C₁.verts.length < C₁.verts.length := Nat.mod_lt _ (by omega)
        have hjo' : Joins (G.edge ⟨C₁.edges[k]'hke, hjo.1⟩)
            (C₁.verts.getD k 0) (C₁.verts.getD ((k + 1) % C₁.verts.length) 0) := hjo.2
        rw [List.getD_eq_getElem C₁.verts 0 h1lt, List.getD_eq_getElem C₁.verts 0 h2lt] at hjo'
        refine ⟨C₁.edges[k]'hke, hjo.1, (hE _).mp (List.getElem_mem hke), ?_⟩
        simpa only [hlen] using hjo'
      obtain ⟨e0, he0, he0_m, hjo0⟩ := hadj1 0 (by omega)
      have hjo0' : Joins (G.edge ⟨e0, he0⟩) (C₂.verts[r]'hr) (C₁.verts[1]'(by omega)) := by
        rw [hgr]
        simpa only [Nat.zero_add, Nat.mod_eq_of_lt (show 1 < L by omega)] using hjo0
      rcases hnbr r hr _ e0 he0 he0_m hjo0' with hfwd1 | hbwd1
      · have hfwd : ∀ k (hk : k < L), C₁.verts[k]'(by omega) = C₂.verts[(k + r) % L]'(Nat.mod_lt _ hLpos) := by
          intro k
          induction k using Nat.strong_induction_on with
          | ind k ih =>
            intro hk
            rcases k with _ | _ | k'
            · simp only [Nat.zero_add]; rw [← hgr]; congr 1; exact (Nat.mod_eq_of_lt hr).symm
            · have h1r : (1 + r) % L = (r + 1) % L := by congr 1; omega
              rw [hfwd1]; congr 1; exact h1r.symm
            · have hprev := ih (k' + 1) (by omega) (by omega)
              have hprev2 := ih k' (by omega) (by omega)
              obtain ⟨ek, hek, hek_m, hjok⟩ := hadj1 (k' + 1) (by omega)
              have hjok' : Joins (G.edge ⟨ek, hek⟩) (C₂.verts[(k' + 1 + r) % L]'(Nat.mod_lt _ hLpos))
                  (C₁.verts[k' + 2]'(by omega)) := by
                rw [← hprev]
                simpa only [Nat.mod_eq_of_lt (show k' + 1 + 1 < L by omega)] using hjok
              rcases hnbr ((k' + 1 + r) % L) (Nat.mod_lt _ hLpos) _ ek hek hek_m hjok' with h1' | h2'
              · rw [h1']; congr 1; rw [Nat.mod_add_mod]; congr 1; omega
              · have hback_mod : ((k' + 1 + r) % L + L - 1) % L = (k' + r) % L := by
                  have hlt := Nat.mod_lt (k' + 1 + r) hLpos
                  by_cases h0 : (k' + 1 + r) % L = 0
                  · rw [h0, Nat.zero_add, Nat.mod_eq_of_lt (by omega : L - 1 < L)]
                    rcases Nat.dvd_of_mod_eq_zero h0 with ⟨q, hq⟩
                    have hq_pos : 0 < q := by nlinarith
                    have heq : k' + r = (q - 1) * L + (L - 1) := by
                      have : L * q = (q - 1) * L + L := by rw [Nat.mul_comm, ← Nat.add_one_mul]; congr 1; omega
                      omega
                    rw [heq, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt (by omega)]
                  · rw [show (k' + 1 + r) % L + L - 1 = ((k' + 1 + r) % L - 1) + L by omega,
                        Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
                    have h1m : (k' + 1 + r) % L = ((k' + r) % L + 1) % L := by
                      rw [show k' + 1 + r = (k' + r) + 1 by omega, Nat.add_mod,
                          Nat.mod_eq_of_lt (show 1 < L by omega)]
                    have hm_lt : (k' + r) % L < L := Nat.mod_lt (k' + r) hLpos
                    by_cases hlast : (k' + r) % L + 1 = L
                    · rw [h1m, hlast, Nat.mod_self] at h0; exact (h0 rfl).elim
                    · rw [h1m, Nat.mod_eq_of_lt (by omega)]; omega
                have hcontra : C₁.verts[k' + 2]'(by omega) = C₁.verts[k']'(by omega) := by
                  rw [h2', hprev2]; congr 1
                have := (h1.2.2.1.getElem_inj_iff).mp hcontra; omega
        refine ⟨r, Or.inl ?_⟩
        apply List.ext_getElem (by simp [hlen, L])
        intro k hk1 _
        rw [List.getElem_rotate]; exact hfwd k (by omega)
      · have hbwd : ∀ k (hk : k < L), C₁.verts[k]'(by omega) = C₂.verts[(r + L - k) % L]'(Nat.mod_lt _ hLpos) := by
          intro k
          induction k using Nat.strong_induction_on with
          | ind k ih =>
            intro hk
            rcases k with _ | _ | k'
            · simp only [Nat.sub_zero, Nat.add_mod_right]; rw [← hgr]; congr 1; exact (Nat.mod_eq_of_lt hr).symm
            · exact hbwd1
            · have hprev := ih (k' + 1) (by omega) (by omega)
              have hprev2 := ih k' (by omega) (by omega)
              obtain ⟨ek, hek, hek_m, hjok⟩ := hadj1 (k' + 1) (by omega)
              have hjok' : Joins (G.edge ⟨ek, hek⟩) (C₂.verts[(r + L - (k' + 1)) % L]'(Nat.mod_lt _ hLpos))
                  (C₁.verts[k' + 2]'(by omega)) := by
                rw [← hprev]
                simpa only [Nat.mod_eq_of_lt (show k' + 1 + 1 < L by omega)] using hjok
              rcases hnbr ((r + L - (k' + 1)) % L) (Nat.mod_lt _ hLpos) _ ek hek hek_m hjok' with h1' | h2'
              · have hfwd_mod : ((r + L - (k' + 1)) % L + 1) % L = (r + L - k') % L := by
                  rw [Nat.mod_add_mod]; congr 1; omega
                have hcontra : C₁.verts[k' + 2]'(by omega) = C₁.verts[k']'(by omega) := by
                  rw [h1', hprev2]; congr 1
                have := (h1.2.2.1.getElem_inj_iff).mp hcontra; omega
              · rw [h2']; congr 1
                have hlt := Nat.mod_lt (r + L - (k' + 1)) hLpos
                by_cases h0 : (r + L - (k' + 1)) % L = 0
                · rw [h0, Nat.zero_add, Nat.mod_eq_of_lt (by omega : L - 1 < L)]
                  rcases Nat.dvd_of_mod_eq_zero h0 with ⟨q, hq⟩
                  have hq1 : q = 1 := by
                    have hrl : r + L - (k' + 1) < 2 * L := by omega
                    have hrl_pos : 0 < r + L - (k' + 1) := by omega
                    nlinarith
                  have hrk : r + L - (k' + 1) = L := by rw [hq, hq1, mul_one]
                  have heq : r + L - (k' + 2) = L - 1 := by omega
                  rw [heq, Nat.mod_eq_of_lt (by omega)]
                · rw [show (r + L - (k' + 1)) % L + L - 1 = ((r + L - (k' + 1)) % L - 1) + L by omega,
                      Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
                  have h1m : (r + L - (k' + 1)) % L = ((r + L - (k' + 2)) % L + 1) % L := by
                    rw [show r + L - (k' + 1) = (r + L - (k' + 2)) + 1 by omega, Nat.add_mod,
                        Nat.mod_eq_of_lt (show 1 < L by omega)]
                  have hm_lt : (r + L - (k' + 2)) % L < L := Nat.mod_lt (r + L - (k' + 2)) hLpos
                  by_cases hlast : (r + L - (k' + 2)) % L + 1 = L
                  · rw [h1m, hlast, Nat.mod_self] at h0; exact (h0 rfl).elim
                  · rw [h1m, Nat.mod_eq_of_lt (Nat.lt_of_le_of_ne (Nat.succ_le_of_lt hm_lt) hlast)]; exact Nat.add_sub_cancel _ 1
        refine ⟨L - 1 - r, Or.inr ?_⟩
        apply List.ext_getElem (by simp [hlen, L])
        intro k hk1 _
        rw [List.getElem_rotate, List.getElem_reverse, hbwd k (by omega)]
        congr 1; simp only [List.length_reverse]
        have hk_lt : k < L := by omega
        by_cases hkr : k ≤ r
        · have h1m : (k + (L - 1 - r)) % L = k + (L - 1 - r) := Nat.mod_eq_of_lt (by omega)
          have h2m : (r + L - k) % L = r - k := by
            rw [show r + L - k = (r - k) + L by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
          rw [h1m, h2m]; omega
        · have h1m : (k + (L - 1 - r)) % L = k - r - 1 := by
            rw [show k + (L - 1 - r) = (k - r - 1) + L by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
          have h2m : (r + L - k) % L = r + L - k := Nat.mod_eq_of_lt (by omega)
          rw [h1m, h2m]; omega

end MapCycleHelpers

/-! ## 2. Cut indices, center avoidance, and modular builders -/

section FlipRectsCtxBuild

/-- Canonical first node index in `[xLo col r0 .. xHi col r0]` on `D.pO col`. -/
public noncomputable def cc_firstNodeIdx_X {S : Society} {R : Rendition} {T : TracedMap S R}
    (hS : S.IsValid) {hR : R.IsRendition S} (hCyl : R.IsCylindrical)
    {arcChoice : Fin R.cells.length → Bool}
    {s : ℕ} {hs : 0 < s} {C : Fin s → Cycle} {hN : T.IsNest hR C}
    {P : Transaction} {X Y : List ℕ} {w : ℕ} (hw2 : 2 ≤ w)
    (hP : IsCrosscapWithSegments S P X Y)
    (D : CrosscapOrthTransData T hR arcChoice hs hN P X Y w)
    (col : Fin w) : ℕ :=
  open Classical in
  let r0 : Fin s := ⟨0, hs⟩
  let S_nd := (Finset.range (D.pO col).verts.length).filter fun k =>
    D.xLo col r0 ≤ k ∧ k ≤ D.xHi col r0 ∧
    ∃ hk : k < (D.pO col).verts.length, R.map.IsNode ((D.pO col).verts[k]'hk)
  have hne : S_nd.Nonempty := by
    classical
    obtain ⟨t, ht, h1, h2, hnd⟩ := cc_ring_col_has_node_X hS hCyl hw2 hP D r0 col
    obtain ⟨k, hk1, hk2, hk_lt, hgk⟩ := (D.hc_mem_X r0 col _).mpr ⟨t, h1, h2, ht, rfl⟩
    exact ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hk_lt, hk1, hk2, hk_lt, hgk.symm ▸ hnd⟩⟩
  S_nd.min' hne

/-- Canonical last node index in `[yLo col r0 .. yHi col r0]` on `D.pO col`. -/
public noncomputable def cc_lastNodeIdx_Y {S : Society} {R : Rendition} {T : TracedMap S R}
    (hS : S.IsValid) {hR : R.IsRendition S} (hCyl : R.IsCylindrical)
    {arcChoice : Fin R.cells.length → Bool}
    {s : ℕ} {hs : 0 < s} {C : Fin s → Cycle} {hN : T.IsNest hR C}
    {P : Transaction} {X Y : List ℕ} {w : ℕ} (hw2 : 2 ≤ w)
    (hP : IsCrosscapWithSegments S P X Y)
    (D : CrosscapOrthTransData T hR arcChoice hs hN P X Y w)
    (col : Fin w) : ℕ :=
  open Classical in
  let r0 : Fin s := ⟨0, hs⟩
  let S_nd := (Finset.range (D.pO col).verts.length).filter fun k =>
    D.yLo col r0 ≤ k ∧ k ≤ D.yHi col r0 ∧
    ∃ hk : k < (D.pO col).verts.length, R.map.IsNode ((D.pO col).verts[k]'hk)
  have hne : S_nd.Nonempty := by
    classical
    obtain ⟨t, ht, h1, h2, hnd⟩ := cc_ring_col_has_node_Y hS hCyl hw2 hP D r0 col
    obtain ⟨k, hk1, hk2, hk_lt, hgk⟩ := (D.hc_mem_Y r0 col _).mpr ⟨t, h1, h2, ht, rfl⟩
    exact ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hk_lt, hk1, hk2, hk_lt, hgk.symm ▸ hnd⟩⟩
  S_nd.max' hne

public lemma cc_firstNodeIdx_X_spec {S : Society} {R : Rendition} {T : TracedMap S R}
    (hS : S.IsValid) {hR : R.IsRendition S} (hCyl : R.IsCylindrical)
    {arcChoice : Fin R.cells.length → Bool}
    {s : ℕ} {hs : 0 < s} {C : Fin s → Cycle} {hN : T.IsNest hR C}
    {P : Transaction} {X Y : List ℕ} {w : ℕ} (hw2 : 2 ≤ w)
    (hP : IsCrosscapWithSegments S P X Y)
    (D : CrosscapOrthTransData T hR arcChoice hs hN P X Y w)
    (col : Fin w) :
    let r0 : Fin s := ⟨0, hs⟩
    let k := cc_firstNodeIdx_X hS hCyl hw2 hP D col
    D.xLo col r0 ≤ k ∧ k ≤ D.xHi col r0 ∧
    (∃ hk : k < (D.pO col).verts.length, R.map.IsNode ((D.pO col).verts[k]'hk)) ∧
    (∀ k' (hk' : k' < (D.pO col).verts.length), D.xLo col r0 ≤ k' → k' < k →
      ¬ R.map.IsNode ((D.pO col).verts[k']'hk')) := by
  classical
  dsimp only [cc_firstNodeIdx_X]
  set r0 : Fin s := ⟨0, hs⟩
  set S_nd := (Finset.range (D.pO col).verts.length).filter fun k =>
    D.xLo col r0 ≤ k ∧ k ≤ D.xHi col r0 ∧
    ∃ hk : k < (D.pO col).verts.length, R.map.IsNode ((D.pO col).verts[k]'hk)
  have hne : S_nd.Nonempty := by
    obtain ⟨t, ht, h1, h2, hnd⟩ := cc_ring_col_has_node_X hS hCyl hw2 hP D r0 col
    obtain ⟨k, hk1, hk2, hk_lt, hgk⟩ := (D.hc_mem_X r0 col _).mpr ⟨t, h1, h2, ht, rfl⟩
    exact ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hk_lt, hk1, hk2, hk_lt, hgk.symm ▸ hnd⟩⟩
  have hm := Finset.mem_filter.mp (Finset.min'_mem S_nd hne)
  refine ⟨hm.2.1, hm.2.2.1, hm.2.2.2, fun k' hk' hlo hlt hnd => ?_⟩
  have hle : S_nd.min' hne ≤ k' := Finset.min'_le S_nd k' (Finset.mem_filter.mpr
    ⟨Finset.mem_range.mpr hk', hlo, le_trans (le_of_lt hlt) hm.2.2.1, hk', hnd⟩)
  exact absurd hlt (not_lt.mpr hle)

public lemma cc_lastNodeIdx_Y_spec {S : Society} {R : Rendition} {T : TracedMap S R}
    (hS : S.IsValid) {hR : R.IsRendition S} (hCyl : R.IsCylindrical)
    {arcChoice : Fin R.cells.length → Bool}
    {s : ℕ} {hs : 0 < s} {C : Fin s → Cycle} {hN : T.IsNest hR C}
    {P : Transaction} {X Y : List ℕ} {w : ℕ} (hw2 : 2 ≤ w)
    (hP : IsCrosscapWithSegments S P X Y)
    (D : CrosscapOrthTransData T hR arcChoice hs hN P X Y w)
    (col : Fin w) :
    let r0 : Fin s := ⟨0, hs⟩
    let k := cc_lastNodeIdx_Y hS hCyl hw2 hP D col
    D.yLo col r0 ≤ k ∧ k ≤ D.yHi col r0 ∧
    (∃ hk : k < (D.pO col).verts.length, R.map.IsNode ((D.pO col).verts[k]'hk)) ∧
    (∀ k' (hk' : k' < (D.pO col).verts.length), k < k' → k' ≤ D.yHi col r0 →
      ¬ R.map.IsNode ((D.pO col).verts[k']'hk')) := by
  classical
  dsimp only [cc_lastNodeIdx_Y]
  set r0 : Fin s := ⟨0, hs⟩
  set S_nd := (Finset.range (D.pO col).verts.length).filter fun k =>
    D.yLo col r0 ≤ k ∧ k ≤ D.yHi col r0 ∧
    ∃ hk : k < (D.pO col).verts.length, R.map.IsNode ((D.pO col).verts[k]'hk)
  have hne : S_nd.Nonempty := by
    obtain ⟨t, ht, h1, h2, hnd⟩ := cc_ring_col_has_node_Y hS hCyl hw2 hP D r0 col
    obtain ⟨k, hk1, hk2, hk_lt, hgk⟩ := (D.hc_mem_Y r0 col _).mpr ⟨t, h1, h2, ht, rfl⟩
    exact ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hk_lt, hk1, hk2, hk_lt, hgk.symm ▸ hnd⟩⟩
  have hm := Finset.mem_filter.mp (Finset.max'_mem S_nd hne)
  refine ⟨hm.2.1, hm.2.2.1, hm.2.2.2, fun k' hk' hgt hhi hnd => ?_⟩
  have hge : k' ≤ S_nd.max' hne := Finset.le_max' S_nd k' (Finset.mem_filter.mpr
    ⟨Finset.mem_range.mpr hk', le_trans hm.2.1 (le_of_lt hgt), hhi, hk', hnd⟩)
  exact absurd hgt (not_lt.mpr hge)

/-- Every society vertex of `S` avoids `(T.closedInnerSubgraph arcChoice Γ0 (C 0)).verts` whenever
`2 ≤ s`. -/
public lemma cc_site_not_CI0 {S : Society} {R : Rendition} {T : TracedMap S R}
    {hR : R.IsRendition S} (hCyl : R.IsCylindrical) {arcChoice : Fin R.cells.length → Bool}
    {s : ℕ} {hs : 0 < s} (hs2 : 2 ≤ s) {C : Fin s → Cycle} (hN : T.IsNest hR C)
    {v : ℕ} (hv : v ∈ S.sites) :
    v ∉ (T.closedInnerSubgraph arcChoice
      (T.fullTrace hR (hN.grounded ⟨0, hs⟩) (hN.avoids_center ⟨0, hs⟩)) (C ⟨0, hs⟩)).verts := by
  let r0 : Fin s := ⟨0, hs⟩
  let r1 : Fin s := ⟨1, by omega⟩
  have hv_O1 : v ∈ (T.outerSubgraph arcChoice
      (T.fullTrace hR (hN.grounded r1) (hN.avoids_center r1))).verts := by
    obtain ⟨r, hrf, pos, _, _, hlab⟩ := T.outer_appears
    obtain ⟨idx, hidx, rfl⟩ := List.mem_iff_getElem.mp hv
    right
    refine ⟨T.map.faceStep^[pos ⟨idx, hidx⟩] r, hlab ⟨idx, hidx⟩, ?_⟩
    exact (Map.sameFace_iff_eqvGen.mp ((hrf.trans (T.map.toMap.sameFace_faceStep_iterate r _)).symm)).mono
      fun _ _ f => Or.inl f
  exact fun hvCI => Set.disjoint_left.mp
    (T.lemma_10_3_part1 hR hCyl arcChoice hN (show r0 < r1 from Fin.mk_lt_mk.mpr (by omega))).1
    hvCI (Or.inl hv_O1)

/-- Prefix `pathSlice (D.pO col) 0 k_end` (up to `k_end ≤ xHi col r0`) avoids `R.center` edges. -/
public lemma cc_prefixX_avoids_center {S : Society} {R : Rendition} {T : TracedMap S R}
    {hR : R.IsRendition S} (hCyl : R.IsCylindrical) {arcChoice : Fin R.cells.length → Bool}
    {s : ℕ} {hs : 0 < s} {C : Fin s → Cycle} {hN : T.IsNest hR C}
    {P : Transaction} {X Y : List ℕ} {w : ℕ}
    (D : CrosscapOrthTransData T hR arcChoice hs hN P X Y w)
    (col : Fin w) {k_end : ℕ} (hk_end : k_end ≤ D.xHi col ⟨0, hs⟩)
    (hk_lt : k_end < (D.pO col).verts.length) :
    ∀ e ∈ (pathSlice (D.pO col) 0 k_end (Nat.zero_le _) hk_lt).edges,
      e ∉ (R.cells[R.center]'hCyl.1).edges := by
  intro e he he_ctr
  let r0 : Fin s := ⟨0, hs⟩
  let Γ0 := T.fullTrace hR (hN.grounded r0) (hN.avoids_center r0)
  have hlen_e : (D.pO col).edges.length + 1 = (D.pO col).verts.length := (D.hpO_path col).1.2.2.1
  obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp he
  have hj_lt : j < k_end := by simpa [pathSlice] using hj
  have hget : (pathSlice (D.pO col) 0 k_end (Nat.zero_le _) hk_lt).edges[j]'hj =
      (D.pO col).edges[j]'(by omega) := by
    simp only [pathSlice, List.getElem_ofFn, Nat.zero_add]
    exact List.getD_eq_getElem _ _ (by omega)
  rw [hget] at he_ctr
  by_cases hlt : j < D.xLo col r0
  · obtain ⟨_, _, hjo⟩ := (D.hpO_path col).1.2.2.2.2 ⟨j, by omega⟩
    rw [List.getD_eq_getElem _ _ (by omega : j < (D.pO col).verts.length),
        List.getD_eq_getElem _ _ (by omega : j + 1 < (D.pO col).verts.length)] at hjo
    obtain ⟨_, hu, hv⟩ := hR.edge_ends_in_cell (List.getElem_mem hCyl.1) he_ctr
    have hmem_ctr : (D.pO col).verts[j]'(by omega) ∈ (R.cells[R.center]'hCyl.1).verts := by
      rcases hjo with ⟨h1, _⟩ | ⟨_, h2⟩
      · exact h1.symm ▸ hu
      · exact h2.symm ▸ hv
    have hmem_I0 : (D.pO col).verts[j]'(by omega) ∈ (T.innerSubgraph arcChoice Γ0).verts := by
      left; right
      refine ⟨⟨R.center, hCyl.1⟩, ?_, hmem_ctr⟩
      simp only [TracedMap.onDiskSide, TracedMap.shrunkFace, ↓reduceDIte]
      exact Relation.EqvGen.refl _
    exact D.hxy_not_inner col r0 j (by omega) (Or.inl hlt) (Or.inl hmem_I0)
  · let Ppre := pathSlice (D.pO col) 0 (D.mid col) (Nat.zero_le _) (D.hmid_lt col)
    obtain ⟨a0, a1, ha01, ha1lt, hV, hE, _, _, _, _, _, _, _, _⟩ :=
      T.orthogonal_ray_decomp hR hCyl arcChoice
        (T.fullTrace_isCycle hR (hN.grounded r0) (hN.avoids_center r0)) (hN.separates r0)
        (T.trackNodes_fullTrace_subset hR (hN.grounded r0) (hN.avoids_center r0))
        (D.hradX col).1.1 (D.hradX col).1.2.1 (D.hradX col).1.2.2.1 ((D.hradX col).2 r0)
    have hord := D.hxy_ord col r0
    have hlen_pre : Ppre.verts.length = D.mid col + 1 := by
      dsimp only [Ppre]; rw [pathSlice_length]; omega
    have ha1_le_mid : a1 ≤ D.mid col := by
      have ha1' : a1 < Ppre.verts.length := ha1lt
      omega
    have hget_pre_v : ∀ q (hq : q < Ppre.verts.length),
        Ppre.verts[q]'hq = (D.pO col).verts[q]'(by omega) := by
      intro q hq; dsimp only [Ppre]; rw [pathSlice_getElem]; simp only [Nat.zero_add]
    have ha0_eq : a0 = D.xLo col r0 := by
      have h1 : D.xLo col r0 ≤ a0 := by
        have hm := (hV ⟨a0, by omega⟩).mpr ⟨le_rfl, ha01⟩
        simp only [Fin.getElem_fin] at hm; rw [hget_pre_v] at hm
        rcases (D.hxy_mem_C col r0 a0 (by omega)).mp hm with h | h <;> omega
      have h2 : a0 ≤ D.xLo col r0 := by
        have hm : Ppre.verts[D.xLo col r0]'(by omega) ∈ (C r0).verts := by
          rw [hget_pre_v]
          exact (D.hxy_mem_C col r0 (D.xLo col r0) (by omega)).mpr (Or.inl ⟨le_rfl, hord.1⟩)
        exact ((hV ⟨D.xLo col r0, by rw [← hlen_pre] at *; omega⟩).mp hm).1
      omega
    have ha1_eq : a1 = D.xHi col r0 := by
      have h1 : a1 ≤ D.xHi col r0 := by
        have hm := (hV ⟨a1, ha1lt⟩).mpr ⟨ha01, le_rfl⟩
        simp only [Fin.getElem_fin] at hm; rw [hget_pre_v] at hm
        rcases (D.hxy_mem_C col r0 a1 (by omega)).mp hm with h | h <;> omega
      have h2 : D.xHi col r0 ≤ a1 := by
        have hm : Ppre.verts[D.xHi col r0]'(by omega) ∈ (C r0).verts := by
          rw [hget_pre_v]
          exact (D.hxy_mem_C col r0 (D.xHi col r0) (by omega)).mpr (Or.inl ⟨hord.1, le_rfl⟩)
        exact ((hV ⟨D.xHi col r0, by change D.xHi col r0 < Ppre.verts.length; omega⟩).mp hm).2
      omega
    have hk_end' : k_end ≤ D.xHi col r0 := hk_end
    have hpre_elen : Ppre.edges.length = D.mid col := by simp [Ppre, pathSlice]
    have hj_in_Ppre : j < Ppre.edges.length := by omega
    have he_C0 : Ppre.edges[j]'hj_in_Ppre ∈ (C r0).edges :=
      (hE ⟨j, hj_in_Ppre⟩).mpr ⟨by change a0 ≤ j; omega, by change j < a1; omega⟩
    have hget_pre : Ppre.edges[j]'hj_in_Ppre = (D.pO col).edges[j]'(by omega) := by
      simp only [Ppre, pathSlice, List.getElem_ofFn, Nat.zero_add]
      exact List.getD_eq_getElem _ _ (by omega)
    rw [hget_pre] at he_C0
    exact hN.avoids_center r0 hCyl.1 _ he_C0 he_ctr

/-- Suffix `(pathSlice (D.pO col) k_start (len - 1)).reverse` (with `yLo col r0 ≤ k_start`) avoids
`R.center` edges. -/
public lemma cc_suffixY_avoids_center {S : Society} {R : Rendition} {T : TracedMap S R}
    {hR : R.IsRendition S} (hCyl : R.IsCylindrical) {arcChoice : Fin R.cells.length → Bool}
    {s : ℕ} {hs : 0 < s} {C : Fin s → Cycle} {hN : T.IsNest hR C}
    {P : Transaction} {X Y : List ℕ} {w : ℕ}
    (D : CrosscapOrthTransData T hR arcChoice hs hN P X Y w)
    (col : Fin w) {k_start : ℕ} (hk_start : D.yLo col ⟨0, hs⟩ ≤ k_start)
    (hk_lt : k_start < (D.pO col).verts.length) :
    ∀ e ∈ ((pathSlice (D.pO col) k_start ((D.pO col).verts.length - 1) (by omega) (by omega)).reverse).edges,
      e ∉ (R.cells[R.center]'hCyl.1).edges := by
  intro e he he_ctr
  let r0 : Fin s := ⟨0, hs⟩
  let Γ0 := T.fullTrace hR (hN.grounded r0) (hN.avoids_center r0)
  have hlen_e : (D.pO col).edges.length + 1 = (D.pO col).verts.length := (D.hpO_path col).1.2.2.1
  have he' : e ∈ (pathSlice (D.pO col) k_start ((D.pO col).verts.length - 1) (by omega) (by omega)).edges := by
    simpa [Path.reverse] using he
  obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp he'
  have hj_lt : j < (D.pO col).verts.length - 1 - k_start := by simpa [pathSlice] using hj
  have hget : (pathSlice (D.pO col) k_start ((D.pO col).verts.length - 1) (by omega) (by omega)).edges[j]'hj =
      (D.pO col).edges[k_start + j]'(by omega) := by
    simp only [pathSlice, List.getElem_ofFn]
    exact List.getD_eq_getElem _ _ (by omega)
  rw [hget] at he_ctr
  by_cases hgt : D.yHi col r0 < k_start + j + 1
  · obtain ⟨_, _, hjo⟩ := (D.hpO_path col).1.2.2.2.2 ⟨k_start + j, by omega⟩
    rw [List.getD_eq_getElem _ _ (by omega : k_start + j < (D.pO col).verts.length),
        List.getD_eq_getElem _ _ (by omega : k_start + j + 1 < (D.pO col).verts.length)] at hjo
    obtain ⟨_, hu, hv⟩ := hR.edge_ends_in_cell (List.getElem_mem hCyl.1) he_ctr
    have hmem_ctr : (D.pO col).verts[k_start + j + 1]'(by omega) ∈ (R.cells[R.center]'hCyl.1).verts := by
      rcases hjo with ⟨_, h2⟩ | ⟨h1, _⟩
      · exact h2.symm ▸ hv
      · exact h1.symm ▸ hu
    have hmem_I0 : (D.pO col).verts[k_start + j + 1]'(by omega) ∈ (T.innerSubgraph arcChoice Γ0).verts := by
      left; right
      refine ⟨⟨R.center, hCyl.1⟩, ?_, hmem_ctr⟩
      simp only [TracedMap.onDiskSide, TracedMap.shrunkFace, ↓reduceDIte]
      exact Relation.EqvGen.refl _
    exact D.hxy_not_inner col r0 (k_start + j + 1) (by omega) (Or.inr hgt) (Or.inl hmem_I0)
  · let Psuf := (pathSlice (D.pO col) (D.mid col) ((D.pO col).verts.length - 1)
      (by have := D.hmid_lt col; omega) (by have := D.hmid_lt col; omega)).reverse
    obtain ⟨a0, a1, ha01, ha1lt, hV, hE, _, _, _, _, _, _, _, _⟩ :=
      T.orthogonal_ray_decomp hR hCyl arcChoice
        (T.fullTrace_isCycle hR (hN.grounded r0) (hN.avoids_center r0)) (hN.separates r0)
        (T.trackNodes_fullTrace_subset hR (hN.grounded r0) (hN.avoids_center r0))
        (D.hradY col).1.1 (D.hradY col).1.2.1 (D.hradY col).1.2.2.1 ((D.hradY col).2 r0)
    have hord := D.hxy_ord col r0
    have hlen_suf : Psuf.verts.length = (D.pO col).verts.length - D.mid col := by
      simp only [Psuf, Path.reverse, List.length_reverse, pathSlice_length]; omega
    have ha1_lt' : a1 < (D.pO col).verts.length - D.mid col := hlen_suf ▸ ha1lt
    have hget_suf : ∀ q (hq : q < Psuf.verts.length),
        Psuf.verts[q]'hq = (D.pO col).verts[(D.pO col).verts.length - 1 - q]'(by omega) := by
      intro q hq
      simp only [Psuf, Path.reverse]
      rw [List.getElem_reverse, pathSlice_getElem]
      congr 1; simp only [pathSlice_length]; omega
    have ha0_eq : a0 = (D.pO col).verts.length - 1 - D.yHi col r0 := by
      have h1 : (D.pO col).verts.length - 1 - D.yHi col r0 ≤ a0 := by
        have hm := (hV ⟨a0, by omega⟩).mpr ⟨le_rfl, ha01⟩
        simp only [Fin.getElem_fin] at hm; rw [hget_suf] at hm
        rcases (D.hxy_mem_C col r0 _ (by omega)).mp hm with h | h <;> omega
      have h2 : a0 ≤ (D.pO col).verts.length - 1 - D.yHi col r0 := by
        have hm : Psuf.verts[(D.pO col).verts.length - 1 - D.yHi col r0]'(by omega) ∈ (C r0).verts := by
          rw [hget_suf]
          simpa only [show (D.pO col).verts.length - 1 - ((D.pO col).verts.length - 1 - D.yHi col r0) =
            D.yHi col r0 by omega] using (D.hxy_mem_C col r0 (D.yHi col r0) (by omega)).mpr (Or.inr ⟨hord.2.2.2.1, le_rfl⟩)
        exact ((hV ⟨(D.pO col).verts.length - 1 - D.yHi col r0, by omega⟩).mp hm).1
      omega
    have ha1_eq : a1 = (D.pO col).verts.length - 1 - D.yLo col r0 := by
      have h1 : a1 ≤ (D.pO col).verts.length - 1 - D.yLo col r0 := by
        have hm := (hV ⟨a1, ha1lt⟩).mpr ⟨ha01, le_rfl⟩
        simp only [Fin.getElem_fin] at hm; rw [hget_suf] at hm
        rcases (D.hxy_mem_C col r0 _ (by omega)).mp hm with h | h <;> omega
      have h2 : (D.pO col).verts.length - 1 - D.yLo col r0 ≤ a1 := by
        have hm : Psuf.verts[(D.pO col).verts.length - 1 - D.yLo col r0]'(by omega) ∈ (C r0).verts := by
          rw [hget_suf]
          simpa only [show (D.pO col).verts.length - 1 - ((D.pO col).verts.length - 1 - D.yLo col r0) =
            D.yLo col r0 by omega] using (D.hxy_mem_C col r0 (D.yLo col r0) (by omega)).mpr (Or.inr ⟨le_rfl, hord.2.2.2.1⟩)
        exact ((hV ⟨(D.pO col).verts.length - 1 - D.yLo col r0,
          by change (D.pO col).verts.length - 1 - D.yLo col r0 < Psuf.verts.length; omega⟩).mp hm).2
      omega
    have hk_start' : D.yLo col r0 ≤ k_start := hk_start
    let q := (D.pO col).verts.length - 2 - (k_start + j)
    have hsuf_elen : Psuf.edges.length = (D.pO col).verts.length - 1 - D.mid col := by
      simp only [Psuf, Path.reverse, List.length_reverse, pathSlice, List.length_ofFn]
    have hq_lt : q < Psuf.edges.length := by dsimp only [q]; omega
    have he_C0 : Psuf.edges[q]'hq_lt ∈ (C r0).edges :=
      (hE ⟨q, hq_lt⟩).mpr ⟨by change a0 ≤ q; dsimp only [q]; omega, by change q < a1; dsimp only [q]; omega⟩
    have hget_e : Psuf.edges[q]'hq_lt = (D.pO col).edges[k_start + j]'(by omega) := by
      simp only [Psuf, Path.reverse]
      rw [List.getElem_reverse]
      simp only [pathSlice, List.getElem_ofFn, List.length_ofFn]
      rw [List.getD_eq_getElem _ _ (by dsimp only [q]; omega)]
      congr 1; dsimp only [q]; omega
    rw [hget_e] at he_C0
    exact hN.avoids_center r0 hCyl.1 _ he_C0 he_ctr

private lemma list_decomp_ends {α : Type*} (l : List α) (hl : 2 ≤ l.length) {a b : α}
    (ha : l.head? = some a) (hb : l.getLast? = some b) :
    l = [a] ++ l.tail.dropLast ++ [b] := by
  cases l with
  | nil => simp at hl
  | cons x t =>
    simp only [List.head?_cons, Option.some.injEq] at ha
    subst ha
    cases t with
    | nil => simp at hl
    | cons y t' =>
      have hne : y :: t' ≠ [] := List.cons_ne_nil _ _
      have hgl : (y :: t').getLast hne = b := by
        rw [List.getLast?_cons] at hb
        exact Option.some.inj ((List.getLast?_eq_some_getLast hne).symm.trans hb)
      simp only [List.tail_cons, List.singleton_append]
      congr 1; rw [← hgl]; exact (List.dropLast_append_getLast hne).symm

/-- Build a boundary cycle flag list along `r_rim` for a contiguous segment `L` (`2 ≤ L.length`) of
`Ω`. -/
private lemma build_rim_arc {M : NodeMap} (hM : M.IsValid) {r : Fin M.F} {Ω L : List ℕ}
    (hfl : M.faceLength r = Ω.length)
    (hr_lab : ∀ k (hk : k < Ω.length), M.lab (M.faceStep^[k] r) = some (Ω[k]'hk))
    (hL_seg : IsSegmentList Ω L) (hL_len : 2 ≤ L.length) :
    ∃ (rim : List (Fin M.F)) (hrim_len : rim.length = L.length - 1),
      (∀ j (hj : j < rim.length),
        M.SameFace r (rim[j]'hj) ∧
        M.lab (rim[j]'hj) = some (L[j]'(by omega)) ∧
        M.lab (M.t0 (rim[j]'hj)) = some (L[j + 1]'(by omega)) ∧
        ∃ k < Ω.length, rim[j]'hj = M.faceStep^[k] r) ∧
      (∀ j (hj : j + 1 < rim.length),
        M.t1 (rim[j + 1]'hj) = M.t0 (rim[j]'(by omega))) := by
  rcases hL_seg with ⟨rot, rest, hrot⟩
  have hΩ_pos : 0 < Ω.length := by
    have := congrArg List.length hrot; simp at this; omega
  let rim : List (Fin M.F) :=
    (List.range (L.length - 1)).map fun j => M.faceStep^[(rot + j) % Ω.length] r
  have hL_ge : ∀ j (hj : j < L.length), L[j]'hj = Ω[(rot + j) % Ω.length]'(Nat.mod_lt _ hΩ_pos) := by
    intro j hj
    have h1 : (L ++ rest)[j]'(by simp; omega) = L[j]'hj := List.getElem_append_left hj
    rw [← h1]
    have h2 : (L ++ rest)[j]'(by simp; omega) = (Ω.rotate rot)[j]'(by rw [← hrot]; simp; omega) := by
      simp only [hrot]
    rw [h2, List.getElem_rotate]; congr 2; omega
  refine ⟨rim, by simp [rim], fun j hj => ?_, fun j hj => ?_⟩
  · have hj' : j < L.length - 1 := by simpa [rim] using hj
    have hge : rim[j]'hj = M.faceStep^[(rot + j) % Ω.length] r := by simp [rim]
    rw [hge]
    have hnext_step : M.faceStep (M.faceStep^[(rot + j) % Ω.length] r) =
        M.faceStep^[(rot + (j + 1)) % Ω.length] r := by
      rw [← Function.iterate_succ_apply' M.faceStep, ← M.toMap.faceStep_iterate_mod_faceLength r, hfl]
      have hmod : ((rot + j) % Ω.length + 1) % Ω.length = (rot + (j + 1)) % Ω.length := by
        rw [Nat.mod_add_mod]; congr 1
      simpa only [Nat.succ_eq_add_one] using congrArg (fun n => M.faceStep^[n] r) hmod
    have ht0_lab : M.lab (M.t0 (M.faceStep^[(rot + j) % Ω.length] r)) =
        M.lab (M.faceStep^[(rot + (j + 1)) % Ω.length] r) := by
      rw [← hnext_step, Map.faceStep, (hM.2.1 _).1]
    refine ⟨M.toMap.sameFace_faceStep_iterate r _, ?_, ?_, (rot + j) % Ω.length, Nat.mod_lt _ hΩ_pos, rfl⟩
    · rw [hr_lab _ (Nat.mod_lt _ hΩ_pos), ← hL_ge j (by omega)]
    · rw [ht0_lab, hr_lab _ (Nat.mod_lt _ hΩ_pos), ← hL_ge (j + 1) (by omega)]
  · have hj' : j + 1 < L.length - 1 := by simpa [rim] using hj
    have hge1 : rim[j]'(by omega) = M.faceStep^[(rot + j) % Ω.length] r := by simp [rim]
    have hge2 : rim[j + 1]'hj = M.faceStep^[(rot + (j + 1)) % Ω.length] r := by simp [rim]
    rw [hge1, hge2]
    have hnext_step : M.faceStep (M.faceStep^[(rot + j) % Ω.length] r) =
        M.faceStep^[(rot + (j + 1)) % Ω.length] r := by
      rw [← Function.iterate_succ_apply' M.faceStep, ← M.toMap.faceStep_iterate_mod_faceLength r, hfl]
      have hmod : ((rot + j) % Ω.length + 1) % Ω.length = (rot + (j + 1)) % Ω.length := by
        rw [Nat.mod_add_mod]; congr 1
      simpa only [Nat.succ_eq_add_one] using congrArg (fun n => M.faceStep^[n] r) hmod
    rw [← hnext_step, Map.faceStep, hM.1.t1_t1]

/-- Extract a directed flag arc from a node-labeled cycle `Γ` between `ia < ib`. -/
private lemma extract_cycle_arc_flags {M : NodeMap} {Γ : List (Fin M.F)}
    {nds : List ℕ} (hΓ_len : Γ.length = nds.length)
    (hΓ_lab : ∀ k (hk : k < Γ.length),
      M.lab (Γ[k]'hk) = some (nds[k]'(by omega)) ∧
      M.lab (M.t0 (Γ[k]'hk)) = some (nds[(k + 1) % Γ.length]'(by rw [← hΓ_len]; exact Nat.mod_lt _ (by omega))))
    {ia ib : ℕ} (hab : ia < ib) (hib : ib < nds.length) :
    ∃ (arc : List (Fin M.F)) (mid : List ℕ) (harc_len : arc.length = ib - ia) (hmid_len : mid.length = ib - ia - 1),
      (∀ k (hk : k < arc.length),
        M.lab (arc[k]'hk) = some (([nds[ia]'(by omega)] ++ mid ++ [nds[ib]'hib])[k]'(by simp [hmid_len]; omega)) ∧
        M.lab (M.t0 (arc[k]'hk)) = some (([nds[ia]'(by omega)] ++ mid ++ [nds[ib]'hib])[k + 1]'(by simp [hmid_len]; omega))) ∧
      (∀ c ∈ arc, c ∈ Γ) ∧
      ([nds[ia]'(by omega)] ++ mid ++ [nds[ib]'hib]).Sublist nds ∧
      (∀ v, v ∈ [nds[ia]'(by omega)] ++ mid ++ [nds[ib]'hib] ↔
        ∃ (t : ℕ) (ht : t < nds.length), ia ≤ t ∧ t ≤ ib ∧ nds[t]'ht = v) := by
  let arc : List (Fin M.F) := List.ofFn fun j : Fin (ib - ia) => Γ[ia + j.1]'(by omega)
  let mid : List ℕ := List.ofFn fun j : Fin (ib - ia - 1) => nds[ia + 1 + j.1]'(by omega)
  have hlen : arc.length = ib - ia := List.length_ofFn
  have hml : mid.length = ib - ia - 1 := List.length_ofFn
  have hfull_get : ∀ k (hk : k < ib - ia + 1),
      ([nds[ia]'(by omega)] ++ mid ++ [nds[ib]'hib])[k]'(by simp [hml]; omega) = nds[ia + k]'(by omega) := by
    intro k hk
    by_cases hk0 : k = 0
    · subst hk0; simp
    · by_cases hkl : k = ib - ia
      · subst hkl
        rw [List.getElem_append_right (by simp [hml]; omega)]
        have h0 : ib - ia - ([nds[ia]'(by omega)] ++ mid).length = 0 := by simp [hml]; omega
        simp [h0, show ia + (ib - ia) = ib by omega]
      · rw [List.getElem_append_left (by simp [hml]; omega),
            List.getElem_append_right (by simp; omega)]
        simp only [List.length_singleton, mid, List.getElem_ofFn]
        congr 1; omega
  have hsub : ([nds[ia]'(by omega)] ++ mid ++ [nds[ib]'hib]).Sublist nds := by
    have heq : [nds[ia]'(by omega)] ++ mid ++ [nds[ib]'hib] = (nds.drop ia).take (ib - ia + 1) := by
      apply List.ext_getElem (by simp [hml]; omega)
      intro k hk1 _
      have hk : k < ib - ia + 1 := by simp [hml] at hk1; omega
      rw [hfull_get k hk, List.getElem_take, List.getElem_drop]
    rw [heq]; exact (List.take_sublist _ _).trans (List.drop_sublist _ _)
  refine ⟨arc, mid, hlen, hml, ?_, ?_, hsub, ?_⟩
  · intro k hk
    have hk' : k < ib - ia := hlen ▸ hk
    have hge : arc[k]'hk = Γ[ia + k]'(by omega) := by simp [arc]
    rw [hge, hfull_get k (by omega), hfull_get (k + 1) (by omega)]
    have h1 := (hΓ_lab (ia + k) (by omega)).1
    have h2 := (hΓ_lab (ia + k) (by omega)).2
    have hmod : (ia + k + 1) % Γ.length = ia + (k + 1) := Nat.mod_eq_of_lt (by omega)
    have h2' : M.lab (M.t0 (Γ[ia + k]'(by omega))) = some (nds[ia + (k + 1)]'(by omega)) := by
      simpa only [hmod] using h2
    exact ⟨h1, h2'⟩
  · intro c hc
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hc
    simp only [arc, List.getElem_ofFn]; exact List.getElem_mem _
  · intro v; constructor
    · intro hv
      obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hv
      have hk' : k < ib - ia + 1 := by simp [hml] at hk; omega
      rw [hfull_get k hk']; exact ⟨ia + k, by omega, by omega, by omega, rfl⟩
    · rintro ⟨t, ht, h1, h2, rfl⟩
      have hge := hfull_get (t - ia) (by omega)
      have heq : nds[ia + (t - ia)]'(by omega) = nds[t]'ht := by congr 1; omega
      rw [← heq, ← hge]; exact List.getElem_mem _

/-- Align `Γ0 = T.fullTrace` to the node sublist `ov0_nds` of `ov0 = (D.ringCyc 0).verts.rotate (D.rot 0)`. -/
private lemma align_Γ0_to_ov0 {S : Society} {R : Rendition} {T : TracedMap S R}
    {hR : R.IsRendition S} {arcChoice : Fin R.cells.length → Bool}
    {s : ℕ} {hs : 0 < s} {C : Fin s → Cycle} {hN : T.IsNest hR C}
    {P : Transaction} {X Y : List ℕ} {w : ℕ}
    (D : CrosscapOrthTransData T hR arcChoice hs hN P X Y w) :
    let r0 : Fin s := ⟨0, hs⟩
    let Γ0 := T.fullTrace hR (hN.grounded r0) (hN.avoids_center r0)
    let ov0 := (D.ringCyc r0).verts.rotate (D.rot r0)
    ∃ (ov0_nds : List ℕ) (Γ0_al : List (Fin T.map.F)) (hΓ0al_len : Γ0_al.length = ov0_nds.length),
      ov0_nds.Sublist ov0 ∧ ov0_nds.Nodup ∧
      (∀ v, v ∈ ov0_nds ↔ v ∈ ov0 ∧ R.map.IsNode v) ∧
      (∀ c ∈ Γ0_al, T.map.OnCycle Γ0 c) ∧
      (∀ k (hk : k < Γ0_al.length),
        T.map.lab (Γ0_al[k]'hk) = some (ov0_nds[k]'(by omega)) ∧
        T.map.lab (T.map.t0 (Γ0_al[k]'hk)) =
          some (ov0_nds[(k + 1) % ov0_nds.length]'(Nat.mod_lt _ (by omega)))) := by
  classical
  intro r0 Γ0 ov0
  let p : ℕ → Bool := fun v => decide (R.map.IsNode v)
  let ov0_nds := ov0.filter p
  have hov0_nd : ov0.Nodup := List.nodup_rotate.mpr (D.hringCyc_isCycle r0).2.2.1
  have hov0_nds_sub : ov0_nds.Sublist ov0 := List.filter_sublist
  have hov0_nds_nd : ov0_nds.Nodup := hov0_nd.filter _
  have hov0_nds_iff : ∀ v, v ∈ ov0_nds ↔ v ∈ ov0 ∧ R.map.IsNode v := fun v => by
    simp [ov0_nds, p]
  have hΓ0_labs := T.fullTrace_labs hR (hN.grounded r0) (hN.avoids_center r0)
  have hΓ0_cyc := T.fullTrace_isCycle hR (hN.grounded r0) (hN.avoids_center r0)
  let cn := Rendition.cycleNodes R (C r0)
  have hcn_eq : cn = (C r0).verts.filter p := rfl
  have hcn_len : Γ0.length = cn.length := T.fullTrace_length hR (hN.grounded r0) (hN.avoids_center r0)
  have hcn_pos : 0 < cn.length := by rw [← hcn_len]; exact hΓ0_cyc.1
  have hΓ0_step : ∀ k (hk : k < Γ0.length),
      T.map.lab (Γ0[k]'hk) = some (cn[k]'(by omega)) ∧
      T.map.lab (T.map.t0 (Γ0[k]'hk)) = some (cn[(k + 1) % cn.length]'(Nat.mod_lt _ hcn_pos)) := by
    intro k hk
    have h1 : T.map.lab (Γ0[k]'hk) = some (cn[k]'(by omega)) := by
      have hm := congrArg (fun l => l[k]?) hΓ0_labs.1
      rw [List.getElem?_map, List.getElem?_map, List.getElem?_eq_getElem hk,
        List.getElem?_eq_getElem (show k < cn.length by omega)] at hm
      exact Option.some.inj hm
    have h2 : T.map.lab (T.map.t0 (Γ0[k]'hk)) = some (cn[(k + 1) % cn.length]'(Nat.mod_lt _ hcn_pos)) := by
      have hl := hΓ0_labs.2 ⟨k, hk⟩
      have hlt' : (k + 1) % Γ0.length < Γ0.length := Nat.mod_lt _ (by omega)
      have hm := congrArg (fun l => l[(k + 1) % Γ0.length]?) hΓ0_labs.1
      rw [List.getElem?_map, List.getElem?_map, List.getElem?_eq_getElem hlt',
        List.getElem?_eq_getElem (show (k + 1) % Γ0.length < cn.length by omega)] at hm
      have h3 : T.map.lab (T.map.t0 (Γ0[k]'hk)) = some (cn[(k + 1) % Γ0.length]'(by omega)) :=
        hl.trans (Option.some.inj hm)
      simpa only [hcn_len] using h3
    exact ⟨h1, h2⟩
  obtain ⟨r1, hrot1⟩ := cc_cycle_eq_rot_or_rev_rot (hN.grounded r0).1 (D.hringCyc_isCycle r0)
    (fun v => (D.hringCyc_verts r0 v).symm) (fun e => (D.hringCyc_edges r0 e).symm)
  have hfilt_rot : ∀ (l : List ℕ) (q : ℕ → Bool) (r : ℕ),
      ∃ r' : ℕ, (l.rotate r).filter q = (l.filter q).rotate r' := by
    intro l q r
    induction r generalizing l with
    | zero => exact ⟨0, by simp⟩
    | succ r ih =>
      rcases l with _ | ⟨a, t⟩
      · exact ⟨0, by simp⟩
      · have hstep : ((a :: t).rotate 1).filter q = ((a :: t).filter q).rotate (if q a then 1 else 0) := by
          simp only [List.rotate_cons_succ, List.rotate_zero, List.filter_append, List.filter_cons, List.filter_nil]
          cases q a <;> simp
        rw [show r + 1 = 1 + r by omega, ← List.rotate_rotate]
        obtain ⟨r', hr'⟩ := ih ((a :: t).rotate 1)
        rw [hr', hstep, List.rotate_rotate]
        exact ⟨_, rfl⟩
  have hrev_rot : ∀ (l : List ℕ) (r : ℕ), (l.rotate r).reverse = l.reverse.rotate (l.length - r % l.length) := by
    intro l r
    by_cases hl : l.length = 0
    · rw [List.eq_nil_of_length_eq_zero hl]; simp
    · have hpos : 0 < l.length := Nat.pos_of_ne_zero hl
      apply List.ext_getElem (by simp)
      intro i hi1 _
      simp only [List.length_reverse, List.length_rotate] at hi1
      rw [List.getElem_reverse, List.getElem_rotate, List.getElem_rotate, List.getElem_reverse]
      congr 1; simp only [List.length_reverse, List.length_rotate]
      have hr := Nat.mod_lt r hpos
      have hmod_r : (l.length - 1 - i + r) % l.length = (l.length - 1 - i + r % l.length) % l.length := by
        rw [Nat.add_mod_mod]
      by_cases hc : i + (l.length - r % l.length) < l.length
      · rw [Nat.mod_eq_of_lt hc, hmod_r]
        have heq : l.length - 1 - i + r % l.length = l.length - 1 - (i + (l.length - r % l.length)) + l.length := by omega
        rw [heq, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      · have hsub : (i + (l.length - r % l.length)) % l.length = i + (l.length - r % l.length) - l.length := by
          rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
        rw [hsub, hmod_r, Nat.mod_eq_of_lt (by omega)]; omega
  have hov0_rel : ∃ r' : ℕ, ov0_nds = cn.rotate r' ∨ ov0_nds = cn.reverse.rotate r' := by
    have hpos_r : 0 < (D.ringCyc r0).verts.length := (D.hringCyc_isCycle r0).1
    rcases hrot1 with hf | hb
    · have hcr : ov0 = (C r0).verts.rotate
          ((D.ringCyc r0).verts.length - r1 % (D.ringCyc r0).verts.length + D.rot r0) := by
        dsimp only [ov0]; rw [hf, List.rotate_rotate]
        apply List.ext_getElem (by simp)
        intro i hi1 _
        rw [List.getElem_rotate, List.getElem_rotate]; congr 1
        have hr1 := Nat.mod_lt r1 hpos_r
        have hdm := Nat.div_add_mod r1 (D.ringCyc r0).verts.length
        have hadd : r1 + ((D.ringCyc r0).verts.length - r1 % (D.ringCyc r0).verts.length) =
            (r1 / (D.ringCyc r0).verts.length + 1) * (D.ringCyc r0).verts.length := by
          rw [Nat.add_one_mul, Nat.mul_comm (r1 / _)]; omega
        have heq : i + (r1 + ((D.ringCyc r0).verts.length - r1 % (D.ringCyc r0).verts.length + D.rot r0)) =
            (i + D.rot r0) + (r1 / (D.ringCyc r0).verts.length + 1) * (D.ringCyc r0).verts.length := by omega
        rw [heq, Nat.add_mul_mod_self_right]
      obtain ⟨r', hr'⟩ := hfilt_rot (C r0).verts p _
      exact ⟨r', Or.inl (by dsimp only [ov0_nds]; rw [hcr, hr', ← hcn_eq])⟩
    · have hcr : ov0 = (C r0).verts.reverse.rotate (r1 + D.rot r0) := by
        dsimp only [ov0]
        rw [hb, hrev_rot, List.reverse_reverse, List.length_reverse, List.rotate_rotate]
        apply List.ext_getElem (by simp)
        intro i hi1 _
        rw [List.getElem_rotate, List.getElem_rotate]; congr 1
        have hr1 := Nat.mod_lt r1 hpos_r
        have hdm := Nat.div_add_mod r1 (D.ringCyc r0).verts.length
        have hadd : (D.ringCyc r0).verts.length - r1 % (D.ringCyc r0).verts.length + r1 =
            (r1 / (D.ringCyc r0).verts.length + 1) * (D.ringCyc r0).verts.length := by
          rw [Nat.add_one_mul, Nat.mul_comm (r1 / _)]; omega
        have heq : i + ((D.ringCyc r0).verts.length - r1 % (D.ringCyc r0).verts.length + (r1 + D.rot r0)) =
            (i + D.rot r0) + (r1 / (D.ringCyc r0).verts.length + 1) * (D.ringCyc r0).verts.length := by omega
        rw [heq, Nat.add_mul_mod_self_right]
      obtain ⟨r', hr'⟩ := hfilt_rot (C r0).verts.reverse p _
      refine ⟨r', Or.inr ?_⟩
      dsimp only [ov0_nds]; rw [hcr, hr', List.filter_reverse, ← hcn_eq]
  obtain ⟨r', hrel⟩ := hov0_rel
  rcases hrel with hfwd | hbwd
  · refine ⟨ov0_nds, Γ0.rotate r', by simp [hfwd, hcn_len], hov0_nds_sub, hov0_nds_nd, hov0_nds_iff,
      fun c hc => ⟨c, List.mem_rotate.mp hc, T.map.toMap.sameEdge_refl _⟩, fun k hk => ?_⟩
    have hlen_ov : ov0_nds.length = cn.length := by rw [hfwd, List.length_rotate]
    have hk_lt : k < Γ0.length := by simpa using hk
    rw [List.getElem_rotate]
    have hst := hΓ0_step ((k + r') % Γ0.length) (Nat.mod_lt _ (by omega))
    have hge1 : ov0_nds[k]'(by omega) = cn[(k + r') % cn.length]'(Nat.mod_lt _ hcn_pos) := by
      simpa only [hfwd] using List.getElem_rotate (l := cn) (n := r') (k := k) (by rw [List.length_rotate]; omega)
    have hge2 : ov0_nds[(k + 1) % ov0_nds.length]'(Nat.mod_lt _ (by omega)) =
        cn[((k + r') % Γ0.length + 1) % cn.length]'(Nat.mod_lt _ hcn_pos) := by
      have h1 : ov0_nds[(k + 1) % ov0_nds.length]'(Nat.mod_lt _ (by omega)) =
          cn[((k + 1) % ov0_nds.length + r') % cn.length]'(Nat.mod_lt _ hcn_pos) := by
        simpa only [hfwd] using List.getElem_rotate (l := cn) (n := r') (k := (k + 1) % ov0_nds.length)
          (by rw [List.length_rotate, ← hlen_ov]; exact Nat.mod_lt _ (by omega))
      rw [h1]; congr 1
      rw [hlen_ov, hcn_len, Nat.mod_add_mod, Nat.mod_add_mod]; congr 1; omega
    exact ⟨hst.1.trans (by rw [hge1]; congr 2; rw [hcn_len]), hst.2.trans (by rw [hge2])⟩
  · let Γ0_rev := Γ0.reverse.map T.map.t0
    let Γ0_al := Γ0_rev.rotate (r' + 1)
    have hlen_ov : ov0_nds.length = cn.length := by rw [hbwd, List.length_rotate, List.length_reverse]
    have hlen_al : Γ0_al.length = ov0_nds.length := by simp [Γ0_al, Γ0_rev, hcn_len, hlen_ov]
    refine ⟨ov0_nds, Γ0_al, hlen_al, hov0_nds_sub, hov0_nds_nd, hov0_nds_iff, ?_, ?_⟩
    · intro c hc
      have hc' : c ∈ Γ0_rev := List.mem_rotate.mp hc
      obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hc'
      exact ⟨g, List.mem_reverse.mp hg, T.map.toMap.sameEdge_t0 g⟩
    · intro k hk
      have hk_lt : k < cn.length := by omega
      have hget_al : Γ0_al[k]'hk = T.map.t0 (Γ0[cn.length - 1 - (k + (r' + 1)) % cn.length]'(by
          have := Nat.mod_lt (k + (r' + 1)) hcn_pos; omega)) := by
        dsimp only [Γ0_al, Γ0_rev]
        rw [List.getElem_rotate, List.getElem_map, List.getElem_reverse]
        congr 2; simp only [List.length_map, List.length_reverse, hcn_len]
      rw [hget_al, T.valid.1.t0_t0]
      have hst := hΓ0_step (cn.length - 1 - (k + (r' + 1)) % cn.length)
        (by have := Nat.mod_lt (k + (r' + 1)) hcn_pos; omega)
      have hidx_eq : ∀ m : ℕ, (cn.length - 1 - (m + 1) % cn.length + 1) % cn.length =
          cn.length - 1 - m % cn.length := by
        intro m
        have hm := Nat.mod_lt m hcn_pos
        by_cases hlast : m % cn.length + 1 < cn.length
        · have h1 : (m + 1) % cn.length = m % cn.length + 1 := by
            rw [Nat.add_mod, Nat.mod_eq_of_lt (show 1 < cn.length by omega)]
            exact Nat.mod_eq_of_lt hlast
          rw [h1, show cn.length - 1 - (m % cn.length + 1) + 1 = cn.length - 1 - m % cn.length by omega,
              Nat.mod_eq_of_lt (by omega)]
        · have hme : m % cn.length + 1 = cn.length := by omega
          have h1 : (m + 1) % cn.length = 0 := by
            by_cases hc1 : cn.length = 1
            · rw [hc1, Nat.mod_one]
            · rw [Nat.add_mod, Nat.mod_eq_of_lt (show 1 < cn.length by omega), hme, Nat.mod_self]
          rw [h1, Nat.sub_zero, show cn.length - 1 + 1 = cn.length by omega, Nat.mod_self]; omega
      have hge1 : ov0_nds[k]'(by omega) = cn[cn.length - 1 - (k + r') % cn.length]'(by
          have := Nat.mod_lt (k + r') hcn_pos; omega) := by
        have h1 : ov0_nds[k]'(by omega) = cn.reverse[(k + r') % cn.length]'(by
            rw [List.length_reverse]; exact Nat.mod_lt _ hcn_pos) := by
          simpa only [hbwd, List.length_reverse] using
            List.getElem_rotate (l := cn.reverse) (n := r') (k := k) (by rw [List.length_rotate, List.length_reverse]; omega)
        rw [h1, List.getElem_reverse]
      have hge2 : ov0_nds[(k + 1) % ov0_nds.length]'(Nat.mod_lt _ (by omega)) =
          cn[cn.length - 1 - (k + (r' + 1)) % cn.length]'(by
            have := Nat.mod_lt (k + (r' + 1)) hcn_pos; omega) := by
        have h1 : ov0_nds[(k + 1) % ov0_nds.length]'(Nat.mod_lt _ (by omega)) =
            cn.reverse[((k + 1) % ov0_nds.length + r') % cn.length]'(by
              rw [List.length_reverse]; exact Nat.mod_lt _ hcn_pos) := by
          simpa only [hbwd, List.length_reverse] using
            List.getElem_rotate (l := cn.reverse) (n := r') (k := (k + 1) % ov0_nds.length)
              (by rw [List.length_rotate, List.length_reverse, ← hlen_ov]; exact Nat.mod_lt _ (by omega))
        rw [h1, List.getElem_reverse]; congr 2
        rw [hlen_ov, Nat.mod_add_mod]; congr 1; omega
      constructor
      · rw [hst.2, hge1]; congr 2
        have := hidx_eq (k + r')
        simpa only [show k + (r' + 1) = k + r' + 1 by omega] using this
      · rw [hst.1, hge2]

/-- Concatenate 4 flag segments into a simple cycle and verify `IsCycle`, `map lab`, and stepwise `lab`/`t0 lab`. -/
private lemma assemble_4arc_cycle {M : NodeMap} (hM : M.IsValid)
    {A B C D : List (Fin M.F)} {a0 b0 c0 d0 : ℕ} {aIn bIn cIn dIn : List ℕ}
    (hA_len : A.length = aIn.length + 1) (hB_len : B.length = bIn.length + 1)
    (hC_len : C.length = cIn.length + 1) (hD_len : D.length = dIn.length + 1)
    (hA_step : ∀ k (hk : k < A.length),
      M.lab (A[k]'hk) = some (([a0] ++ aIn ++ [b0])[k]'(by simp; omega)) ∧
      M.lab (M.t0 (A[k]'hk)) = some (([a0] ++ aIn ++ [b0])[k + 1]'(by simp; omega)))
    (hB_step : ∀ k (hk : k < B.length),
      M.lab (B[k]'hk) = some (([b0] ++ bIn ++ [c0])[k]'(by simp; omega)) ∧
      M.lab (M.t0 (B[k]'hk)) = some (([b0] ++ bIn ++ [c0])[k + 1]'(by simp; omega)))
    (hC_step : ∀ k (hk : k < C.length),
      M.lab (C[k]'hk) = some (([c0] ++ cIn ++ [d0])[k]'(by simp; omega)) ∧
      M.lab (M.t0 (C[k]'hk)) = some (([c0] ++ cIn ++ [d0])[k + 1]'(by simp; omega)))
    (hD_step : ∀ k (hk : k < D.length),
      M.lab (D[k]'hk) = some (([d0] ++ dIn ++ [a0])[k]'(by simp; omega)) ∧
      M.lab (M.t0 (D[k]'hk)) = some (([d0] ++ dIn ++ [a0])[k + 1]'(by simp; omega)))
    (hnd : ([a0] ++ aIn ++ [b0] ++ bIn ++ [c0] ++ cIn ++ [d0] ++ dIn).Nodup) :
    let Γ := A ++ B ++ C ++ D
    let bdry := [a0] ++ aIn ++ [b0] ++ bIn ++ [c0] ++ cIn ++ [d0] ++ dIn
    M.IsCycle Γ ∧
    Γ.map M.lab = bdry.map some ∧
    (∀ q : Fin Γ.length,
      (∃ h1 : q.1 < bdry.length, M.lab Γ[q] = some (bdry[q.1]'h1)) ∧
      (∃ h2 : (q.1 + 1) % Γ.length < bdry.length,
        M.lab (M.t0 Γ[q]) = some (bdry[(q.1 + 1) % Γ.length]'h2))) := by
  intro Γ bdry
  let nA := aIn.length + 1
  let nB := bIn.length + 1
  let nC := cIn.length + 1
  let nD := dIn.length + 1
  let aL := [a0] ++ aIn; let bL := [b0] ++ bIn; let cL := [c0] ++ cIn; let dL := [d0] ++ dIn
  have haL : aL.length = nA := by simp [aL, nA]
  have hbL : bL.length = nB := by simp [bL, nB]
  have hcL : cL.length = nC := by simp [cL, nC]
  have hdL : dL.length = nD := by simp [dL, nD]
  have hbd_eq : bdry = aL ++ bL ++ cL ++ dL := by simp [bdry, aL, bL, cL, dL, List.append_assoc]
  have hlen_bd : bdry.length = nA + nB + nC + nD := by
    rw [hbd_eq, List.length_append, List.length_append, List.length_append, haL, hbL, hcL, hdL]
  have hlen_Γ : Γ.length = nA + nB + nC + nD := by
    simp only [Γ, List.length_append, hA_len, hB_len, hC_len, hD_len, nA, nB, nC, nD]
  have hlenΓ : Γ.length = bdry.length := hlen_Γ.trans hlen_bd.symm
  have hlen4 : 4 ≤ Γ.length := by dsimp only [nA, nB, nC, nD] at hlen_Γ; omega
  have hb_getA : ∀ k (hk : k < nA), bdry[k]'(by omega) = (aL ++ [b0])[k]'(by simp [haL]; omega) := by
    intro k hk
    have h1 : bdry[k]'(by omega) = (aL ++ (bL ++ cL ++ dL))[k]'(by simp [haL, hbL, hcL, hdL]; omega) := by
      simp only [hbd_eq, List.append_assoc]
    have h2 : (aL ++ (bL ++ cL ++ dL))[k]'(by simp [haL, hbL, hcL, hdL]; omega) = aL[k]'(by rw [haL]; exact hk) :=
      List.getElem_append_left (by rw [haL]; exact hk)
    have h3 : (aL ++ [b0])[k]'(by simp [haL]; omega) = aL[k]'(by rw [haL]; exact hk) :=
      List.getElem_append_left (by rw [haL]; exact hk)
    exact (h1.trans h2).trans h3.symm
  have hb_getB : ∀ k (hk : k < nB), bdry[nA + k]'(by omega) = (bL ++ [c0])[k]'(by simp [hbL]; omega) := by
    intro k hk
    have h1 : bdry[nA + k]'(by omega) = (aL ++ (bL ++ (cL ++ dL)))[nA + k]'(by simp [haL, hbL, hcL, hdL]; omega) := by
      simp only [hbd_eq, List.append_assoc]
    have h2 : (aL ++ (bL ++ (cL ++ dL)))[nA + k]'(by simp [haL, hbL, hcL, hdL]; omega) =
        (bL ++ (cL ++ dL))[nA + k - aL.length]'(by simp [haL, hbL, hcL, hdL]; omega) :=
      List.getElem_append_right (by rw [haL]; omega)
    have h3 : (bL ++ (cL ++ dL))[nA + k - aL.length]'(by simp [haL, hbL, hcL, hdL]; omega) =
        (bL ++ (cL ++ dL))[k]'(by simp [hbL, hcL, hdL]; omega) := by congr 1; omega
    have h4 : (bL ++ (cL ++ dL))[k]'(by simp [hbL, hcL, hdL]; omega) = bL[k]'(by rw [hbL]; exact hk) :=
      List.getElem_append_left (by rw [hbL]; exact hk)
    have h5 : (bL ++ [c0])[k]'(by simp [hbL]; omega) = bL[k]'(by rw [hbL]; exact hk) :=
      List.getElem_append_left (by rw [hbL]; exact hk)
    exact ((h1.trans h2).trans (h3.trans h4)).trans h5.symm
  have hb_getC : ∀ k (hk : k < nC), bdry[nA + nB + k]'(by omega) = (cL ++ [d0])[k]'(by simp [hcL]; omega) := by
    intro k hk
    have h1 : bdry[nA + nB + k]'(by omega) = ((aL ++ bL) ++ (cL ++ dL))[nA + nB + k]'(by simp [haL, hbL, hcL, hdL]; omega) := by
      simp only [hbd_eq, List.append_assoc]
    have h2 : ((aL ++ bL) ++ (cL ++ dL))[nA + nB + k]'(by simp [haL, hbL, hcL, hdL]; omega) =
        (cL ++ dL)[nA + nB + k - (aL ++ bL).length]'(by simp [haL, hbL, hcL, hdL]; omega) :=
      List.getElem_append_right (by simp [haL, hbL])
    have h3 : (cL ++ dL)[nA + nB + k - (aL ++ bL).length]'(by simp [haL, hbL, hcL, hdL]; omega) =
        (cL ++ dL)[k]'(by simp [hcL, hdL]; omega) := by congr 1; simp [haL, hbL]
    have h4 : (cL ++ dL)[k]'(by simp [hcL, hdL]; omega) = cL[k]'(by rw [hcL]; exact hk) :=
      List.getElem_append_left (by rw [hcL]; exact hk)
    have h5 : (cL ++ [d0])[k]'(by simp [hcL]; omega) = cL[k]'(by rw [hcL]; exact hk) :=
      List.getElem_append_left (by rw [hcL]; exact hk)
    exact ((h1.trans h2).trans (h3.trans h4)).trans h5.symm
  have hb_getD : ∀ k (hk : k < nD), bdry[nA + nB + nC + k]'(by omega) = (dL ++ [a0])[k]'(by simp [hdL]; omega) := by
    intro k hk
    have h1 : bdry[nA + nB + nC + k]'(by omega) = ((aL ++ bL ++ cL) ++ dL)[nA + nB + nC + k]'(by simp [haL, hbL, hcL, hdL]; omega) := by
      simp only [hbd_eq]
    have h2 : ((aL ++ bL ++ cL) ++ dL)[nA + nB + nC + k]'(by simp [haL, hbL, hcL, hdL]; omega) =
        dL[nA + nB + nC + k - (aL ++ bL ++ cL).length]'(by simp [haL, hbL, hcL, hdL]; omega) :=
      List.getElem_append_right (by simp [haL, hbL, hcL]; omega)
    have h3 : dL[nA + nB + nC + k - (aL ++ bL ++ cL).length]'(by simp [haL, hbL, hcL, hdL]; omega) =
        dL[k]'(by rw [hdL]; exact hk) := by congr 1; simp [haL, hbL, hcL]; omega
    have h4 : (dL ++ [a0])[k]'(by simp [hdL]; omega) = dL[k]'(by rw [hdL]; exact hk) :=
      List.getElem_append_left (by rw [hdL]; exact hk)
    exact ((h1.trans h2).trans h3).trans h4.symm
  have hstep : ∀ q (hq : q < Γ.length),
      M.lab (Γ[q]'hq) = some (bdry[q]'(by omega)) ∧
      M.lab (M.t0 (Γ[q]'hq)) = some (bdry[(q + 1) % Γ.length]'(by rw [← hlenΓ]; exact Nat.mod_lt _ (by omega))) := by
    intro q hq
    by_cases hqA : q < nA
    · have hge : Γ[q]'hq = A[q]'(by omega) := by
        dsimp only [Γ]
        rw [List.getElem_append_left (by simp [hA_len, nA]; omega),
            List.getElem_append_left (by simp [hA_len, nA]; omega),
            List.getElem_append_left (by omega)]
      have hst := hA_step q (by omega)
      refine ⟨hge ▸ (hst.1.trans (congrArg some (hb_getA q hqA).symm)),
              hge ▸ (hst.2.trans (congrArg some ?_))⟩
      have hmod : (q + 1) % Γ.length = q + 1 := Nat.mod_eq_of_lt (by omega)
      simp only [hmod]
      by_cases hql : q + 1 < nA
      · exact (hb_getA (q + 1) hql).symm
      · have hqe : q + 1 = nA := by omega
        have h1 : bdry[q + 1]'(by omega) = bdry[nA + 0]'(by omega) := by simp only [hqe, Nat.add_zero]
        rw [h1, hb_getB 0 (by dsimp only [nB]; omega)]
        have hL : (aL ++ [b0])[q + 1]'(by simp [haL]; omega) = b0 := by
          rw [List.getElem_append_right (by omega)]; simp [haL, hqe]
        have hR : (bL ++ [c0])[0]'(by simp [hbL, nB]) = b0 := by simp [bL]
        exact hL.trans hR.symm
    · by_cases hqB : q < nA + nB
      · have hge : Γ[q]'hq = B[q - nA]'(by omega) := by
          dsimp only [Γ]
          rw [List.getElem_append_left (by simp [hA_len, hB_len, nA, nB]; omega),
              List.getElem_append_left (by simp [hA_len, hB_len, nA, nB]; omega),
              List.getElem_append_right (by omega)]
          congr 1; omega
        have hq_eq : bdry[q]'(by omega) = bdry[nA + (q - nA)]'(by omega) := by congr 1; omega
        have hst := hB_step (q - nA) (by omega)
        refine ⟨hge ▸ (hst.1.trans (congrArg some (hq_eq ▸ (hb_getB (q - nA) (by omega)).symm))),
                hge ▸ (hst.2.trans (congrArg some ?_))⟩
        have hmod : (q + 1) % Γ.length = q + 1 := Nat.mod_eq_of_lt (by omega)
        simp only [hmod]
        by_cases hql : q + 1 < nA + nB
        · have h1 : bdry[q + 1]'(by omega) = bdry[nA + (q - nA + 1)]'(by omega) := by congr 1; omega
          rw [h1, hb_getB (q - nA + 1) (by omega)]
        · have hqe : q - nA + 1 = nB := by omega
          have h1 : bdry[q + 1]'(by omega) = bdry[nA + nB + 0]'(by omega) := by congr 1; omega
          rw [h1, hb_getC 0 (by dsimp only [nC]; omega)]
          have hL : (bL ++ [c0])[q - nA + 1]'(by simp [hbL]; omega) = c0 := by
            rw [List.getElem_append_right (by omega)]; simp [hbL, hqe]
          have hR : (cL ++ [d0])[0]'(by simp [hcL, nC]) = c0 := by simp [cL]
          exact hL.trans hR.symm
      · by_cases hqC : q < nA + nB + nC
        · have hge : Γ[q]'hq = C[q - nA - nB]'(by omega) := by
            dsimp only [Γ]
            rw [List.getElem_append_left (by simp [hA_len, hB_len, hC_len, nA, nB, nC]; omega),
                List.getElem_append_right (by simp [hA_len, hB_len, nA, nB]; omega)]
            congr 1; simp only [List.length_append, hA_len, hB_len]; omega
          have hq_eq : bdry[q]'(by omega) = bdry[nA + nB + (q - nA - nB)]'(by omega) := by congr 1; omega
          have hst := hC_step (q - nA - nB) (by omega)
          refine ⟨hge ▸ (hst.1.trans (congrArg some (hq_eq ▸ (hb_getC (q - nA - nB) (by omega)).symm))),
                  hge ▸ (hst.2.trans (congrArg some ?_))⟩
          have hmod : (q + 1) % Γ.length = q + 1 := Nat.mod_eq_of_lt (by omega)
          simp only [hmod]
          by_cases hql : q + 1 < nA + nB + nC
          · have h1 : bdry[q + 1]'(by omega) = bdry[nA + nB + (q - nA - nB + 1)]'(by omega) := by congr 1; omega
            rw [h1, hb_getC (q - nA - nB + 1) (by omega)]
          · have hqe : q - nA - nB + 1 = nC := by omega
            have h1 : bdry[q + 1]'(by omega) = bdry[nA + nB + nC + 0]'(by omega) := by congr 1; omega
            rw [h1, hb_getD 0 (by dsimp only [nD]; omega)]
            have hL : (cL ++ [d0])[q - nA - nB + 1]'(by simp [hcL]; omega) = d0 := by
              rw [List.getElem_append_right (by omega)]; simp [hcL, hqe]
            have hR : (dL ++ [a0])[0]'(by simp [hdL, nD]) = d0 := by simp [dL]
            exact hL.trans hR.symm
        · have hge : Γ[q]'hq = D[q - nA - nB - nC]'(by omega) := by
            dsimp only [Γ]
            rw [List.getElem_append_right (by simp [hA_len, hB_len, hC_len, nA, nB, nC]; omega)]
            congr 1; simp only [List.length_append, hA_len, hB_len, hC_len]; omega
          have hqD_lt : q - nA - nB - nC < nD := by omega
          have hq_eq : bdry[q]'(by omega) = bdry[nA + nB + nC + (q - nA - nB - nC)]'(by omega) := by congr 1; omega
          have hst := hD_step (q - nA - nB - nC) (by omega)
          refine ⟨hge ▸ (hst.1.trans (congrArg some (hq_eq ▸ (hb_getD (q - nA - nB - nC) hqD_lt).symm))),
                  hge ▸ (hst.2.trans (congrArg some ?_))⟩
          by_cases hql : q + 1 < Γ.length
          · have hmod : (q + 1) % Γ.length = q + 1 := Nat.mod_eq_of_lt hql
            simp only [hmod]
            have h1 : bdry[q + 1]'(by omega) = bdry[nA + nB + nC + (q - nA - nB - nC + 1)]'(by omega) := by congr 1; omega
            rw [h1, hb_getD (q - nA - nB - nC + 1) (by omega)]
          · have hqe : q + 1 = Γ.length := by omega
            have hmod : (q + 1) % Γ.length = 0 := by rw [hqe, Nat.mod_self]
            simp only [hmod]
            have h1 : bdry[0]'(by omega) = a0 := by simp [bdry]
            have hqe' : q - nA - nB - nC + 1 = nD := by omega
            have hL : (dL ++ [a0])[q - nA - nB - nC + 1]'(by simp [hdL]; omega) = a0 := by
              rw [List.getElem_append_right (by omega)]; simp [hdL, hqe']
            exact hL.trans h1.symm
  have hcyc : M.IsCycle Γ := by
    refine cc_isCycle_of_distinct_verts hM.1 (by omega) ?_ ?_
    · intro i j hij hsv
      have hli := (hstep i.1 i.2).1
      have hlj := (hstep j.1 j.2).1
      have heq := hli.symm.trans ((hM.lab_eq_of_sameVertex hsv).trans hlj)
      rw [Option.some.injEq] at heq
      exact hij (Fin.ext ((hnd.getElem_inj_iff).mp heq))
    · intro i
      exact hM.2.2 _ _ _ (hstep i.1 i.2).2 (hstep ((i.1 + 1) % Γ.length) (Nat.mod_lt _ (by omega))).1
  have hmap : Γ.map M.lab = bdry.map some := by
    apply List.ext_getElem (by simp [hlenΓ])
    intro q hq1 _
    have hq : q < Γ.length := by simpa using hq1
    simp only [List.getElem_map]
    exact (hstep q hq).1
  exact ⟨hcyc, hmap, fun q => ⟨⟨by omega, (hstep q.1 q.2).1⟩, ⟨by rw [← hlenΓ]; exact Nat.mod_lt _ (by omega), (hstep q.1 q.2).2⟩⟩⟩

/-- Generic X-side cut-path builder for a column `col`: builds `P_side = pathSlice (D.pO col) 0 k_end`
up to `k_end = cc_firstNodeIdx_X`, traces it in `T.map`, and proves every interior node avoids
`S.sites` and `C 0`, and every chord lies on `onOuterSide Γ0`. -/
private lemma build_cutSide_X {S : Society} {R : Rendition} {T : TracedMap S R}
    (hS : S.IsValid) {hR : R.IsRendition S} (hCyl : R.IsCylindrical)
    {arcChoice : Fin R.cells.length → Bool}
    {s : ℕ} {hs : 0 < s} (hs2 : 2 ≤ s) {C : Fin s → Cycle} {hN : T.IsNest hR C}
    {P : Transaction} {X Y : List ℕ} {w : ℕ} (hw2 : 2 ≤ w)
    (hP : IsCrosscapWithSegments S P X Y)
    (D : CrosscapOrthTransData T hR arcChoice hs hN P X Y w) (col : Fin w) :
    let r0 : Fin s := ⟨0, hs⟩
    let Γ0 := T.fullTrace hR (hN.grounded r0) (hN.avoids_center r0)
    let k := cc_firstNodeIdx_X hS hCyl hw2 hP D col
    ∃ (hk_lo : D.xLo col r0 ≤ k) (hk_hi : k ≤ D.xHi col r0) (hk_lt : k < (D.pO col).verts.length)
      (P_s : Path) (Φ : List (Fin T.map.F)) (inL : List ℕ) (hΦ_len : Φ.length = inL.length + 1),
      let x0 := D.xs col
      let v0 := (D.pO col).verts[k]'hk_lt
      P_s = pathSlice (D.pO col) 0 k (Nat.zero_le _) hk_lt ∧
      R.map.IsNode v0 ∧
      ([x0] ++ inL ++ [v0]).Nodup ∧
      ([x0] ++ inL ++ [v0]).Sublist P_s.verts ∧
      (∀ v, v ∈ [x0] ++ inL ++ [v0] ↔ v ∈ P_s.verts ∧ R.map.IsNode v) ∧
      (∀ j (hj : j < Φ.length),
        T.map.lab (Φ[j]'hj) = some (([x0] ++ inL ++ [v0])[j]'(by simp; omega)) ∧
        T.map.lab (T.map.t0 (Φ[j]'hj)) = some (([x0] ++ inL ++ [v0])[j + 1]'(by simp; omega))) ∧
      (∀ c ∈ Φ, ∀ u : Fin T.map.F, T.map.SameEdge c u → T.onOuterSide Γ0 u) ∧
      (∀ c ∈ Φ, ∃ (i : Fin R.cells.length) (hi : i.1 ≠ R.center) (a b : ℕ),
        a ∈ R.cells[i].ports ∧ b ∈ R.cells[i].ports ∧ a ≠ b ∧
        c = (T.cellData i hi).chord a b ∧ ∃ e ∈ P_s.edges, e ∈ R.cells[i].edges) ∧
      (∀ j (hj : j < Φ.length),
        ∃ (i : Fin R.cells.length) (hi : i.1 ≠ R.center) (ka : ℕ) (hka_e : ka < P_s.edges.length) (hka_v : ka < P_s.verts.length),
          P_s.verts[ka]'hka_v = ([x0] ++ inL ++ [v0])[j]'(by simp; omega) ∧
          P_s.edges[ka]'hka_e ∈ R.cells[i].edges ∧
          ([x0] ++ inL ++ [v0])[j]'(by simp; omega) ∈ R.cells[i].ports ∧
          ([x0] ++ inL ++ [v0])[j + 1]'(by simp; omega) ∈ R.cells[i].ports ∧
          Φ[j]'hj = (T.cellData i hi).chord
            (([x0] ++ inL ++ [v0])[j]'(by simp; omega))
            (([x0] ++ inL ++ [v0])[j + 1]'(by simp; omega))) ∧
      (∀ v ∈ inL, v ∉ S.sites ∧ v ∉ (C r0).verts ∧
        ∃ (idx : ℕ) (hidx : idx < (D.pO col).verts.length),
          0 < idx ∧ idx < D.xLo col r0 ∧ (D.pO col).verts[idx]'hidx = v) := by
  classical
  intro r0 Γ0 k
  obtain ⟨hk_lo, hk_hi, ⟨hk_lt, hv_nd⟩, hk_min⟩ := cc_firstNodeIdx_X_spec hS hCyl hw2 hP D col
  have hsite_node : ∀ v ∈ S.sites, R.map.IsNode v := fun v hv => by
    obtain ⟨r, _, pos, _, _, hlab⟩ := T.outer_appears
    obtain ⟨idx, hidx, rfl⟩ := List.mem_iff_getElem.mp hv
    exact (T.isNode_iff _).mp ⟨T.map.faceStep^[pos ⟨idx, hidx⟩] r, hlab ⟨idx, hidx⟩⟩
  have hk_pos : 0 < k := by
    by_contra h0; have hk0 : k = 0 := by omega
    have hv0 : (D.pO col).verts[k]'hk_lt ∈ S.sites := by
      have hge : (D.pO col).verts[k]'hk_lt = (D.pO col).first := by
        rw [← path_verts_zero_nf (D.hpO_path col).1.1]; congr 1
      rw [hge, D.hpO_first col]; exact isSegmentList_subset hP.2.2.1 _ (D.xs_mem_X col)
    exact cc_site_not_CI0 (arcChoice := arcChoice) hCyl hs2 hN hv0
      (Or.inr ((D.hxy_mem_C col r0 k hk_lt).mpr (Or.inl ⟨hk_lo, hk_hi⟩)))
  let P_s := pathSlice (D.pO col) 0 k (Nat.zero_le _) hk_lt
  have hPs_p : P_s.IsPathIn S.graph {v | v < S.graph.n} {e | e < S.graph.m} :=
    pathSlice_isPathIn (D.hpO_path col).1 _ _
  have hPs_len : P_s.verts.length = k + 1 := by dsimp only [P_s]; rw [pathSlice_length]; omega
  have hPs_first : P_s.first = D.xs col := by
    rw [← path_verts_zero_nf hPs_p.1]; dsimp only [P_s]; rw [pathSlice_getElem]
    have h0 : 0 + 0 = 0 := rfl
    simp only [h0, path_verts_zero_nf (D.hpO_path col).1.1, D.hpO_first]
  have hPs_last : P_s.last = (D.pO col).verts[k]'hk_lt := by
    rw [← path_verts_last_nf hPs_p.1]; dsimp only [P_s]; rw [pathSlice_getElem]
    congr 1; rw [pathSlice_length]; omega
  obtain ⟨Φ, nds, hΦ_pos, hnds_len, hnds_nd, hnds_sub, hnds_hd, hnds_gl, hnds_iff, hΦ_step⟩ :=
    cc_tracePathInTracedMap T hR hCyl hPs_p (by omega)
      (hPs_first ▸ hsite_node _ (isSegmentList_subset hP.2.2.1 _ (D.xs_mem_X col)))
      (hPs_last ▸ hv_nd) (cc_prefixX_avoids_center hCyl D col hk_hi hk_lt)
  let inL := nds.tail.dropLast
  have hnds_eq : nds = [D.xs col] ++ inL ++ [(D.pO col).verts[k]'hk_lt] :=
    list_decomp_ends nds (by omega) (hPs_first ▸ hnds_hd) (hPs_last ▸ hnds_gl)
  have hΦ_len : Φ.length = inL.length + 1 := by
    have := congrArg List.length hnds_eq; simp at this; omega
  have hin_props : ∀ v ∈ inL, v ∉ S.sites ∧ v ∉ (C r0).verts ∧
      ∃ (idx : ℕ) (hidx : idx < (D.pO col).verts.length),
        0 < idx ∧ idx < D.xLo col r0 ∧ (D.pO col).verts[idx]'hidx = v := by
    intro v hv
    have hv_nds : v ∈ nds := by rw [hnds_eq]; simp [hv]
    have hne_x : v ≠ D.xs col := fun h => by
      rw [hnds_eq] at hnds_nd
      have h1 := (List.nodup_append.mp (List.nodup_append.mp hnds_nd).1).2.2
      exact h1 (D.xs col) (List.mem_singleton_self _) v hv h.symm
    have hne_v : v ≠ (D.pO col).verts[k]'hk_lt := fun h => by
      rw [hnds_eq] at hnds_nd
      exact (List.nodup_append.mp hnds_nd).2.2 v (List.mem_append_right _ hv) _ (List.mem_singleton_self _) h
    obtain ⟨hvP, hvnd⟩ := (hnds_iff v).mp hv_nds
    obtain ⟨idx, hidx, hgidx⟩ := List.mem_iff_getElem.mp hvP
    have hidx_le : idx ≤ k := by omega
    have hgidx' : (D.pO col).verts[idx]'(by omega) = v := by
      dsimp only [P_s] at hgidx; rw [pathSlice_getElem] at hgidx
      simpa only [Nat.zero_add] using hgidx
    have hidx0 : 0 < idx := Nat.pos_of_ne_zero fun h0 => hne_x (by
      have hge0 : (D.pO col).verts[idx]'(by omega) = (D.pO col).verts[0]'(by omega) := by congr 1
      rw [← hgidx', hge0, path_verts_zero_nf (D.hpO_path col).1.1, D.hpO_first])
    have hidx_lt_k : idx < k := lt_of_le_of_ne hidx_le fun h => hne_v (hgidx'.symm.trans (by congr 1))
    have hidx_lt_lo : idx < D.xLo col r0 := by
      by_contra hge; push_neg at hge
      exact hk_min idx (by omega) hge hidx_lt_k (hgidx'.symm ▸ hvnd)
    have hv_in : v ∈ (D.pO col).inner := by
      refine (Path.mem_inner_iff (D.hpO_path col).1.2.1 (D.hpO_path col).1.1 v).mpr
        ⟨hgidx' ▸ List.getElem_mem _, ?_, ?_⟩
      · intro h; rw [← path_verts_zero_nf (D.hpO_path col).1.1, ← hgidx'] at h
        have := ((D.hpO_path col).1.2.1.getElem_inj_iff).mp h; omega
      · intro h; rw [← path_verts_last_nf (D.hpO_path col).1.1, ← hgidx'] at h
        have := ((D.hpO_path col).1.2.1.getElem_inj_iff).mp h
        have := D.hxy_ord col r0; omega
    have hnotC0 : v ∉ (C r0).verts := fun hc => by
      rw [← hgidx'] at hc
      rcases (D.hxy_mem_C col r0 idx (by omega)).mp hc with h | h <;> (have := D.hxy_ord col r0; omega)
    exact ⟨(D.hpO_path col).2 v hv_in, hnotC0, idx, by omega, hidx0, hidx_lt_lo, hgidx'⟩
  have hΦ_out : ∀ c ∈ Φ, ∀ u : Fin T.map.F, T.map.SameEdge c u → T.onOuterSide Γ0 u := by
    intro c hc u hse
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hc
    have hlj : T.map.lab (Φ[j]'hj) = some (nds[j]'(by omega)) := (hΦ_step ⟨j, hj⟩).1
    have hpre : nds[j]'(by omega) ∉ (C r0).verts ∧ nds[j]'(by omega) ∈ (T.outerSubgraph arcChoice Γ0).verts := by
      by_cases hj0 : j = 0
      · subst hj0
        have heq : nds[0]'(by omega) = D.xs col := by simp [hnds_eq]
        rw [heq]
        refine ⟨fun h => cc_site_not_CI0 (arcChoice := arcChoice) hCyl hs2 hN (isSegmentList_subset hP.2.2.1 _ (D.xs_mem_X col)) (Or.inr h), ?_⟩
        rw [← D.hpO_first col, ← path_verts_zero_nf (D.hpO_path col).1.1]
        exact D.hxy_outer col r0 0 _ (Or.inl (Nat.zero_le _))
      · have hmem : nds[j]'(by omega) ∈ inL := by
          have h1 : nds[j]'(by omega) = ([D.xs col] ++ inL ++ [(D.pO col).verts[k]'hk_lt])[j]'(by simp; omega) := by
            simp only [hnds_eq]
          rw [h1, List.getElem_append_left (by simp; omega), List.getElem_append_right (by simp; omega)]
          exact List.getElem_mem _
        obtain ⟨_, hnotC0, idx, hidx, _, hidx_lo, hgidx⟩ := hin_props _ hmem
        exact ⟨hnotC0, hgidx ▸ D.hxy_outer col r0 idx hidx (Or.inl (le_of_lt hidx_lo))⟩
    have hnot_tn : nds[j]'(by omega) ∉ T.trackNodes Γ0 := fun ht =>
      hpre.1 (T.trackNodes_fullTrace_subset hR (hN.grounded r0) (hN.avoids_center r0) ht)
    have hcj_out : T.onOuterSide Γ0 (Φ[j]'hj) := by
      rcases T.two_sides_dichotomy (T.fullTrace_isCycle hR (hN.grounded r0) (hN.avoids_center r0))
          (hN.separates r0) (Φ[j]'hj) with hd | ho
      · exfalso
        have hI0 : nds[j]'(by omega) ∈ (T.innerSubgraph arcChoice Γ0).verts := Or.inr ⟨Φ[j]'hj, hlj, hd⟩
        have hpart := (T.inner_outer_partition hR hCyl arcChoice
            (T.fullTrace_isCycle hR (hN.grounded r0) (hN.avoids_center r0)) (hN.separates r0)).2.2.1
        have hmem_tn : nds[j]'(by omega) ∈ T.trackNodes Γ0 := by rw [← hpart]; exact ⟨hI0, hpre.2⟩
        exact hnot_tn hmem_tn
      · exact ho
    have hnot_onΓ0 : ¬ T.map.OnCycle Γ0 (Φ[j]'hj) := by
      rintro ⟨g, hg, hseg⟩
      have htn : nds[j]'(by omega) ∈ T.trackNodes Γ0 := by
        rcases (T.map.toMap.sameEdge_iff T.valid.1).mp hseg with h | h | h | h
        · exact ⟨g, hg, (congrArg T.map.lab h.symm).trans hlj⟩
        · obtain ⟨ig, hig, rfl⟩ := List.mem_iff_getElem.mp hg
          have hl2 := (T.fullTrace_labs hR (hN.grounded r0) (hN.avoids_center r0)).2 ⟨ig, hig⟩
          exact ⟨Γ0[(ig + 1) % Γ0.length]'(Nat.mod_lt _ (T.fullTrace_isCycle hR (hN.grounded r0) (hN.avoids_center r0)).1),
            List.getElem_mem _, hl2.symm.trans ((congrArg T.map.lab h.symm).trans hlj)⟩
        · exact ⟨g, hg, (T.valid.2.1 g).2.symm.trans ((congrArg T.map.lab h.symm).trans hlj)⟩
        · obtain ⟨ig, hig, rfl⟩ := List.mem_iff_getElem.mp hg
          have hl2 := (T.fullTrace_labs hR (hN.grounded r0) (hN.avoids_center r0)).2 ⟨ig, hig⟩
          rw [T.valid.1.t0_t2] at h
          exact ⟨Γ0[(ig + 1) % Γ0.length]'(Nat.mod_lt _ (T.fullTrace_isCycle hR (hN.grounded r0) (hN.avoids_center r0)).1),
            List.getElem_mem _, hl2.symm.trans ((T.valid.2.1 _).2.symm.trans ((congrArg T.map.lab h.symm).trans hlj))⟩
      exact hnot_tn htn
    rcases (T.map.toMap.sameEdge_iff T.valid.1).mp hse with rfl | rfl | rfl | rfl
    · exact hcj_out
    · exact Relation.EqvGen.trans _ _ _ (Relation.EqvGen.rel _ _ (Or.inl (Or.inl (T.valid.1.t0_t0 _).symm))) hcj_out
    · exact Relation.EqvGen.trans _ _ _ (Relation.EqvGen.symm _ _ (Relation.EqvGen.rel _ _ (Or.inr ⟨rfl, hnot_onΓ0⟩))) hcj_out
    · exact Relation.EqvGen.trans _ _ _
        (Relation.EqvGen.rel _ _ (Or.inl (Or.inl (T.valid.1.t0_t0 _).symm)))
        (Relation.EqvGen.trans _ _ _ (Relation.EqvGen.symm _ _ (Relation.EqvGen.rel _ _ (Or.inr ⟨rfl, hnot_onΓ0⟩))) hcj_out)
  refine ⟨hk_lo, hk_hi, hk_lt, P_s, Φ, inL, hΦ_len, rfl, hv_nd,
    hnds_eq ▸ hnds_nd, hnds_eq ▸ hnds_sub, hnds_eq ▸ hnds_iff, ?_, hΦ_out, ?_, ?_, hin_props⟩
  · intro j hj
    have hst := hΦ_step ⟨j, hj⟩
    simp only [Fin.getElem_fin] at hst
    exact ⟨hst.1.trans (by congr 1; simp only [hnds_eq]), hst.2.1.trans (by congr 1; simp only [hnds_eq])⟩
  · intro c hc
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hc
    obtain ⟨_, _, i, hi, _, he, ha, hb, hch⟩ := hΦ_step ⟨j, hj⟩
    exact ⟨i, hi, _, _, ha, hb, fun heq => by have := (hnds_nd.getElem_inj_iff).mp heq; omega, hch, he⟩
  · intro j hj
    obtain ⟨_, _, i, hi, ⟨ka, hka_e, hka_v, hgv, hge⟩, _, ha, hb, hch⟩ := hΦ_step ⟨j, hj⟩
    have ha' : nds[j]'(by omega) = ([D.xs col] ++ inL ++ [(D.pO col).verts[k]'hk_lt])[j]'(by simp; omega) := by
      simp only [hnds_eq]
    have hb' : nds[j + 1]'(by omega) = ([D.xs col] ++ inL ++ [(D.pO col).verts[k]'hk_lt])[j + 1]'(by simp; omega) := by
      simp only [hnds_eq]
    exact ⟨i, hi, ka, hka_e, hka_v, hgv.trans ha', hge, ha' ▸ ha, hb' ▸ hb, hch.trans (by rw [ha', hb'])⟩

/-- Generic Y-side cut-path builder for a column `col`: builds `P_side = (pathSlice (D.pO col) k_start (len-1)).reverse`
from `D.ys col` to `k_start = cc_lastNodeIdx_Y`, traces it in `T.map`, and proves interior & `onOuterSide Γ0`. -/
private lemma build_cutSide_Y {S : Society} {R : Rendition} {T : TracedMap S R}
    (hS : S.IsValid) {hR : R.IsRendition S} (hCyl : R.IsCylindrical)
    {arcChoice : Fin R.cells.length → Bool}
    {s : ℕ} {hs : 0 < s} (hs2 : 2 ≤ s) {C : Fin s → Cycle} {hN : T.IsNest hR C}
    {P : Transaction} {X Y : List ℕ} {w : ℕ} (hw2 : 2 ≤ w)
    (hP : IsCrosscapWithSegments S P X Y)
    (D : CrosscapOrthTransData T hR arcChoice hs hN P X Y w) (col : Fin w) :
    let r0 : Fin s := ⟨0, hs⟩
    let Γ0 := T.fullTrace hR (hN.grounded r0) (hN.avoids_center r0)
    let k := cc_lastNodeIdx_Y hS hCyl hw2 hP D col
    ∃ (hk_lo : D.yLo col r0 ≤ k) (hk_hi : k ≤ D.yHi col r0) (hk_lt : k < (D.pO col).verts.length)
      (P_s : Path) (Φ : List (Fin T.map.F)) (inL : List ℕ) (hΦ_len : Φ.length = inL.length + 1),
      let y0 := D.ys col
      let v0 := (D.pO col).verts[k]'hk_lt
      P_s = (pathSlice (D.pO col) k ((D.pO col).verts.length - 1) (Nat.le_sub_one_of_lt hk_lt)
        (Nat.sub_lt (Nat.lt_of_le_of_lt (Nat.zero_le _) hk_lt) Nat.zero_lt_one)).reverse ∧
      R.map.IsNode v0 ∧
      ([y0] ++ inL ++ [v0]).Nodup ∧
      ([y0] ++ inL ++ [v0]).Sublist P_s.verts ∧
      (∀ v, v ∈ [y0] ++ inL ++ [v0] ↔ v ∈ P_s.verts ∧ R.map.IsNode v) ∧
      (∀ j (hj : j < Φ.length),
        T.map.lab (Φ[j]'hj) = some (([y0] ++ inL ++ [v0])[j]'(by simp; omega)) ∧
        T.map.lab (T.map.t0 (Φ[j]'hj)) = some (([y0] ++ inL ++ [v0])[j + 1]'(by simp; omega))) ∧
      (∀ c ∈ Φ, ∀ u : Fin T.map.F, T.map.SameEdge c u → T.onOuterSide Γ0 u) ∧
      (∀ c ∈ Φ, ∃ (i : Fin R.cells.length) (hi : i.1 ≠ R.center) (a b : ℕ),
        a ∈ R.cells[i].ports ∧ b ∈ R.cells[i].ports ∧ a ≠ b ∧
        c = (T.cellData i hi).chord a b ∧ ∃ e ∈ P_s.edges, e ∈ R.cells[i].edges) ∧
      (∀ j (hj : j < Φ.length),
        ∃ (i : Fin R.cells.length) (hi : i.1 ≠ R.center) (ka : ℕ) (hka_e : ka < P_s.edges.length) (hka_v : ka < P_s.verts.length),
          P_s.verts[ka]'hka_v = ([y0] ++ inL ++ [v0])[j]'(by simp; omega) ∧
          P_s.edges[ka]'hka_e ∈ R.cells[i].edges ∧
          ([y0] ++ inL ++ [v0])[j]'(by simp; omega) ∈ R.cells[i].ports ∧
          ([y0] ++ inL ++ [v0])[j + 1]'(by simp; omega) ∈ R.cells[i].ports ∧
          Φ[j]'hj = (T.cellData i hi).chord
            (([y0] ++ inL ++ [v0])[j]'(by simp; omega))
            (([y0] ++ inL ++ [v0])[j + 1]'(by simp; omega))) ∧
      (∀ v ∈ inL, v ∉ S.sites ∧ v ∉ (C r0).verts ∧
        ∃ (idx : ℕ) (hidx : idx < (D.pO col).verts.length),
          D.yHi col r0 < idx ∧ idx < (D.pO col).verts.length - 1 ∧ (D.pO col).verts[idx]'hidx = v) := by
  classical
  intro r0 Γ0 k
  obtain ⟨hk_lo, hk_hi, ⟨hk_lt, hv_nd⟩, hk_max⟩ := cc_lastNodeIdx_Y_spec hS hCyl hw2 hP D col
  have hsite_node : ∀ v ∈ S.sites, R.map.IsNode v := fun v hv => by
    obtain ⟨r, _, pos, _, _, hlab⟩ := T.outer_appears
    obtain ⟨idx, hidx, rfl⟩ := List.mem_iff_getElem.mp hv
    exact (T.isNode_iff _).mp ⟨T.map.faceStep^[pos ⟨idx, hidx⟩] r, hlab ⟨idx, hidx⟩⟩
  have hk_lt_last : k < (D.pO col).verts.length - 1 := by
    by_contra hge; have hkeq : k = (D.pO col).verts.length - 1 := by omega
    have hvl : (D.pO col).verts[k]'hk_lt ∈ S.sites := by
      have hge' : (D.pO col).verts[k]'hk_lt = (D.pO col).last := by
        rw [← path_verts_last_nf (D.hpO_path col).1.1]; congr 1
      rw [hge', D.hpO_last col]; exact isSegmentList_subset hP.2.2.2.1 _ (D.ys_mem_Y col)
    exact cc_site_not_CI0 (arcChoice := arcChoice) hCyl hs2 hN hvl
      (Or.inr ((D.hxy_mem_C col r0 k hk_lt).mpr (Or.inr ⟨hk_lo, hk_hi⟩)))
  let P_raw := pathSlice (D.pO col) k ((D.pO col).verts.length - 1) (Nat.le_sub_one_of_lt hk_lt)
    (Nat.sub_lt (Nat.lt_of_le_of_lt (Nat.zero_le _) hk_lt) Nat.zero_lt_one)
  let P_s := P_raw.reverse
  have hPraw_p : P_raw.IsPathIn S.graph {v | v < S.graph.n} {e | e < S.graph.m} :=
    pathSlice_isPathIn (D.hpO_path col).1 _ _
  have hPs_p : P_s.IsPathIn S.graph {v | v < S.graph.n} {e | e < S.graph.m} :=
    Path.reverse_isPathIn hPraw_p
  have hPraw_len : P_raw.verts.length = (D.pO col).verts.length - k := by
    dsimp only [P_raw]; rw [pathSlice_length]; omega
  have hPs_len : P_s.verts.length = (D.pO col).verts.length - k := by
    simp only [P_s, Path.reverse, List.length_reverse, hPraw_len]
  have hPs_first : P_s.first = D.ys col := by
    dsimp only [P_s]; rw [Path.reverse_first hPraw_p.1, ← path_verts_last_nf hPraw_p.1]
    dsimp only [P_raw]; rw [pathSlice_getElem]
    have hidx : k + (P_raw.verts.length - 1) = (D.pO col).verts.length - 1 := by omega
    have hge : (D.pO col).verts[k + (P_raw.verts.length - 1)]'(by omega) =
        (D.pO col).verts[(D.pO col).verts.length - 1]'(by omega) := by congr 1
    exact hge.trans ((path_verts_last_nf (D.hpO_path col).1.1).trans (D.hpO_last col))
  have hPs_last : P_s.last = (D.pO col).verts[k]'hk_lt := by
    dsimp only [P_s]; rw [Path.reverse_last hPraw_p.1, ← path_verts_zero_nf hPraw_p.1]
    dsimp only [P_raw]; rw [pathSlice_getElem]; simp only [Nat.add_zero]
  obtain ⟨Φ, nds, hΦ_pos, hnds_len, hnds_nd, hnds_sub, hnds_hd, hnds_gl, hnds_iff, hΦ_step⟩ :=
    cc_tracePathInTracedMap T hR hCyl hPs_p (by omega)
      (hPs_first ▸ hsite_node _ (isSegmentList_subset hP.2.2.2.1 _ (D.ys_mem_Y col)))
      (hPs_last ▸ hv_nd) (cc_suffixY_avoids_center hCyl D col hk_lo hk_lt)
  let inL := nds.tail.dropLast
  have hnds_eq : nds = [D.ys col] ++ inL ++ [(D.pO col).verts[k]'hk_lt] :=
    list_decomp_ends nds (by omega) (hPs_first ▸ hnds_hd) (hPs_last ▸ hnds_gl)
  have hΦ_len : Φ.length = inL.length + 1 := by
    have := congrArg List.length hnds_eq; simp at this; omega
  have hin_props : ∀ v ∈ inL, v ∉ S.sites ∧ v ∉ (C r0).verts ∧
      ∃ (idx : ℕ) (hidx : idx < (D.pO col).verts.length),
        D.yHi col r0 < idx ∧ idx < (D.pO col).verts.length - 1 ∧ (D.pO col).verts[idx]'hidx = v := by
    intro v hv
    have hv_nds : v ∈ nds := by rw [hnds_eq]; simp [hv]
    have hne_y : v ≠ D.ys col := fun h => by
      rw [hnds_eq] at hnds_nd
      exact (List.nodup_append.mp (List.nodup_append.mp hnds_nd).1).2.2 _ (List.mem_singleton.mpr rfl) _ (h ▸ hv) rfl
    have hne_v : v ≠ (D.pO col).verts[k]'hk_lt := fun h => by
      rw [hnds_eq] at hnds_nd
      exact (List.nodup_append.mp hnds_nd).2.2 _ (List.mem_append_right _ (h ▸ hv)) _ (List.mem_singleton.mpr rfl) rfl
    obtain ⟨hvP, hvnd⟩ := (hnds_iff v).mp hv_nds
    have hvP' : v ∈ P_raw.verts := by simpa [P_s, Path.reverse] using hvP
    obtain ⟨j, hj, hgj⟩ := List.mem_iff_getElem.mp hvP'
    have hj_lt : j < (D.pO col).verts.length - k := by omega
    dsimp only [P_raw] at hgj; rw [pathSlice_getElem] at hgj
    let idx := k + j
    have hidx_lt : idx < (D.pO col).verts.length := by omega
    have hgidx' : (D.pO col).verts[idx]'hidx_lt = v := hgj
    have hidx_gt : k < idx := by
      by_contra hle; have hkeq : idx = k := by omega
      exact hne_v (hgidx'.symm.trans (by congr 1))
    have hidx_lt_l : idx < (D.pO col).verts.length - 1 := by
      by_contra hge; have hkeq : idx = (D.pO col).verts.length - 1 := by omega
      have hge' : (D.pO col).verts[idx]'hidx_lt = (D.pO col).verts[(D.pO col).verts.length - 1]'(by omega) := by congr 1
      exact hne_y (hgidx'.symm.trans (hge'.trans ((path_verts_last_nf (D.hpO_path col).1.1).trans (D.hpO_last col))))
    have hidx_gt_hi : D.yHi col r0 < idx := by
      by_contra hle; push_neg at hle
      exact hk_max idx hidx_lt hidx_gt hle (hgidx'.symm ▸ hvnd)
    have hv_in : v ∈ (D.pO col).inner := by
      refine (Path.mem_inner_iff (D.hpO_path col).1.2.1 (D.hpO_path col).1.1 v).mpr
        ⟨hgidx' ▸ List.getElem_mem _, ?_, ?_⟩
      · intro h; rw [← path_verts_zero_nf (D.hpO_path col).1.1, ← hgidx'] at h
        have := ((D.hpO_path col).1.2.1.getElem_inj_iff).mp h
        have := D.hxy_ord col r0; omega
      · intro h; rw [← path_verts_last_nf (D.hpO_path col).1.1, ← hgidx'] at h
        have := ((D.hpO_path col).1.2.1.getElem_inj_iff).mp h; omega
    have hnotC0 : v ∉ (C r0).verts := fun hc => by
      rw [← hgidx'] at hc
      rcases (D.hxy_mem_C col r0 idx hidx_lt).mp hc with h | h <;> (have := D.hxy_ord col r0; omega)
    exact ⟨(D.hpO_path col).2 v hv_in, hnotC0, idx, hidx_lt, hidx_gt_hi, hidx_lt_l, hgidx'⟩
  have hΦ_out : ∀ c ∈ Φ, ∀ u : Fin T.map.F, T.map.SameEdge c u → T.onOuterSide Γ0 u := by
    intro c hc u hse
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hc
    have hlj : T.map.lab (Φ[j]'hj) = some (nds[j]'(by omega)) := (hΦ_step ⟨j, hj⟩).1
    have hpre : nds[j]'(by omega) ∉ (C r0).verts ∧ nds[j]'(by omega) ∈ (T.outerSubgraph arcChoice Γ0).verts := by
      by_cases hj0 : j = 0
      · subst hj0
        have heq : nds[0]'(by omega) = D.ys col := by simp [hnds_eq]
        rw [heq]
        refine ⟨fun h => cc_site_not_CI0 (arcChoice := arcChoice) hCyl hs2 hN (isSegmentList_subset hP.2.2.2.1 _ (D.ys_mem_Y col)) (Or.inr h), ?_⟩
        rw [← D.hpO_last col, ← path_verts_last_nf (D.hpO_path col).1.1]
        exact D.hxy_outer col r0 _ _ (Or.inr (by have := D.hxy_ord col r0; omega))
      · have hmem : nds[j]'(by omega) ∈ inL := by
          have h1 : nds[j]'(by omega) = ([D.ys col] ++ inL ++ [(D.pO col).verts[k]'hk_lt])[j]'(by simp; omega) := by
            simp only [hnds_eq]
          rw [h1, List.getElem_append_left (by simp; omega), List.getElem_append_right (by simp; omega)]
          exact List.getElem_mem _
        obtain ⟨_, hnotC0, idx, hidx, hidx_hi, _, hgidx⟩ := hin_props _ hmem
        exact ⟨hnotC0, hgidx ▸ D.hxy_outer col r0 idx hidx (Or.inr (le_of_lt hidx_hi))⟩
    have hnot_tn : nds[j]'(by omega) ∉ T.trackNodes Γ0 := fun ht =>
      hpre.1 (T.trackNodes_fullTrace_subset hR (hN.grounded r0) (hN.avoids_center r0) ht)
    have hcj_out : T.onOuterSide Γ0 (Φ[j]'hj) := by
      rcases T.two_sides_dichotomy (T.fullTrace_isCycle hR (hN.grounded r0) (hN.avoids_center r0))
          (hN.separates r0) (Φ[j]'hj) with hd | ho
      · exfalso
        have hI0 : nds[j]'(by omega) ∈ (T.innerSubgraph arcChoice Γ0).verts := Or.inr ⟨Φ[j]'hj, hlj, hd⟩
        have hpart := (T.inner_outer_partition hR hCyl arcChoice
            (T.fullTrace_isCycle hR (hN.grounded r0) (hN.avoids_center r0)) (hN.separates r0)).2.2.1
        have hmem_tn : nds[j]'(by omega) ∈ T.trackNodes Γ0 := by rw [← hpart]; exact ⟨hI0, hpre.2⟩
        exact hnot_tn hmem_tn
      · exact ho
    have hnot_onΓ0 : ¬ T.map.OnCycle Γ0 (Φ[j]'hj) := by
      rintro ⟨g, hg, hseg⟩
      have htn : nds[j]'(by omega) ∈ T.trackNodes Γ0 := by
        rcases (T.map.toMap.sameEdge_iff T.valid.1).mp hseg with h | h | h | h
        · exact ⟨g, hg, (congrArg T.map.lab h.symm).trans hlj⟩
        · obtain ⟨ig, hig, rfl⟩ := List.mem_iff_getElem.mp hg
          have hl2 := (T.fullTrace_labs hR (hN.grounded r0) (hN.avoids_center r0)).2 ⟨ig, hig⟩
          exact ⟨Γ0[(ig + 1) % Γ0.length]'(Nat.mod_lt _ (T.fullTrace_isCycle hR (hN.grounded r0) (hN.avoids_center r0)).1),
            List.getElem_mem _, hl2.symm.trans ((congrArg T.map.lab h.symm).trans hlj)⟩
        · exact ⟨g, hg, (T.valid.2.1 g).2.symm.trans ((congrArg T.map.lab h.symm).trans hlj)⟩
        · obtain ⟨ig, hig, rfl⟩ := List.mem_iff_getElem.mp hg
          have hl2 := (T.fullTrace_labs hR (hN.grounded r0) (hN.avoids_center r0)).2 ⟨ig, hig⟩
          rw [T.valid.1.t0_t2] at h
          exact ⟨Γ0[(ig + 1) % Γ0.length]'(Nat.mod_lt _ (T.fullTrace_isCycle hR (hN.grounded r0) (hN.avoids_center r0)).1),
            List.getElem_mem _, hl2.symm.trans ((T.valid.2.1 _).2.symm.trans ((congrArg T.map.lab h.symm).trans hlj))⟩
      exact hnot_tn htn
    rcases (T.map.toMap.sameEdge_iff T.valid.1).mp hse with rfl | rfl | rfl | rfl
    · exact hcj_out
    · exact Relation.EqvGen.trans _ _ _ (Relation.EqvGen.rel _ _ (Or.inl (Or.inl (T.valid.1.t0_t0 _).symm))) hcj_out
    · exact Relation.EqvGen.trans _ _ _ (Relation.EqvGen.symm _ _ (Relation.EqvGen.rel _ _ (Or.inr ⟨rfl, hnot_onΓ0⟩))) hcj_out
    · exact Relation.EqvGen.trans _ _ _
        (Relation.EqvGen.rel _ _ (Or.inl (Or.inl (T.valid.1.t0_t0 _).symm)))
        (Relation.EqvGen.trans _ _ _ (Relation.EqvGen.symm _ _ (Relation.EqvGen.rel _ _ (Or.inr ⟨rfl, hnot_onΓ0⟩))) hcj_out)
  refine ⟨hk_lo, hk_hi, hk_lt, P_s, Φ, inL, hΦ_len, rfl, hv_nd,
    hnds_eq ▸ hnds_nd, hnds_eq ▸ hnds_sub, hnds_eq ▸ hnds_iff, ?_, hΦ_out, ?_, ?_, hin_props⟩
  · intro j hj
    have hst := hΦ_step ⟨j, hj⟩
    simp only [Fin.getElem_fin] at hst
    exact ⟨hst.1.trans (by congr 1; simp only [hnds_eq]), hst.2.1.trans (by congr 1; simp only [hnds_eq])⟩
  · intro c hc
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hc
    obtain ⟨_, _, i, hi, _, he, ha, hb, hch⟩ := hΦ_step ⟨j, hj⟩
    exact ⟨i, hi, _, _, ha, hb, fun heq => by have := (hnds_nd.getElem_inj_iff).mp heq; omega, hch, he⟩
  · intro j hj
    obtain ⟨_, _, i, hi, ⟨ka, hka_e, hka_v, hgv, hge⟩, _, ha, hb, hch⟩ := hΦ_step ⟨j, hj⟩
    have ha' : nds[j]'(by omega) = ([D.ys col] ++ inL ++ [(D.pO col).verts[k]'hk_lt])[j]'(by simp; omega) := by
      simp only [hnds_eq]
    have hb' : nds[j + 1]'(by omega) = ([D.ys col] ++ inL ++ [(D.pO col).verts[k]'hk_lt])[j + 1]'(by simp; omega) := by
      simp only [hnds_eq]
    exact ⟨i, hi, ka, hka_e, hka_v, hgv.trans ha', hge, ha' ▸ ha, hb' ▸ hb, hch.trans (by rw [ha', hb'])⟩

/-- Extract `G0_X` (`vXL → vXR`) and `G0_Y` (`vYR → vYL`) along `Γ0` from the 4 cut corners. -/
private lemma build_G0_arcs {S : Society} {R : Rendition} {T : TracedMap S R}
    {hR : R.IsRendition S} {arcChoice : Fin R.cells.length → Bool}
    {s : ℕ} {hs : 0 < s} {C : Fin s → Cycle} {hN : T.IsNest hR C}
    {P : Transaction} {X Y : List ℕ} {w : ℕ}
    (D : CrosscapOrthTransData T hR arcChoice hs hN P X Y w)
    {colCutL colCutR : Fin w} (hCL_lt_CR : colCutL < colCutR)
    {kXL kXR kYL kYR : ℕ}
    (hkXL_lo : D.xLo colCutL ⟨0, hs⟩ ≤ kXL) (hkXL_hi : kXL ≤ D.xHi colCutL ⟨0, hs⟩)
    (hkXL_lt : kXL < (D.pO colCutL).verts.length) (hvXL_nd : R.map.IsNode ((D.pO colCutL).verts[kXL]'hkXL_lt))
    (hkXR_lo : D.xLo colCutR ⟨0, hs⟩ ≤ kXR) (hkXR_hi : kXR ≤ D.xHi colCutR ⟨0, hs⟩)
    (hkXR_lt : kXR < (D.pO colCutR).verts.length) (hvXR_nd : R.map.IsNode ((D.pO colCutR).verts[kXR]'hkXR_lt))
    (hkYL_lo : D.yLo colCutL ⟨0, hs⟩ ≤ kYL) (hkYL_hi : kYL ≤ D.yHi colCutL ⟨0, hs⟩)
    (hkYL_lt : kYL < (D.pO colCutL).verts.length) (hvYL_nd : R.map.IsNode ((D.pO colCutL).verts[kYL]'hkYL_lt))
    (hkYR_lo : D.yLo colCutR ⟨0, hs⟩ ≤ kYR) (hkYR_hi : kYR ≤ D.yHi colCutR ⟨0, hs⟩)
    (hkYR_lt : kYR < (D.pO colCutR).verts.length) (hvYR_nd : R.map.IsNode ((D.pO colCutR).verts[kYR]'hkYR_lt)) :
    let r0 : Fin s := ⟨0, hs⟩
    let Γ0 := T.fullTrace hR (hN.grounded r0) (hN.avoids_center r0)
    let ov0 := (D.ringCyc r0).verts.rotate (D.rot r0)
    let vXL := (D.pO colCutL).verts[kXL]'hkXL_lt
    let vXR := (D.pO colCutR).verts[kXR]'hkXR_lt
    let vYL := (D.pO colCutL).verts[kYL]'hkYL_lt
    let vYR := (D.pO colCutR).verts[kYR]'hkYR_lt
    ∃ (G0_X G0_Y : List (Fin T.map.F)) (inG0X inG0Y : List ℕ)
      (hG0X_len : G0_X.length = inG0X.length + 1) (hG0Y_len : G0_Y.length = inG0Y.length + 1),
      ([vXL] ++ inG0X ++ [vXR]).Nodup ∧ ([vYR] ++ inG0Y ++ [vYL]).Nodup ∧
      (∀ v ∈ [vXL] ++ inG0X ++ [vXR], v ∉ [vYR] ++ inG0Y ++ [vYL]) ∧
      (∀ c ∈ G0_X, T.map.OnCycle Γ0 c) ∧ (∀ c ∈ G0_Y, T.map.OnCycle Γ0 c) ∧
      (∀ j (hj : j < G0_X.length),
        T.map.lab (G0_X[j]'hj) = some (([vXL] ++ inG0X ++ [vXR])[j]'(by simp; omega)) ∧
        T.map.lab (T.map.t0 (G0_X[j]'hj)) = some (([vXL] ++ inG0X ++ [vXR])[j + 1]'(by simp; omega))) ∧
      (∀ j (hj : j < G0_Y.length),
        T.map.lab (G0_Y[j]'hj) = some (([vYR] ++ inG0Y ++ [vYL])[j]'(by simp; omega)) ∧
        T.map.lab (T.map.t0 (G0_Y[j]'hj)) = some (([vYR] ++ inG0Y ++ [vYL])[j + 1]'(by simp; omega))) ∧
      (∀ v, v ∈ [vXL] ++ inG0X ++ [vXR] ↔
        ∃ (t : ℕ) (ht : t < ov0.length), ov0.idxOf vXL ≤ t ∧ t ≤ ov0.idxOf vXR ∧ ov0[t]'ht = v ∧ R.map.IsNode v) ∧
      (∀ v, v ∈ [vYR] ++ inG0Y ++ [vYL] ↔
        ∃ (t : ℕ) (ht : t < ov0.length), ov0.idxOf vYL ≤ t ∧ t ≤ ov0.idxOf vYR ∧ ov0[t]'ht = v ∧ R.map.IsNode v) := by
  intro r0 Γ0 ov0 vXL vXR vYL vYR
  have hov0_nd : ov0.Nodup := List.nodup_rotate.mpr (D.hringCyc_isCycle r0).2.2.1
  obtain ⟨ov0_nds, Γ0_al, hΓ0al_len, hov0_nds_sub, hov0_nds_nd, hov0_nds_iff, hΓ0al_on, hΓ0al_step⟩ :=
    align_Γ0_to_ov0 D
  obtain ⟨tXL, htXL1, htXL2, htXL_lt, hgXL⟩ := (D.hc_mem_X r0 colCutL vXL).mp ⟨kXL, hkXL_lo, hkXL_hi, hkXL_lt, rfl⟩
  obtain ⟨tXR, htXR1, htXR2, htXR_lt, hgXR⟩ := (D.hc_mem_X r0 colCutR vXR).mp ⟨kXR, hkXR_lo, hkXR_hi, hkXR_lt, rfl⟩
  obtain ⟨tYL, htYL1, htYL2, htYL_lt, hgYL⟩ := (D.hc_mem_Y r0 colCutL vYL).mp ⟨kYL, hkYL_lo, hkYL_hi, hkYL_lt, rfl⟩
  obtain ⟨tYR, htYR1, htYR2, htYR_lt, hgYR⟩ := (D.hc_mem_Y r0 colCutR vYR).mp ⟨kYR, hkYR_lo, hkYR_hi, hkYR_lt, rfl⟩
  have htXL_idx : ov0.idxOf vXL = tXL := by rw [← hgXL]; exact List.Nodup.idxOf_getElem hov0_nd tXL htXL_lt
  have htXR_idx : ov0.idxOf vXR = tXR := by rw [← hgXR]; exact List.Nodup.idxOf_getElem hov0_nd tXR htXR_lt
  have htYL_idx : ov0.idxOf vYL = tYL := by rw [← hgYL]; exact List.Nodup.idxOf_getElem hov0_nd tYL htYL_lt
  have htYR_idx : ov0.idxOf vYR = tYR := by rw [← hgYR]; exact List.Nodup.idxOf_getElem hov0_nd tYR htYR_lt
  have ht_ord : tXL < tXR ∧ tXR < tYL ∧ tYL < tYR := by
    have h1 := D.hc_strict r0 (show (⟨colCutL.1, by omega⟩ : Fin (2 * w)) < ⟨colCutR.1, by omega⟩ from Fin.mk_lt_mk.mpr hCL_lt_CR)
    have h2 := D.hc_strict r0 (show (⟨colCutR.1, by omega⟩ : Fin (2 * w)) < ⟨w + colCutL.1, by omega⟩ from Fin.mk_lt_mk.mpr (by omega))
    have h3 := D.hc_strict r0 (show (⟨w + colCutL.1, by omega⟩ : Fin (2 * w)) < ⟨w + colCutR.1, by omega⟩ from Fin.mk_lt_mk.mpr (by omega))
    omega
  have hvXL_mem : vXL ∈ ov0_nds := (hov0_nds_iff vXL).mpr ⟨hgXL ▸ List.getElem_mem htXL_lt, hvXL_nd⟩
  have hvXR_mem : vXR ∈ ov0_nds := (hov0_nds_iff vXR).mpr ⟨hgXR ▸ List.getElem_mem htXR_lt, hvXR_nd⟩
  have hvYL_mem : vYL ∈ ov0_nds := (hov0_nds_iff vYL).mpr ⟨hgYL ▸ List.getElem_mem htYL_lt, hvYL_nd⟩
  have hvYR_mem : vYR ∈ ov0_nds := (hov0_nds_iff vYR).mpr ⟨hgYR ▸ List.getElem_mem htYR_lt, hvYR_nd⟩
  let iXL := ov0_nds.idxOf vXL; let iXR := ov0_nds.idxOf vXR
  let iYL := ov0_nds.idxOf vYL; let iYR := ov0_nds.idxOf vYR
  have hiXL_lt : iXL < ov0_nds.length := List.idxOf_lt_length_iff.mpr hvXL_mem
  have hiXR_lt : iXR < ov0_nds.length := List.idxOf_lt_length_iff.mpr hvXR_mem
  have hiYL_lt : iYL < ov0_nds.length := List.idxOf_lt_length_iff.mpr hvYL_mem
  have hiYR_lt : iYR < ov0_nds.length := List.idxOf_lt_length_iff.mpr hvYR_mem
  have hgiXL : ov0_nds[iXL]'hiXL_lt = vXL := List.getElem_idxOf hiXL_lt
  have hgiXR : ov0_nds[iXR]'hiXR_lt = vXR := List.getElem_idxOf hiXR_lt
  have hgiYL : ov0_nds[iYL]'hiYL_lt = vYL := List.getElem_idxOf hiYL_lt
  have hgiYR : ov0_nds[iYR]'hiYR_lt = vYR := List.getElem_idxOf hiYR_lt
  have hsub_idx_mono : ∀ a b : ℕ, (ha : a < ov0_nds.length) → (hb : b < ov0_nds.length) →
      (a < b ↔ ov0.idxOf (ov0_nds[a]'ha) < ov0.idxOf (ov0_nds[b]'hb)) := by
    intro a b ha hb
    constructor
    · intro hab; exact sublist_idxOf_lt hov0_nds_sub hov0_nd ha hb hab
    · intro hlt
      by_contra hge
      rcases lt_or_eq_of_le (Nat.le_of_not_lt hge) with hba | rfl
      · exact lt_asymm hlt (sublist_idxOf_lt hov0_nds_sub hov0_nd hb ha hba)
      · exact lt_irrefl _ hlt
  have hi_ord : iXL < iXR ∧ iXR < iYL ∧ iYL < iYR := by
    refine ⟨(hsub_idx_mono iXL iXR hiXL_lt hiXR_lt).mpr ?_,
      (hsub_idx_mono iXR iYL hiXR_lt hiYL_lt).mpr ?_,
      (hsub_idx_mono iYL iYR hiYL_lt hiYR_lt).mpr ?_⟩
    · rw [hgiXL, hgiXR, htXL_idx, htXR_idx]; exact ht_ord.1
    · rw [hgiXR, hgiYL, htXR_idx, htYL_idx]; exact ht_ord.2.1
    · rw [hgiYL, hgiYR, htYL_idx, htYR_idx]; exact ht_ord.2.2
  obtain ⟨G0_X, inG0X, hG0X_len, hinG0X_len, hG0X_st, hG0X_mem, hG0X_sub, hG0X_iff0⟩ :=
    extract_cycle_arc_flags hΓ0al_len (fun k hk => by
      have h := hΓ0al_step k hk
      exact ⟨h.1, by simpa only [hΓ0al_len] using h.2⟩) hi_ord.1 hiXR_lt
  obtain ⟨G0_Y_fwd, inG0Y_fwd, hG0Yf_len, hinG0Yf_len, hG0Yf_st, hG0Yf_mem, hG0Yf_sub, hG0Yf_iff0⟩ :=
    extract_cycle_arc_flags hΓ0al_len (fun k hk => by
      have h := hΓ0al_step k hk
      exact ⟨h.1, by simpa only [hΓ0al_len] using h.2⟩) hi_ord.2.2 hiYR_lt
  let G0_Y := G0_Y_fwd.reverse.map T.map.t0
  let inG0Y := inG0Y_fwd.reverse
  have hG0X_iff : ∀ v, v ∈ [vXL] ++ inG0X ++ [vXR] ↔
      ∃ (t : ℕ) (ht : t < ov0.length), ov0.idxOf vXL ≤ t ∧ t ≤ ov0.idxOf vXR ∧ ov0[t]'ht = v ∧ R.map.IsNode v := by
    intro v; rw [← hgiXL, ← hgiXR, hG0X_iff0 v]; constructor
    · rintro ⟨q, hq, hq1, hq2, rfl⟩
      obtain ⟨hvm, hvnd⟩ := (hov0_nds_iff _).mp (List.getElem_mem hq)
      refine ⟨ov0.idxOf (ov0_nds[q]'hq), List.idxOf_lt_length_iff.mpr hvm, ?_, ?_, List.getElem_idxOf _, hvnd⟩
      · rcases lt_or_eq_of_le hq1 with hlt | rfl
        · exact le_of_lt ((hsub_idx_mono iXL q hiXL_lt hq).mp hlt)
        · exact le_rfl
      · rcases lt_or_eq_of_le hq2 with hlt | rfl
        · exact le_of_lt ((hsub_idx_mono q iXR hq hiXR_lt).mp hlt)
        · exact le_rfl
    · rintro ⟨t, ht, ht1, ht2, rfl, hnd⟩
      have hvm : ov0[t]'ht ∈ ov0_nds := (hov0_nds_iff _).mpr ⟨List.getElem_mem ht, hnd⟩
      let q := ov0_nds.idxOf (ov0[t]'ht)
      have hq : q < ov0_nds.length := List.idxOf_lt_length_iff.mpr hvm
      have hgq : ov0_nds[q]'hq = ov0[t]'ht := List.getElem_idxOf hq
      have hidx_q : ov0.idxOf (ov0_nds[q]'hq) = t := by rw [hgq]; exact List.Nodup.idxOf_getElem hov0_nd t ht
      refine ⟨q, hq, ?_, ?_, hgq⟩
      · by_contra hlt; push_neg at hlt
        have := (hsub_idx_mono q iXL hq hiXL_lt).mp hlt; rw [hidx_q] at this; omega
      · by_contra hlt; push_neg at hlt
        have := (hsub_idx_mono iXR q hiXR_lt hq).mp hlt; rw [hidx_q] at this; omega
  have hG0Y_iff : ∀ v, v ∈ [vYR] ++ inG0Y ++ [vYL] ↔
      ∃ (t : ℕ) (ht : t < ov0.length), ov0.idxOf vYL ≤ t ∧ t ≤ ov0.idxOf vYR ∧ ov0[t]'ht = v ∧ R.map.IsNode v := by
    intro v
    have hrev_mem : v ∈ [vYR] ++ inG0Y ++ [vYL] ↔ v ∈ [vYL] ++ inG0Y_fwd ++ [vYR] := by
      have heq : ([vYL] ++ inG0Y_fwd ++ [vYR]).reverse = [vYR] ++ inG0Y ++ [vYL] := by simp [inG0Y, List.append_assoc]
      rw [← heq, List.mem_reverse]
    rw [hrev_mem, ← hgiYL, ← hgiYR, hG0Yf_iff0 v]; constructor
    · rintro ⟨q, hq, hq1, hq2, rfl⟩
      obtain ⟨hvm, hvnd⟩ := (hov0_nds_iff _).mp (List.getElem_mem hq)
      refine ⟨ov0.idxOf (ov0_nds[q]'hq), List.idxOf_lt_length_iff.mpr hvm, ?_, ?_, List.getElem_idxOf _, hvnd⟩
      · rcases lt_or_eq_of_le hq1 with hlt | rfl
        · exact le_of_lt ((hsub_idx_mono iYL q hiYL_lt hq).mp hlt)
        · exact le_rfl
      · rcases lt_or_eq_of_le hq2 with hlt | rfl
        · exact le_of_lt ((hsub_idx_mono q iYR hq hiYR_lt).mp hlt)
        · exact le_rfl
    · rintro ⟨t, ht, ht1, ht2, rfl, hnd⟩
      have hvm : ov0[t]'ht ∈ ov0_nds := (hov0_nds_iff _).mpr ⟨List.getElem_mem ht, hnd⟩
      let q := ov0_nds.idxOf (ov0[t]'ht)
      have hq : q < ov0_nds.length := List.idxOf_lt_length_iff.mpr hvm
      have hgq : ov0_nds[q]'hq = ov0[t]'ht := List.getElem_idxOf hq
      have hidx_q : ov0.idxOf (ov0_nds[q]'hq) = t := by rw [hgq]; exact List.Nodup.idxOf_getElem hov0_nd t ht
      refine ⟨q, hq, ?_, ?_, hgq⟩
      · by_contra hlt; push_neg at hlt
        have := (hsub_idx_mono q iYL hq hiYL_lt).mp hlt; rw [hidx_q] at this; omega
      · by_contra hlt; push_neg at hlt
        have := (hsub_idx_mono iYR q hiYR_lt hq).mp hlt; rw [hidx_q] at this; omega
  have hG0X_nd : ([vXL] ++ inG0X ++ [vXR]).Nodup := by
    rw [← hgiXL, ← hgiXR]; exact hov0_nds_nd.sublist hG0X_sub
  have hG0Y_nd : ([vYR] ++ inG0Y ++ [vYL]).Nodup := by
    have heq : [vYR] ++ inG0Y ++ [vYL] = ([vYL] ++ inG0Y_fwd ++ [vYR]).reverse := by simp [inG0Y, List.append_assoc]
    rw [heq, ← hgiYL, ← hgiYR]; exact List.nodup_reverse.mpr (hov0_nds_nd.sublist hG0Yf_sub)
  have hG0_disj : ∀ v ∈ [vXL] ++ inG0X ++ [vXR], v ∉ [vYR] ++ inG0Y ++ [vYL] := fun v h1 h2 => by
    obtain ⟨t1, ht1, _, h1hi, hgv1, _⟩ := (hG0X_iff v).mp h1
    obtain ⟨t2, ht2, h2lo, _, hgv2, _⟩ := (hG0Y_iff v).mp h2
    have heq : t1 = t2 := (hov0_nd.getElem_inj_iff).mp (hgv1.trans hgv2.symm)
    rw [htXR_idx] at h1hi; rw [htYL_idx] at h2lo; omega
  refine ⟨G0_X, G0_Y, inG0X, inG0Y, by omega, by simp [G0_Y, inG0Y]; omega, hG0X_nd, hG0Y_nd, hG0_disj,
    fun c hc => hΓ0al_on c (hG0X_mem c hc), fun c hc => by
      obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hc
      obtain ⟨g0, hg0, hse⟩ := hΓ0al_on g (hG0Yf_mem g (List.mem_reverse.mp hg))
      exact ⟨g0, hg0, hse.trans (T.map.toMap.sameEdge_t0 g)⟩,
    fun j hj => by simpa only [hgiXL, hgiXR] using hG0X_st j hj, ?_, hG0X_iff, hG0Y_iff⟩
  intro j hj
  have hj' : j < G0_Y_fwd.length := by simpa [G0_Y] using hj
  have hrev_eq : ([vYL] ++ inG0Y_fwd ++ [vYR]).reverse = [vYR] ++ inG0Y ++ [vYL] := by simp [inG0Y, List.append_assoc]
  have hlen_f : ([vYL] ++ inG0Y_fwd ++ [vYR]).length = G0_Y_fwd.length + 1 := by simp; omega
  simp only [G0_Y, List.getElem_map, List.getElem_reverse, T.valid.1.t0_t0]
  have hst := hG0Yf_st (G0_Y_fwd.length - 1 - j) (by omega)
  rw [hgiYL, hgiYR] at hst
  constructor
  · rw [hst.2]; congr 1
    have h1 := List.getElem_reverse (l := [vYL] ++ inG0Y_fwd ++ [vYR]) (i := j) (by rw [List.length_reverse, hlen_f]; omega)
    simp only [hrev_eq] at h1
    rw [h1]; congr 1; omega
  · rw [hst.1]; congr 1
    have h1 := List.getElem_reverse (l := [vYL] ++ inG0Y_fwd ++ [vYR]) (i := j + 1) (by rw [List.length_reverse, hlen_f]; omega)
    simp only [hrev_eq] at h1
    rw [h1]; congr 1; omega

/-- Boundary cycle-augmented sphere `NodeMap` extending `T.map` with a simple `S.sites`-labeled face
`r_rim`. -/
public structure RimMapData {S : Society} {R : Rendition} (T : TracedMap S R) where
  M_rim : NodeMap
  embR : Fin T.map.F → Fin M_rim.F
  r_rim : Fin M_rim.F
  hMr_val : M_rim.IsValid
  hMr_chi : M_rim.eulerChar = 2
  hMr_node : ∀ u, M_rim.IsNode u ↔ T.map.IsNode u
  hMr_lab : ∀ z, M_rim.lab (embR z) = T.map.lab z
  hMr_t0 : ∀ z, M_rim.t0 (embR z) = embR (T.map.t0 z)
  hMr_t2 : ∀ z, M_rim.t2 (embR z) = embR (T.map.t2 z)
  hMr_sv : ∀ z₁ z₂, M_rim.SameVertex (embR z₁) (embR z₂) ↔ T.map.SameVertex z₁ z₂
  hMr_se : ∀ z₁ z₂, M_rim.SameEdge (embR z₁) (embR z₂) ↔ T.map.SameEdge z₁ z₂
  hMr_unt : ∀ z, ¬ T.map.SameFace T.outerFlag z →
    M_rim.faceStep (embR z) = embR (T.map.faceStep z) ∧
    M_rim.faceLength (embR z) = T.map.faceLength z ∧
    (∀ w, M_rim.SameFace (embR z) (embR w) ↔ T.map.SameFace z w) ∧
    (∀ ps, T.map.AppearsAround z ps → M_rim.AppearsAround (embR z) ps)
  hfl_r : M_rim.faceLength r_rim = S.sites.length
  hr_lab : ∀ k (hk : k < S.sites.length), M_rim.lab (M_rim.faceStep^[k] r_rim) = some (S.sites[k]'hk)
  hr_new : ∀ k, k < S.sites.length → ∀ z : Fin T.map.F,
    ¬ M_rim.SameEdge (M_rim.faceStep^[k] r_rim) (embR z)

/-- Each chord `Φ[j]` on a cut-side path `P_s` is the `T.cellData i` chord between `nds[j]` and
`nds[j + 1]` for the cell `i` owning the edge of `P_s` leaving `nds[j]`. -/
@[expose] public def CutSideChordAt {S : Society} {R : Rendition} (T : TracedMap S R)
    (P_s : Path) (Φ : List (Fin T.map.F)) (nds : List ℕ) (hnds : nds.length = Φ.length + 1) : Prop :=
  ∀ j (hj : j < Φ.length),
    ∃ (i : Fin R.cells.length) (hi : i.1 ≠ R.center) (ka : ℕ) (hka_e : ka < P_s.edges.length) (hka_v : ka < P_s.verts.length),
      P_s.verts[ka]'hka_v = nds[j]'(by omega) ∧
      P_s.edges[ka]'hka_e ∈ R.cells[i].edges ∧
      nds[j]'(by omega) ∈ R.cells[i].ports ∧
      nds[j + 1]'(by omega) ∈ R.cells[i].ports ∧
      Φ[j]'hj = (T.cellData i hi).chord (nds[j]'(by omega)) (nds[j + 1]'(by omega))

/-- Bundled boundary cycle-augmented map `M_rim` and the two disjoint boundary cycles `Γ_RecX`,
`Γ_RecY` between cut columns `colCutL < colCutR`. -/
public structure FlipRectsCtx {S : Society} {R : Rendition} (T : TracedMap S R)
    (hR : R.IsRendition S) (arcChoice : Fin R.cells.length → Bool)
    {s : ℕ} (hs : 0 < s) {C : Fin s → Cycle} (hN : T.IsNest hR C)
    {P : Transaction} {X Y : List ℕ} {w : ℕ}
    (D : CrosscapOrthTransData T hR arcChoice hs hN P X Y w)
    (colCutL colCutR : Fin w) where
  rim : RimMapData T
  xXL : ℕ
  xXR : ℕ
  yYL : ℕ
  yYR : ℕ
  vXL : ℕ
  vXR : ℕ
  vYL : ℕ
  vYR : ℕ
  inX : List ℕ
  inY : List ℕ
  inG0X : List ℕ
  inG0Y : List ℕ
  inXL : List ℕ
  inXR : List ℕ
  inYR : List ℕ
  inYL : List ℕ
  hxXL : xXL = D.xs colCutL
  hxXR : xXR = D.xs colCutR
  hyYL : yYL = D.ys colCutL
  hyYR : yYR = D.ys colCutR
  hX_cut : [xXL] ++ inX ++ [xXR] = D.subBankX colCutL colCutR
  hY_cut : [yYR] ++ inY ++ [yYL] = (D.subBankY colCutL colCutR).reverse
  kXL : ℕ
  kXR : ℕ
  kYL : ℕ
  kYR : ℕ
  hkXL_lo : D.xLo colCutL ⟨0, hs⟩ ≤ kXL
  hkXL_hi : kXL ≤ D.xHi colCutL ⟨0, hs⟩
  hkXR_lo : D.xLo colCutR ⟨0, hs⟩ ≤ kXR
  hkXR_hi : kXR ≤ D.xHi colCutR ⟨0, hs⟩
  hkYL_lo : D.yLo colCutL ⟨0, hs⟩ ≤ kYL
  hkYL_hi : kYL ≤ D.yHi colCutL ⟨0, hs⟩
  hkYR_lo : D.yLo colCutR ⟨0, hs⟩ ≤ kYR
  hkYR_hi : kYR ≤ D.yHi colCutR ⟨0, hs⟩
  hkXL_lt : kXL < (D.pO colCutL).verts.length
  hkXR_lt : kXR < (D.pO colCutR).verts.length
  hkYL_lt : kYL < (D.pO colCutL).verts.length
  hkYR_lt : kYR < (D.pO colCutR).verts.length
  hvXL_eq : vXL = (D.pO colCutL).verts[kXL]'hkXL_lt
  hvXR_eq : vXR = (D.pO colCutR).verts[kXR]'hkXR_lt
  hvYL_eq : vYL = (D.pO colCutL).verts[kYL]'hkYL_lt
  hvYR_eq : vYR = (D.pO colCutR).verts[kYR]'hkYR_lt
  P_XL : Path
  P_XR : Path
  P_YL : Path
  P_YR : Path
  hPXL_eq : P_XL = pathSlice (D.pO colCutL) 0 kXL (Nat.zero_le _) hkXL_lt
  hPXR_eq : P_XR = pathSlice (D.pO colCutR) 0 kXR (Nat.zero_le _) hkXR_lt
  hPYL_eq : P_YL = (pathSlice (D.pO colCutL) kYL ((D.pO colCutL).verts.length - 1)
    (Nat.le_sub_one_of_lt hkYL_lt) (Nat.sub_lt (Nat.lt_of_le_of_lt (Nat.zero_le _) hkYL_lt) Nat.zero_lt_one)).reverse
  hPYR_eq : P_YR = (pathSlice (D.pO colCutR) kYR ((D.pO colCutR).verts.length - 1)
    (Nat.le_sub_one_of_lt hkYR_lt) (Nat.sub_lt (Nat.lt_of_le_of_lt (Nat.zero_le _) hkYR_lt) Nat.zero_lt_one)).reverse
  hnds_XL_sub : ([xXL] ++ inXL ++ [vXL]).Sublist P_XL.verts
  hnds_XR_sub : ([xXR] ++ inXR ++ [vXR]).Sublist P_XR.verts
  hnds_YL_sub : ([yYL] ++ inYL ++ [vYL]).Sublist P_YL.verts
  hnds_YR_sub : ([yYR] ++ inYR ++ [vYR]).Sublist P_YR.verts
  hnds_XL_iff : ∀ v, v ∈ [xXL] ++ inXL ++ [vXL] ↔ v ∈ P_XL.verts ∧ R.map.IsNode v
  hnds_XR_iff : ∀ v, v ∈ [xXR] ++ inXR ++ [vXR] ↔ v ∈ P_XR.verts ∧ R.map.IsNode v
  hnds_YL_iff : ∀ v, v ∈ [yYL] ++ inYL ++ [vYL] ↔ v ∈ P_YL.verts ∧ R.map.IsNode v
  hnds_YR_iff : ∀ v, v ∈ [yYR] ++ inYR ++ [vYR] ↔ v ∈ P_YR.verts ∧ R.map.IsNode v
  hG0X_iff : ∀ v, v ∈ [vXL] ++ inG0X ++ [vXR] ↔
    ∃ (t : ℕ) (ht : t < ((D.ringCyc ⟨0, hs⟩).verts.rotate (D.rot ⟨0, hs⟩)).length),
      ((D.ringCyc ⟨0, hs⟩).verts.rotate (D.rot ⟨0, hs⟩)).idxOf vXL ≤ t ∧
      t ≤ ((D.ringCyc ⟨0, hs⟩).verts.rotate (D.rot ⟨0, hs⟩)).idxOf vXR ∧
      ((D.ringCyc ⟨0, hs⟩).verts.rotate (D.rot ⟨0, hs⟩))[t]'ht = v ∧ R.map.IsNode v
  hG0Y_iff : ∀ v, v ∈ [vYR] ++ inG0Y ++ [vYL] ↔
    ∃ (t : ℕ) (ht : t < ((D.ringCyc ⟨0, hs⟩).verts.rotate (D.rot ⟨0, hs⟩)).length),
      ((D.ringCyc ⟨0, hs⟩).verts.rotate (D.rot ⟨0, hs⟩)).idxOf vYL ≤ t ∧
      t ≤ ((D.ringCyc ⟨0, hs⟩).verts.rotate (D.rot ⟨0, hs⟩)).idxOf vYR ∧
      ((D.ringCyc ⟨0, hs⟩).verts.rotate (D.rot ⟨0, hs⟩))[t]'ht = v ∧ R.map.IsNode v
  hall_nodup : ([xXL, xXR, yYR, yYL, vXL, vXR, vYR, vYL] ++
    inX ++ inY ++ inG0X ++ inG0Y ++ inXL ++ inXR ++ inYR ++ inYL).Nodup
  Φ_XL : List (Fin T.map.F)
  Φ_XR : List (Fin T.map.F)
  Φ_YL : List (Fin T.map.F)
  Φ_YR : List (Fin T.map.F)
  G0_X : List (Fin T.map.F)
  G0_Y : List (Fin T.map.F)
  rimX : List (Fin rim.M_rim.F)
  rimY_fwd : List (Fin rim.M_rim.F)
  Γ_RecX : List (Fin rim.M_rim.F)
  Γ_RecY : List (Fin rim.M_rim.F)
  side_X : Fin rim.M_rim.F
  side_Y : Fin rim.M_rim.F
  hΓX_eq : Γ_RecX = Φ_XL.map rim.embR ++ G0_X.map rim.embR ++ (Φ_XR.map rim.embR).reverse.map rim.M_rim.t0 ++ rimX.reverse.map rim.M_rim.t0
  hΓY_eq : Γ_RecY = Φ_YR.map rim.embR ++ G0_Y.map rim.embR ++ (Φ_YL.map rim.embR).reverse.map rim.M_rim.t0 ++ rimY_fwd
  hΓX_cycle : rim.M_rim.IsCycle Γ_RecX
  hΓY_cycle : rim.M_rim.IsCycle Γ_RecY
  hΓX_labs : Γ_RecX.map rim.M_rim.lab =
    ([xXL] ++ inXL ++ [vXL] ++ inG0X ++ [vXR] ++ inXR.reverse ++ [xXR] ++ inX.reverse).map some
  hΓY_labs : Γ_RecY.map rim.M_rim.lab =
    ([yYR] ++ inYR ++ [vYR] ++ inG0Y ++ [vYL] ++ inYL.reverse ++ [yYL] ++ inY.reverse).map some
  hΓX_step_labs : ∀ q : Fin Γ_RecX.length,
    let b := [xXL] ++ inXL ++ [vXL] ++ inG0X ++ [vXR] ++ inXR.reverse ++ [xXR] ++ inX.reverse
    (∃ h1 : q.1 < b.length, rim.M_rim.lab Γ_RecX[q] = some (b[q.1]'h1)) ∧
    (∃ h2 : (q.1 + 1) % Γ_RecX.length < b.length,
      rim.M_rim.lab (rim.M_rim.t0 Γ_RecX[q]) = some (b[(q.1 + 1) % Γ_RecX.length]'h2))
  hΓY_step_labs : ∀ q : Fin Γ_RecY.length,
    let b := [yYR] ++ inYR ++ [vYR] ++ inG0Y ++ [vYL] ++ inYL.reverse ++ [yYL] ++ inY.reverse
    (∃ h1 : q.1 < b.length, rim.M_rim.lab Γ_RecY[q] = some (b[q.1]'h1)) ∧
    (∃ h2 : (q.1 + 1) % Γ_RecY.length < b.length,
      rim.M_rim.lab (rim.M_rim.t0 Γ_RecY[q]) = some (b[(q.1 + 1) % Γ_RecY.length]'h2))
  hrimX_len : rimX.length = inX.length + 1
  hrimY_len : rimY_fwd.length = inY.length + 1
  hrimX_t1_adj : ∀ j (hj : j + 1 < rimX.length),
    rim.M_rim.t1 (rim.M_rim.t0 (rimX[j]'(Nat.lt_of_succ_lt hj))) = rim.M_rim.t0 (rim.M_rim.t0 (rimX[j + 1]'hj)) ∧
    rim.M_rim.lab (rim.M_rim.t0 (rimX[j]'(Nat.lt_of_succ_lt hj))) = some (inX[j]'(by have := hrimX_len; omega)) ∧
    rim.M_rim.SameFaceSide Γ_RecX (rim.M_rim.t2 (rim.M_rim.t0 (rimX[j]'(Nat.lt_of_succ_lt hj)))) side_X ∧
    rim.M_rim.t0 (rimX[j + 1]'hj) ∈ Γ_RecX ∧ rim.M_rim.t0 (rimX[j]'(Nat.lt_of_succ_lt hj)) ∈ Γ_RecX
  hrimY_t1_adj : ∀ j (hj : j + 1 < rimY_fwd.length),
    rim.M_rim.t1 (rimY_fwd[j + 1]'hj) = rim.M_rim.t0 (rimY_fwd[j]'(Nat.lt_of_succ_lt hj)) ∧
    rim.M_rim.lab (rimY_fwd[j + 1]'hj) = some (inY.reverse[j]'(by rw [List.length_reverse]; have := hrimY_len; omega)) ∧
    rim.M_rim.SameFaceSide Γ_RecY (rim.M_rim.t2 (rimY_fwd[j + 1]'hj)) side_Y ∧
    rimY_fwd[j]'(Nat.lt_of_succ_lt hj) ∈ Γ_RecY ∧ rimY_fwd[j + 1]'hj ∈ Γ_RecY
  hsides_disj : ∀ z : Fin rim.M_rim.F,
    (onChosenSide rim.M_rim.toMap Γ_RecX side_X z ∨ rim.M_rim.OnCycle Γ_RecX z) →
    (onChosenSide rim.M_rim.toMap Γ_RecY side_Y z ∨ rim.M_rim.OnCycle Γ_RecY z) → False
  hcenter_not_X : ¬ onChosenSide rim.M_rim.toMap Γ_RecX side_X (rim.embR T.centerFlag)
  hcenter_not_Y : ¬ onChosenSide rim.M_rim.toMap Γ_RecY side_Y (rim.embR T.centerFlag)
  hrim_not_X : ¬ onChosenSide rim.M_rim.toMap Γ_RecX side_X rim.r_rim
  hrim_not_Y : ¬ onChosenSide rim.M_rim.toMap Γ_RecY side_Y rim.r_rim
  hG0X_on_Γ0 : ∀ c ∈ G0_X, T.map.OnCycle (T.fullTrace hR (hN.grounded ⟨0, hs⟩) (hN.avoids_center ⟨0, hs⟩)) c
  hG0Y_on_Γ0 : ∀ c ∈ G0_Y, T.map.OnCycle (T.fullTrace hR (hN.grounded ⟨0, hs⟩) (hN.avoids_center ⟨0, hs⟩)) c
  hΦ_cells :
    (∀ c ∈ Φ_XL, ∃ (i : Fin R.cells.length) (hi : i.1 ≠ R.center) (a b : ℕ),
      a ∈ R.cells[i].ports ∧ b ∈ R.cells[i].ports ∧ a ≠ b ∧
      c = (T.cellData i hi).chord a b ∧ ∃ e ∈ P_XL.edges, e ∈ R.cells[i].edges) ∧
    (∀ c ∈ Φ_XR, ∃ (i : Fin R.cells.length) (hi : i.1 ≠ R.center) (a b : ℕ),
      a ∈ R.cells[i].ports ∧ b ∈ R.cells[i].ports ∧ a ≠ b ∧
      c = (T.cellData i hi).chord a b ∧ ∃ e ∈ P_XR.edges, e ∈ R.cells[i].edges) ∧
    (∀ c ∈ Φ_YL, ∃ (i : Fin R.cells.length) (hi : i.1 ≠ R.center) (a b : ℕ),
      a ∈ R.cells[i].ports ∧ b ∈ R.cells[i].ports ∧ a ≠ b ∧
      c = (T.cellData i hi).chord a b ∧ ∃ e ∈ P_YL.edges, e ∈ R.cells[i].edges) ∧
    (∀ c ∈ Φ_YR, ∃ (i : Fin R.cells.length) (hi : i.1 ≠ R.center) (a b : ℕ),
      a ∈ R.cells[i].ports ∧ b ∈ R.cells[i].ports ∧ a ≠ b ∧
      c = (T.cellData i hi).chord a b ∧ ∃ e ∈ P_YR.edges, e ∈ R.cells[i].edges)
  hrimX_new : ∀ c ∈ rimX, ∀ z : Fin T.map.F, ¬ rim.M_rim.SameEdge c (rim.embR z)
  hrimY_new : ∀ c ∈ rimY_fwd, ∀ z : Fin T.map.F, ¬ rim.M_rim.SameEdge c (rim.embR z)
  hΦXL_len : Φ_XL.length = inXL.length + 1
  hΦXR_len : Φ_XR.length = inXR.length + 1
  hΦYL_len : Φ_YL.length = inYL.length + 1
  hΦYR_len : Φ_YR.length = inYR.length + 1
  hΦXL_st : ∀ j (hj : j < Φ_XL.length),
    T.map.lab (Φ_XL[j]'hj) = some (([xXL] ++ inXL ++ [vXL])[j]'(by simp; have := hΦXL_len; omega)) ∧
    T.map.lab (T.map.t0 (Φ_XL[j]'hj)) = some (([xXL] ++ inXL ++ [vXL])[j + 1]'(by simp; have := hΦXL_len; omega))
  hΦXR_st : ∀ j (hj : j < Φ_XR.length),
    T.map.lab (Φ_XR[j]'hj) = some (([xXR] ++ inXR ++ [vXR])[j]'(by simp; have := hΦXR_len; omega)) ∧
    T.map.lab (T.map.t0 (Φ_XR[j]'hj)) = some (([xXR] ++ inXR ++ [vXR])[j + 1]'(by simp; have := hΦXR_len; omega))
  hΦYL_st : ∀ j (hj : j < Φ_YL.length),
    T.map.lab (Φ_YL[j]'hj) = some (([yYL] ++ inYL ++ [vYL])[j]'(by simp; have := hΦYL_len; omega)) ∧
    T.map.lab (T.map.t0 (Φ_YL[j]'hj)) = some (([yYL] ++ inYL ++ [vYL])[j + 1]'(by simp; have := hΦYL_len; omega))
  hΦYR_st : ∀ j (hj : j < Φ_YR.length),
    T.map.lab (Φ_YR[j]'hj) = some (([yYR] ++ inYR ++ [vYR])[j]'(by simp; have := hΦYR_len; omega)) ∧
    T.map.lab (T.map.t0 (Φ_YR[j]'hj)) = some (([yYR] ++ inYR ++ [vYR])[j + 1]'(by simp; have := hΦYR_len; omega))
  hΦ_at :
    CutSideChordAt T P_XL Φ_XL ([xXL] ++ inXL ++ [vXL]) (by simp [hΦXL_len]) ∧
    CutSideChordAt T P_XR Φ_XR ([xXR] ++ inXR ++ [vXR]) (by simp [hΦXR_len]) ∧
    CutSideChordAt T P_YL Φ_YL ([yYL] ++ inYL ++ [vYL]) (by simp [hΦYL_len]) ∧
    CutSideChordAt T P_YR Φ_YR ([yYR] ++ inYR ++ [vYR]) (by simp [hΦYR_len])

/-- Build `FlipRectsCtx` for any two cut columns `colCutL < colCutR` (`17 ≤ s`). -/
public theorem build_flipRectsCtx {S : Society} {R : Rendition} {T : TracedMap S R}
    (hS : S.IsValid) {hR : R.IsRendition S} (hCyl : R.IsCylindrical)
    {arcChoice : Fin R.cells.length → Bool}
    {s : ℕ} {hs : 0 < s} (hs17 : 17 ≤ s) {C : Fin s → Cycle} {hN : T.IsNest hR C}
    {P : Transaction} {X Y : List ℕ} {w : ℕ}
    (hP : IsCrosscapWithSegments S P X Y)
    (D : CrosscapOrthTransData T hR arcChoice hs hN P X Y w)
    {colCutL colCutR : Fin w} (hCL_lt_CR : colCutL < colCutR) :
    Nonempty (FlipRectsCtx T hR arcChoice hs hN D colCutL colCutR) := by
  classical
  have hw2 : 2 ≤ w := by have := colCutR.2; have : colCutL.1 < colCutR.1 := hCL_lt_CR; omega
  let r0 : Fin s := ⟨0, hs⟩
  let Γ0 := T.fullTrace hR (hN.grounded r0) (hN.avoids_center r0)
  have hCL_ne_CR : colCutL ≠ colCutR := ne_of_lt hCL_lt_CR
  have hndX : X.Nodup := isSegmentList_nodup hS.2.1 hP.2.2.1
  have hndY : Y.Nodup := isSegmentList_nodup hS.2.1 hP.2.2.2.1
  have hsmX := D.xs_idxOf_strictMono hS hP
  have hsmY := D.ys_idxOf_strictMono hS hP
  have hΩ_len4 : 4 ≤ S.sites.length := by
    have hdisj := hP.2.2.2.2.1
    have hsubX := isSegmentList_subset hP.2.2.1
    have hsubY := isSegmentList_subset hP.2.2.2.1
    have hnx : D.xs colCutL ≠ D.xs colCutR := fun h => ne_of_lt (hsmX hCL_lt_CR) (congrArg X.idxOf h)
    have hny : D.ys colCutL ≠ D.ys colCutR := fun h => ne_of_lt (hsmY hCL_lt_CR) (congrArg Y.idxOf h)
    have hxy : ∀ a b : Fin w, D.xs a ≠ D.ys b := fun a b h =>
      Set.disjoint_left.mp hdisj (D.xs_mem_X a) (h ▸ D.ys_mem_Y b)
    let S4 : Finset ℕ := {D.xs colCutL, D.xs colCutR, D.ys colCutL, D.ys colCutR}
    have hcard : S4.card = 4 := by
      simp [S4, hnx, hny, hxy colCutL colCutL, hxy colCutL colCutR, hxy colCutR colCutL, hxy colCutR colCutR]
    have hsub4 : S4 ⊆ S.sites.toFinset := by
      intro v hv; simp only [S4, Finset.mem_insert, Finset.mem_singleton] at hv
      rw [List.mem_toFinset]
      rcases hv with rfl | rfl | rfl | rfl
      · exact hsubX _ (D.xs_mem_X _)
      · exact hsubX _ (D.xs_mem_X _)
      · exact hsubY _ (D.ys_mem_Y _)
      · exact hsubY _ (D.ys_mem_Y _)
    exact (hcard ▸ Finset.card_le_card hsub4).trans (List.toFinset_card_le S.sites)
  -- Step 1: Build `M_rim`:
  obtain ⟨M_rim, embR, r_rim, hMr_val, hMr_chi, hMr_node, hMr_lab, hMr_t0, hMr_t2, hMr_sv, hMr_se,
    hMr_unt, hfl_r, hr_lab, hr_new⟩ := cc_addRimCycle_exists T hS hΩ_len4
  -- Step 2: Build the 4 cut sides using `build_cutSide_X` / `build_cutSide_Y`:
  obtain ⟨hkXL_lo, hkXL_hi, hkXL_lt, P_XL, Φ_XL, inXL, hΦXL_len, hPXL_eq, hvXL_nd,
    hndsXL_nd, hndsXL_sub, hndsXL_iff, hΦXL_st, hΦXL_out, hΦXL_cells, hΦXL_at, hinXL_p⟩ :=
    build_cutSide_X hS hCyl (by omega) hw2 hP D colCutL
  obtain ⟨hkXR_lo, hkXR_hi, hkXR_lt, P_XR, Φ_XR, inXR, hΦXR_len, hPXR_eq, hvXR_nd,
    hndsXR_nd, hndsXR_sub, hndsXR_iff, hΦXR_st, hΦXR_out, hΦXR_cells, hΦXR_at, hinXR_p⟩ :=
    build_cutSide_X hS hCyl (by omega) hw2 hP D colCutR
  obtain ⟨hkYL_lo, hkYL_hi, hkYL_lt, P_YL, Φ_YL, inYL, hΦYL_len, hPYL_eq, hvYL_nd,
    hndsYL_nd, hndsYL_sub, hndsYL_iff, hΦYL_st, hΦYL_out, hΦYL_cells, hΦYL_at, hinYL_p⟩ :=
    build_cutSide_Y hS hCyl (by omega) hw2 hP D colCutL
  obtain ⟨hkYR_lo, hkYR_hi, hkYR_lt, P_YR, Φ_YR, inYR, hΦYR_len, hPYR_eq, hvYR_nd,
    hndsYR_nd, hndsYR_sub, hndsYR_iff, hΦYR_st, hΦYR_out, hΦYR_cells, hΦYR_at, hinYR_p⟩ :=
    build_cutSide_Y hS hCyl (by omega) hw2 hP D colCutR
  let kXL := cc_firstNodeIdx_X hS hCyl hw2 hP D colCutL
  let kXR := cc_firstNodeIdx_X hS hCyl hw2 hP D colCutR
  let kYL := cc_lastNodeIdx_Y hS hCyl hw2 hP D colCutL
  let kYR := cc_lastNodeIdx_Y hS hCyl hw2 hP D colCutR
  let xXL := D.xs colCutL; let xXR := D.xs colCutR
  let yYL := D.ys colCutL; let yYR := D.ys colCutR
  let vXL := (D.pO colCutL).verts[kXL]'hkXL_lt; let vXR := (D.pO colCutR).verts[kXR]'hkXR_lt
  let vYL := (D.pO colCutL).verts[kYL]'hkYL_lt; let vYR := (D.pO colCutR).verts[kYR]'hkYR_lt
  -- Step 3: Build `G0_X` and `G0_Y`:
  obtain ⟨G0_X, G0_Y, inG0X, inG0Y, hG0X_len, hG0Y_len, hG0X_nd, hG0Y_nd, hG0_disj,
    hG0X_on_Γ0, hG0Y_on_Γ0, hG0X_st, hG0Y_st, hG0X_iff, hG0Y_iff⟩ :=
    build_G0_arcs D hCL_lt_CR hkXL_lo hkXL_hi hkXL_lt hvXL_nd hkXR_lo hkXR_hi hkXR_lt hvXR_nd
      hkYL_lo hkYL_hi hkYL_lt hvYL_nd hkYR_lo hkYR_hi hkYR_lt hvYR_nd
  -- Step 4: Build `X_cut`, `Y_cut_fwd`, `rimX`, `rimY_fwd`:
  let X_cut := D.subBankX colCutL colCutR
  let Y_cut_fwd := D.subBankY colCutL colCutR
  have hloX_lt : X.idxOf (D.xs colCutL) < X.idxOf (D.xs colCutR) := hsmX hCL_lt_CR
  have hhiX_lt : X.idxOf (D.xs colCutR) < X.length := List.idxOf_lt_length_iff.mpr (D.xs_mem_X colCutR)
  have hloY_lt : Y.idxOf (D.ys colCutL) < Y.idxOf (D.ys colCutR) := hsmY hCL_lt_CR
  have hhiY_lt : Y.idxOf (D.ys colCutR) < Y.length := List.idxOf_lt_length_iff.mpr (D.ys_mem_Y colCutR)
  have hXcut_len : X_cut.length = X.idxOf (D.xs colCutR) - X.idxOf (D.xs colCutL) + 1 := by
    dsimp only [X_cut, CrosscapOrthTransData.subBankX, subSlice]
    rw [List.length_take, List.length_drop]; omega
  have hYcut_len : Y_cut_fwd.length = Y.idxOf (D.ys colCutR) - Y.idxOf (D.ys colCutL) + 1 := by
    dsimp only [Y_cut_fwd, CrosscapOrthTransData.subBankY, subSlice]
    rw [List.length_take, List.length_drop]; omega
  have hXcut_hd : X_cut.head? = some xXL := by
    rw [List.head?_eq_getElem?, List.getElem?_eq_getElem (by omega)]
    exact congrArg some (by
      show ((X.drop (X.idxOf (D.xs colCutL))).take (X.idxOf (D.xs colCutR) - X.idxOf (D.xs colCutL) + 1))[0]'(by rw [List.length_take, List.length_drop]; omega) = D.xs colCutL
      simp only [List.getElem_take, List.getElem_drop, Nat.add_zero, List.getElem_idxOf])
  have hXcut_gl : X_cut.getLast? = some xXR := by
    rw [List.getLast?_eq_getElem?, List.getElem?_eq_getElem (by omega)]
    exact congrArg some (by
      show ((X.drop (X.idxOf (D.xs colCutL))).take (X.idxOf (D.xs colCutR) - X.idxOf (D.xs colCutL) + 1))[X_cut.length - 1]'(by rw [List.length_take, List.length_drop]; omega) = D.xs colCutR
      rw [List.getElem_take, List.getElem_drop]
      have hidx : X.idxOf (D.xs colCutL) + (X_cut.length - 1) = X.idxOf (D.xs colCutR) := by omega
      simpa only [hidx] using List.getElem_idxOf hhiX_lt)
  have hYcut_hd : Y_cut_fwd.head? = some yYL := by
    rw [List.head?_eq_getElem?, List.getElem?_eq_getElem (by omega)]
    exact congrArg some (by
      show ((Y.drop (Y.idxOf (D.ys colCutL))).take (Y.idxOf (D.ys colCutR) - Y.idxOf (D.ys colCutL) + 1))[0]'(by rw [List.length_take, List.length_drop]; omega) = D.ys colCutL
      simp only [List.getElem_take, List.getElem_drop, Nat.add_zero, List.getElem_idxOf])
  have hYcut_gl : Y_cut_fwd.getLast? = some yYR := by
    rw [List.getLast?_eq_getElem?, List.getElem?_eq_getElem (by omega)]
    exact congrArg some (by
      show ((Y.drop (Y.idxOf (D.ys colCutL))).take (Y.idxOf (D.ys colCutR) - Y.idxOf (D.ys colCutL) + 1))[Y_cut_fwd.length - 1]'(by rw [List.length_take, List.length_drop]; omega) = D.ys colCutR
      rw [List.getElem_take, List.getElem_drop]
      have hidx : Y.idxOf (D.ys colCutL) + (Y_cut_fwd.length - 1) = Y.idxOf (D.ys colCutR) := by omega
      simpa only [hidx] using List.getElem_idxOf hhiY_lt)
  let inX := X_cut.tail.dropLast
  let inY_fwd := Y_cut_fwd.tail.dropLast
  let inY := inY_fwd.reverse
  have hXcut_eq : [xXL] ++ inX ++ [xXR] = X_cut := (list_decomp_ends X_cut (by omega) hXcut_hd hXcut_gl).symm
  have hYcut_fwd_eq : [yYL] ++ inY_fwd ++ [yYR] = Y_cut_fwd :=
    (list_decomp_ends Y_cut_fwd (by omega) hYcut_hd hYcut_gl).symm
  have hYcut_rev_eq : [yYR] ++ inY ++ [yYL] = Y_cut_fwd.reverse := by
    rw [← hYcut_fwd_eq]; simp [inY]
  obtain ⟨rimX, hrimX_len0, hrimX_props, hrimX_t1⟩ := build_rim_arc hMr_val hfl_r hr_lab
    (subSlice_isSegmentList hP.2.2.1 _ _) (by omega : 2 ≤ X_cut.length)
  obtain ⟨rimY_fwd, hrimY_len0, hrimY_props, hrimY_t1⟩ := build_rim_arc hMr_val hfl_r hr_lab
    (subSlice_isSegmentList hP.2.2.2.1 _ _) (by omega : 2 ≤ Y_cut_fwd.length)
  have hrimX_len : rimX.length = inX.length + 1 := by
    have h1 := congrArg List.length hXcut_eq; simp only [List.length_append, List.length_singleton] at h1
    change rimX.length = X_cut.length - 1 at hrimX_len0; omega
  have hrimY_len : rimY_fwd.length = inY.length + 1 := by
    have h1 := congrArg List.length hYcut_fwd_eq; simp only [List.length_append, List.length_singleton] at h1
    change rimY_fwd.length = Y_cut_fwd.length - 1 at hrimY_len0
    have h2 : inY.length = inY_fwd.length := List.length_reverse
    omega
  -- Step 5: `Nodup` of all 8 blocks:
  have hblocks_nd : (([xXL] ++ inX ++ [xXR]) ++ ([yYR] ++ inY ++ [yYL]) ++
      ([vXL] ++ inG0X ++ [vXR]) ++ ([vYR] ++ inG0Y ++ [vYL]) ++
      inXL ++ inXR ++ inYR ++ inYL).Nodup := by
    have hXcut_nd : ([xXL] ++ inX ++ [xXR]).Nodup := by rw [hXcut_eq]; exact hndX.sublist (subSlice_sublist X _ _)
    have hYcut_nd : ([yYR] ++ inY ++ [yYL]).Nodup := by
      rw [hYcut_rev_eq]; exact List.nodup_reverse.mpr (hndY.sublist (subSlice_sublist Y _ _))
    have hX_in_S : ∀ v ∈ [xXL] ++ inX ++ [xXR], v ∈ S.sites ∧ v ∈ X := fun v hv => by
      rw [hXcut_eq] at hv; have hX := (subSlice_sublist X _ _).subset hv
      exact ⟨isSegmentList_subset hP.2.2.1 _ hX, hX⟩
    have hY_in_S : ∀ v ∈ [yYR] ++ inY ++ [yYL], v ∈ S.sites ∧ v ∈ Y := fun v hv => by
      rw [hYcut_rev_eq, List.mem_reverse] at hv; have hY := (subSlice_sublist Y _ _).subset hv
      exact ⟨isSegmentList_subset hP.2.2.2.1 _ hY, hY⟩
    have hG0X_in_C0 : ∀ v ∈ [vXL] ++ inG0X ++ [vXR], v ∈ (C r0).verts := fun v hv => by
      obtain ⟨t, ht, _, _, rfl, _⟩ := (hG0X_iff v).mp hv
      exact (D.hringCyc_verts r0 _).mp (List.mem_rotate.mp (List.getElem_mem ht))
    have hG0Y_in_C0 : ∀ v ∈ [vYR] ++ inG0Y ++ [vYL], v ∈ (C r0).verts := fun v hv => by
      obtain ⟨t, ht, _, _, rfl, _⟩ := (hG0Y_iff v).mp hv
      exact (D.hringCyc_verts r0 _).mp (List.mem_rotate.mp (List.getElem_mem ht))
    have hinXL_nd : inXL.Nodup := (List.nodup_append.mp (List.nodup_append.mp hndsXL_nd).1).2.1
    have hinXR_nd : inXR.Nodup := (List.nodup_append.mp (List.nodup_append.mp hndsXR_nd).1).2.1
    have hinYL_nd : inYL.Nodup := (List.nodup_append.mp (List.nodup_append.mp hndsYL_nd).1).2.1
    have hinYR_nd : inYR.Nodup := (List.nodup_append.mp (List.nodup_append.mp hndsYR_nd).1).2.1
    have h12 : (([xXL] ++ inX ++ [xXR]) ++ ([yYR] ++ inY ++ [yYL])).Nodup :=
      List.nodup_append.mpr ⟨hXcut_nd, hYcut_nd, fun a ha b hb hab =>
        Set.disjoint_left.mp hP.2.2.2.2.1 (hX_in_S a ha).2 (hab ▸ (hY_in_S b hb).2)⟩
    have h34 : (([vXL] ++ inG0X ++ [vXR]) ++ ([vYR] ++ inG0Y ++ [vYL])).Nodup :=
      List.nodup_append.mpr ⟨hG0X_nd, hG0Y_nd, fun a ha b hb hab => hG0_disj a ha (hab ▸ hb)⟩
    have h1234 : ((([xXL] ++ inX ++ [xXR]) ++ ([yYR] ++ inY ++ [yYL])) ++
        (([vXL] ++ inG0X ++ [vXR]) ++ ([vYR] ++ inG0Y ++ [vYL]))).Nodup :=
      List.nodup_append.mpr ⟨h12, h34, fun a ha b hb hab =>
        cc_site_not_CI0 (arcChoice := arcChoice) hCyl (by omega) hN
          ((List.mem_append.mp ha).elim (fun h => (hX_in_S a h).1) (fun h => (hY_in_S a h).1))
          (Or.inr (hab ▸ (List.mem_append.mp hb).elim (fun h => hG0X_in_C0 b h) (fun h => hG0Y_in_C0 b h)))⟩
    have h56 : (inXL ++ inXR).Nodup := List.nodup_append.mpr ⟨hinXL_nd, hinXR_nd, fun a ha b hb hab => by
      obtain ⟨_, _, k1, hk1, _, _, hg1⟩ := hinXL_p a ha
      obtain ⟨_, _, k2, hk2, _, _, hg2⟩ := hinXR_p b hb
      exact Set.disjoint_left.mp (D.hpO_disj colCutL colCutR hCL_ne_CR)
        (hg1 ▸ List.getElem_mem hk1) (hab ▸ hg2 ▸ List.getElem_mem hk2)⟩
    have h78 : (inYR ++ inYL).Nodup := List.nodup_append.mpr ⟨hinYR_nd, hinYL_nd, fun a ha b hb hab => by
      obtain ⟨_, _, k1, hk1, _, _, hg1⟩ := hinYR_p a ha
      obtain ⟨_, _, k2, hk2, _, _, hg2⟩ := hinYL_p b hb
      exact Set.disjoint_left.mp (D.hpO_disj colCutR colCutL hCL_ne_CR.symm)
        (hg1 ▸ List.getElem_mem hk1) (hab ▸ hg2 ▸ List.getElem_mem hk2)⟩
    have h5678 : ((inXL ++ inXR) ++ (inYR ++ inYL)).Nodup :=
      List.nodup_append.mpr ⟨h56, h78, fun a ha b hb hab => by
        rcases List.mem_append.mp ha with haL | haR <;> rcases List.mem_append.mp hb with hbR | hbL
        · obtain ⟨_, _, k1, hk1, _, _, hg1⟩ := hinXL_p a haL; obtain ⟨_, _, k2, hk2, _, _, hg2⟩ := hinYR_p b hbR
          exact Set.disjoint_left.mp (D.hpO_disj colCutL colCutR hCL_ne_CR)
            (hg1 ▸ List.getElem_mem hk1) (hab ▸ hg2 ▸ List.getElem_mem hk2)
        · obtain ⟨_, _, k1, hk1, _, h1lo, hg1⟩ := hinXL_p a haL; obtain ⟨_, _, k2, hk2, h2hi, _, hg2⟩ := hinYL_p b hbL
          have := ((D.hpO_path colCutL).1.2.1.getElem_inj_iff).mp (hg1.trans (hab.trans hg2.symm))
          have := D.hxy_ord colCutL ⟨0, hs⟩; omega
        · obtain ⟨_, _, k1, hk1, _, h1lo, hg1⟩ := hinXR_p a haR; obtain ⟨_, _, k2, hk2, h2hi, _, hg2⟩ := hinYR_p b hbR
          have := ((D.hpO_path colCutR).1.2.1.getElem_inj_iff).mp (hg1.trans (hab.trans hg2.symm))
          have := D.hxy_ord colCutR ⟨0, hs⟩; omega
        · obtain ⟨_, _, k1, hk1, _, _, hg1⟩ := hinXR_p a haR; obtain ⟨_, _, k2, hk2, _, _, hg2⟩ := hinYL_p b hbL
          exact Set.disjoint_left.mp (D.hpO_disj colCutR colCutL hCL_ne_CR.symm)
            (hg1 ▸ List.getElem_mem hk1) (hab ▸ hg2 ▸ List.getElem_mem hk2)⟩
    have hall8 := List.nodup_append.mpr ⟨h1234, h5678, fun a ha b hb hab => by
      have hb_not : b ∉ S.sites ∧ b ∉ (C r0).verts := by
        rcases List.mem_append.mp hb with h56' | h78'
        · rcases List.mem_append.mp h56' with h | h
          · exact ⟨(hinXL_p b h).1, (hinXL_p b h).2.1⟩
          · exact ⟨(hinXR_p b h).1, (hinXR_p b h).2.1⟩
        · rcases List.mem_append.mp h78' with h | h
          · exact ⟨(hinYR_p b h).1, (hinYR_p b h).2.1⟩
          · exact ⟨(hinYL_p b h).1, (hinYL_p b h).2.1⟩
      rcases List.mem_append.mp ha with ha12 | ha34
      · rcases List.mem_append.mp ha12 with h | h
        · exact hb_not.1 (hab ▸ (hX_in_S a h).1)
        · exact hb_not.1 (hab ▸ (hY_in_S a h).1)
      · rcases List.mem_append.mp ha34 with h | h
        · exact hb_not.2 (hab ▸ hG0X_in_C0 a h)
        · exact hb_not.2 (hab ▸ hG0Y_in_C0 a h)⟩
    simpa only [List.append_assoc] using hall8
  have hall_nodup : ([xXL, xXR, yYR, yYL, vXL, vXR, vYR, vYL] ++
      inX ++ inY ++ inG0X ++ inG0Y ++ inXL ++ inXR ++ inYR ++ inYL).Nodup := by
    refine (List.Perm.nodup_iff ?_).mp hblocks_nd
    rw [List.perm_iff_count]; intro z
    simp only [List.count_append, List.count_cons, List.count_nil]; omega
  -- Step 6: Assemble `Γ_RecX` and `Γ_RecY` via `assemble_4arc_cycle`:
  let bdryX := [xXL] ++ inXL ++ [vXL] ++ inG0X ++ [vXR] ++ inXR.reverse ++ [xXR] ++ inX.reverse
  let bdryY := [yYR] ++ inYR ++ [vYR] ++ inG0Y ++ [vYL] ++ inYL.reverse ++ [yYL] ++ inY.reverse
  let Γ_RecX := Φ_XL.map embR ++ G0_X.map embR ++ (Φ_XR.map embR).reverse.map M_rim.t0 ++ rimX.reverse.map M_rim.t0
  let Γ_RecY := Φ_YR.map embR ++ G0_Y.map embR ++ (Φ_YL.map embR).reverse.map M_rim.t0 ++ rimY_fwd
  have hX_Y_nd : ((([xXL] ++ inX ++ [xXR]) ++ ([vXL] ++ inG0X ++ [vXR]) ++ inXL ++ inXR) ++
      (([yYR] ++ inY ++ [yYL]) ++ ([vYR] ++ inG0Y ++ [vYL]) ++ inYR ++ inYL)).Nodup := by
    refine (List.Perm.nodup_iff ?_).mp hblocks_nd
    rw [List.perm_iff_count]; intro z
    simp only [List.count_append, List.count_cons, List.count_nil]; omega
  have hbdry_perm : ∀ (a b c d : ℕ) (l1 l2 l3 l4 : List ℕ),
      (([a] ++ l1 ++ [b]) ++ ([c] ++ l2 ++ [d]) ++ l3 ++ l4).Perm
        ([a] ++ l3 ++ [c] ++ l2 ++ [d] ++ l4 ++ [b] ++ l1) := by
    intro a b c d l1 l2 l3 l4
    rw [List.perm_iff_count]; intro z
    simp only [List.count_append, List.count_cons, List.count_nil]; omega
  have hbdryX_nd : bdryX.Nodup := by
    have h1 := (List.nodup_append.mp hX_Y_nd).1
    have h2 : (([xXL] ++ inX.reverse ++ [xXR]) ++ ([vXL] ++ inG0X ++ [vXR]) ++ inXL ++ inXR.reverse).Nodup :=
      (List.Perm.nodup_iff ((((List.Perm.refl _).append (List.reverse_perm _).symm).append (List.Perm.refl _)).append
        (List.Perm.refl _) |>.append (List.Perm.refl _) |>.append (List.reverse_perm _).symm)).mp h1
    exact (List.Perm.nodup_iff (hbdry_perm xXL xXR vXL vXR inX.reverse inG0X inXL inXR.reverse)).mp h2
  have hbdryY_nd : bdryY.Nodup := by
    have h1 := (List.nodup_append.mp hX_Y_nd).2.1
    have h2 : (([yYR] ++ inY.reverse ++ [yYL]) ++ ([vYR] ++ inG0Y ++ [vYL]) ++ inYR ++ inYL.reverse).Nodup :=
      (List.Perm.nodup_iff ((((List.Perm.refl _).append (List.reverse_perm _).symm).append (List.Perm.refl _)).append
        (List.Perm.refl _) |>.append (List.Perm.refl _) |>.append (List.reverse_perm _).symm)).mp h1
    exact (List.Perm.nodup_iff (hbdry_perm yYR yYL vYR vYL inY.reverse inG0Y inYR inYL.reverse)).mp h2
  have hbdry_disj : ∀ u ∈ bdryX, u ∉ bdryY := fun u huX huY => by
    have hu1 : u ∈ ([xXL] ++ inX ++ [xXR]) ++ ([vXL] ++ inG0X ++ [vXR]) ++ inXL ++ inXR := by
      have hp := hbdry_perm xXL xXR vXL vXR inX.reverse inG0X inXL inXR.reverse
      have hm := hp.mem_iff.mpr huX
      simp only [List.mem_append, List.mem_reverse] at hm ⊢
      rcases hm with ((h | h) | h) | h
      · exact Or.inl (Or.inl (Or.inl h))
      · exact Or.inl (Or.inl (Or.inr h))
      · exact Or.inl (Or.inr h)
      · exact Or.inr h
    have hu2 : u ∈ ([yYR] ++ inY ++ [yYL]) ++ ([vYR] ++ inG0Y ++ [vYL]) ++ inYR ++ inYL := by
      have hp := hbdry_perm yYR yYL vYR vYL inY.reverse inG0Y inYR inYL.reverse
      have hm := hp.mem_iff.mpr huY
      simp only [List.mem_append, List.mem_reverse] at hm ⊢
      rcases hm with ((h | h) | h) | h
      · exact Or.inl (Or.inl (Or.inl h))
      · exact Or.inl (Or.inl (Or.inr h))
      · exact Or.inl (Or.inr h)
      · exact Or.inr h
    exact (List.nodup_append.mp hX_Y_nd).2.2 u hu1 u hu2 rfl
  have hA_X : ∀ k (hk : k < (Φ_XL.map embR).length),
      M_rim.lab ((Φ_XL.map embR)[k]'hk) = some (([xXL] ++ inXL ++ [vXL])[k]'(by simp at hk ⊢; omega)) ∧
      M_rim.lab (M_rim.t0 ((Φ_XL.map embR)[k]'hk)) = some (([xXL] ++ inXL ++ [vXL])[k + 1]'(by simp at hk ⊢; omega)) := by
    intro k hk; have hk' : k < Φ_XL.length := by simpa using hk
    rw [List.getElem_map, hMr_t0, hMr_lab, hMr_lab]; exact hΦXL_st k hk'
  have hB_X : ∀ k (hk : k < (G0_X.map embR).length),
      M_rim.lab ((G0_X.map embR)[k]'hk) = some (([vXL] ++ inG0X ++ [vXR])[k]'(by simp at hk ⊢; omega)) ∧
      M_rim.lab (M_rim.t0 ((G0_X.map embR)[k]'hk)) = some (([vXL] ++ inG0X ++ [vXR])[k + 1]'(by simp at hk ⊢; omega)) := by
    intro k hk; have hk' : k < G0_X.length := by simpa using hk
    rw [List.getElem_map, hMr_t0, hMr_lab, hMr_lab]; exact hG0X_st k hk'
  have hC_X : ∀ k (hk : k < ((Φ_XR.map embR).reverse.map M_rim.t0).length),
      M_rim.lab (((Φ_XR.map embR).reverse.map M_rim.t0)[k]'hk) = some (([vXR] ++ inXR.reverse ++ [xXR])[k]'(by simp at hk ⊢; omega)) ∧
      M_rim.lab (M_rim.t0 (((Φ_XR.map embR).reverse.map M_rim.t0)[k]'hk)) = some (([vXR] ++ inXR.reverse ++ [xXR])[k + 1]'(by simp at hk ⊢; omega)) := by
    intro k hk; have hk' : k < Φ_XR.length := by simpa using hk
    simp only [List.getElem_map, List.getElem_reverse, List.length_map, hMr_t0, hMr_lab, T.valid.1.t0_t0]
    have hst := hΦXR_st (Φ_XR.length - 1 - k) (by omega)
    have hrev_eq : ([xXR] ++ inXR ++ [vXR]).reverse = [vXR] ++ inXR.reverse ++ [xXR] := by simp
    have hlen_f : ([xXR] ++ inXR ++ [vXR]).length = Φ_XR.length + 1 := by simp; omega
    constructor
    · rw [hst.2]; congr 1
      have h1 := List.getElem_reverse (l := [xXR] ++ inXR ++ [vXR]) (i := k) (by rw [List.length_reverse, hlen_f]; omega)
      simp only [hrev_eq] at h1
      rw [h1]; congr 1; omega
    · rw [hst.1]; congr 1
      have h1 := List.getElem_reverse (l := [xXR] ++ inXR ++ [vXR]) (i := k + 1) (by rw [List.length_reverse, hlen_f]; omega)
      simp only [hrev_eq] at h1
      rw [h1]; congr 1; omega
  have hD_X : ∀ k (hk : k < (rimX.reverse.map M_rim.t0).length),
      M_rim.lab ((rimX.reverse.map M_rim.t0)[k]'hk) = some (([xXR] ++ inX.reverse ++ [xXL])[k]'(by simp at hk ⊢; omega)) ∧
      M_rim.lab (M_rim.t0 ((rimX.reverse.map M_rim.t0)[k]'hk)) = some (([xXR] ++ inX.reverse ++ [xXL])[k + 1]'(by simp at hk ⊢; omega)) := by
    intro k hk; have hk' : k < rimX.length := by simpa using hk
    simp only [List.getElem_map, List.getElem_reverse, hMr_val.1.t0_t0]
    have hst := hrimX_props (rimX.length - 1 - k) (by omega)
    have hrev_eq : X_cut.reverse = [xXR] ++ inX.reverse ++ [xXL] := by rw [← hXcut_eq]; simp
    have hlen_c : X_cut.length = rimX.length + 1 := by
      change rimX.length = X_cut.length - 1 at hrimX_len0; omega
    constructor
    · rw [hst.2.2.1]; congr 1
      have h1 := List.getElem_reverse (l := X_cut) (i := k) (by rw [List.length_reverse, hlen_c]; omega)
      simp only [hrev_eq] at h1
      rw [h1]; congr 1; omega
    · rw [hst.2.1]; congr 1
      have h1 := List.getElem_reverse (l := X_cut) (i := k + 1) (by rw [List.length_reverse, hlen_c]; omega)
      simp only [hrev_eq] at h1
      rw [h1]; congr 1; omega
  have hA_Y : ∀ k (hk : k < (Φ_YR.map embR).length),
      M_rim.lab ((Φ_YR.map embR)[k]'hk) = some (([yYR] ++ inYR ++ [vYR])[k]'(by simp at hk ⊢; omega)) ∧
      M_rim.lab (M_rim.t0 ((Φ_YR.map embR)[k]'hk)) = some (([yYR] ++ inYR ++ [vYR])[k + 1]'(by simp at hk ⊢; omega)) := by
    intro k hk; have hk' : k < Φ_YR.length := by simpa using hk
    rw [List.getElem_map, hMr_t0, hMr_lab, hMr_lab]; exact hΦYR_st k hk'
  have hB_Y : ∀ k (hk : k < (G0_Y.map embR).length),
      M_rim.lab ((G0_Y.map embR)[k]'hk) = some (([vYR] ++ inG0Y ++ [vYL])[k]'(by simp at hk ⊢; omega)) ∧
      M_rim.lab (M_rim.t0 ((G0_Y.map embR)[k]'hk)) = some (([vYR] ++ inG0Y ++ [vYL])[k + 1]'(by simp at hk ⊢; omega)) := by
    intro k hk; have hk' : k < G0_Y.length := by simpa using hk
    rw [List.getElem_map, hMr_t0, hMr_lab, hMr_lab]; exact hG0Y_st k hk'
  have hC_Y : ∀ k (hk : k < ((Φ_YL.map embR).reverse.map M_rim.t0).length),
      M_rim.lab (((Φ_YL.map embR).reverse.map M_rim.t0)[k]'hk) = some (([vYL] ++ inYL.reverse ++ [yYL])[k]'(by simp at hk ⊢; omega)) ∧
      M_rim.lab (M_rim.t0 (((Φ_YL.map embR).reverse.map M_rim.t0)[k]'hk)) = some (([vYL] ++ inYL.reverse ++ [yYL])[k + 1]'(by simp at hk ⊢; omega)) := by
    intro k hk; have hk' : k < Φ_YL.length := by simpa using hk
    simp only [List.getElem_map, List.getElem_reverse, List.length_map, hMr_t0, hMr_lab, T.valid.1.t0_t0]
    have hst := hΦYL_st (Φ_YL.length - 1 - k) (by omega)
    have hrev_eq : ([yYL] ++ inYL ++ [vYL]).reverse = [vYL] ++ inYL.reverse ++ [yYL] := by simp
    have hlen_f : ([yYL] ++ inYL ++ [vYL]).length = Φ_YL.length + 1 := by simp; omega
    constructor
    · rw [hst.2]; congr 1
      have h1 := List.getElem_reverse (l := [yYL] ++ inYL ++ [vYL]) (i := k) (by rw [List.length_reverse, hlen_f]; omega)
      simp only [hrev_eq] at h1
      rw [h1]; congr 1; omega
    · rw [hst.1]; congr 1
      have h1 := List.getElem_reverse (l := [yYL] ++ inYL ++ [vYL]) (i := k + 1) (by rw [List.length_reverse, hlen_f]; omega)
      simp only [hrev_eq] at h1
      rw [h1]; congr 1; omega
  have hD_Y : ∀ k (hk : k < rimY_fwd.length),
      M_rim.lab (rimY_fwd[k]'hk) = some (([yYL] ++ inY.reverse ++ [yYR])[k]'(by simp at hk ⊢; omega)) ∧
      M_rim.lab (M_rim.t0 (rimY_fwd[k]'hk)) = some (([yYL] ++ inY.reverse ++ [yYR])[k + 1]'(by simp at hk ⊢; omega)) := by
    intro k hk; have hst := hrimY_props k hk
    have heq : [yYL] ++ inY.reverse ++ [yYR] = Y_cut_fwd := by simpa [inY] using hYcut_fwd_eq
    have hg1 : ([yYL] ++ inY.reverse ++ [yYR])[k]'(by simp at hk ⊢; omega) =
        Y_cut_fwd[k]'(by rw [← heq]; simp; omega) := by simp only [heq]
    have hg2 : ([yYL] ++ inY.reverse ++ [yYR])[k + 1]'(by simp at hk ⊢; omega) =
        Y_cut_fwd[k + 1]'(by rw [← heq]; simp; omega) := by simp only [heq]
    exact ⟨hst.2.1.trans (congrArg some hg1.symm), hst.2.2.1.trans (congrArg some hg2.symm)⟩
  obtain ⟨hΓX_cyc, hΓX_labs, hΓX_step⟩ := assemble_4arc_cycle hMr_val
    (by simp [hΦXL_len]) (by simp [hG0X_len]) (by simp [hΦXR_len]) (by simp [hrimX_len])
    hA_X hB_X hC_X hD_X hbdryX_nd
  obtain ⟨hΓY_cyc, hΓY_labs, hΓY_step⟩ := assemble_4arc_cycle hMr_val
    (by simp [hΦYR_len]) (by simp [hG0Y_len]) (by simp [hΦYL_len]) (by simp [hrimY_len])
    hA_Y hB_Y hC_Y hD_Y hbdryY_nd
  -- Step 7: Side flags `side_X`, `side_Y`, `hrim_not_X/Y`, `hrimX/Y_t1_adj`:
  let side_X := M_rim.t2 (rimX[0]'(by omega))
  let side_Y := M_rim.t2 (rimY_fwd[0]'(by omega))
  have hrimX_mem_ΓX : ∀ j (hj : j < rimX.length), M_rim.t0 (rimX[j]'hj) ∈ Γ_RecX := fun j hj =>
    List.mem_append_right _ (List.mem_map.mpr ⟨rimX[j]'hj, List.mem_reverse.mpr (List.getElem_mem hj), rfl⟩)
  have hrimY_mem_ΓY : ∀ j (hj : j < rimY_fwd.length), rimY_fwd[j]'hj ∈ Γ_RecY := fun j hj =>
    List.mem_append_right _ (List.getElem_mem hj)
  have hrim_not_X : ¬ onChosenSide M_rim.toMap Γ_RecX side_X r_rim := by
    intro h
    have hsf1 : M_rim.SameFaceSide Γ_RecX (M_rim.t0 (rimX[0]'(by omega))) r_rim :=
      (Map.sameFace_iff_eqvGen.mp ((hrimX_props 0 (by omega)).1.trans (M_rim.toMap.sameFace_t0 _)).symm).mono fun _ _ f => Or.inl f
    have hsf2 : M_rim.SameFaceSide Γ_RecX side_X (M_rim.t2 (M_rim.t0 (rimX[0]'(by omega)))) :=
      (Map.sameFace_iff_eqvGen.mp (by dsimp only [side_X]; rw [← hMr_val.1.t0_t2]; exact M_rim.toMap.sameFace_t0 _)).mono fun _ _ f => Or.inl f
    exact (M_rim.toMap.cycle_two_sides hMr_val.1 hMr_chi hΓX_cyc).2.1 _ (hrimX_mem_ΓX 0 (by omega))
      (Relation.EqvGen.trans _ _ _ hsf1 (Relation.EqvGen.trans _ _ _ h hsf2))
  have hrim_not_Y : ¬ onChosenSide M_rim.toMap Γ_RecY side_Y r_rim := by
    intro h
    have hsf1 : M_rim.SameFaceSide Γ_RecY (rimY_fwd[0]'(by omega)) r_rim :=
      (Map.sameFace_iff_eqvGen.mp (hrimY_props 0 (by omega)).1.symm).mono fun _ _ f => Or.inl f
    exact (M_rim.toMap.cycle_two_sides hMr_val.1 hMr_chi hΓY_cyc).2.1 _ (hrimY_mem_ΓY 0 (by omega))
      (Relation.EqvGen.trans _ _ _ hsf1 h)
  have hrimX_t1_adj : ∀ j (hj : j + 1 < rimX.length),
      M_rim.t1 (M_rim.t0 (rimX[j]'(Nat.lt_of_succ_lt hj))) = M_rim.t0 (M_rim.t0 (rimX[j + 1]'hj)) ∧
      M_rim.lab (M_rim.t0 (rimX[j]'(Nat.lt_of_succ_lt hj))) = some (inX[j]'(by omega)) ∧
      M_rim.SameFaceSide Γ_RecX (M_rim.t2 (M_rim.t0 (rimX[j]'(Nat.lt_of_succ_lt hj)))) side_X ∧
      M_rim.t0 (rimX[j + 1]'hj) ∈ Γ_RecX ∧ M_rim.t0 (rimX[j]'(Nat.lt_of_succ_lt hj)) ∈ Γ_RecX := by
    intro j hj
    have ht1_eq : M_rim.t1 (M_rim.t0 (rimX[j]'(Nat.lt_of_succ_lt hj))) = M_rim.t0 (M_rim.t0 (rimX[j + 1]'hj)) := by
      rw [hMr_val.1.t0_t0, ← hrimX_t1 j hj, hMr_val.1.t1_t1]
    have hlab_j : M_rim.lab (M_rim.t0 (rimX[j]'(Nat.lt_of_succ_lt hj))) =
        some (inX[j]'(by omega)) := by
      rw [(hrimX_props j (Nat.lt_of_succ_lt hj)).2.2.1]; congr 1
      change X_cut[j + 1]'(by rw [← hXcut_eq]; simp; omega) = inX[j]'(by omega)
      have h1 : X_cut[j + 1]'(by rw [← hXcut_eq]; simp; omega) = ([xXL] ++ inX ++ [xXR])[j + 1]'(by simp; omega) := by simp only [hXcut_eq]
      rw [h1, List.getElem_append_left (by simp; omega), List.getElem_append_right (by simp)]; simp
    have hside_j : M_rim.SameFaceSide Γ_RecX (M_rim.t2 (M_rim.t0 (rimX[j]'(Nat.lt_of_succ_lt hj)))) side_X := by
      have hnot_r : ¬ M_rim.SameFaceSide Γ_RecX (M_rim.t2 (M_rim.t0 (rimX[j]'(Nat.lt_of_succ_lt hj))))
          (M_rim.t0 (rimX[j]'(Nat.lt_of_succ_lt hj))) :=
        fun h => (M_rim.toMap.cycle_two_sides hMr_val.1 hMr_chi hΓX_cyc).2.1 _ (hrimX_mem_ΓX j _)
          (Relation.EqvGen.symm _ _ h)
      have hsf_r : M_rim.SameFaceSide Γ_RecX (M_rim.t0 (rimX[j]'(Nat.lt_of_succ_lt hj))) r_rim :=
        (Map.sameFace_iff_eqvGen.mp ((hrimX_props j _).1.trans (M_rim.toMap.sameFace_t0 _)).symm).mono fun _ _ f => Or.inl f
      have hsf_0 : M_rim.SameFaceSide Γ_RecX r_rim (M_rim.t0 (rimX[0]'(by omega))) :=
        (Map.sameFace_iff_eqvGen.mp ((hrimX_props 0 (by omega)).1.trans (M_rim.toMap.sameFace_t0 _))).mono fun _ _ f => Or.inl f
      have hsf_s : M_rim.SameFaceSide Γ_RecX (M_rim.t2 (M_rim.t0 (rimX[0]'(by omega)))) side_X :=
        (Map.sameFace_iff_eqvGen.mp (by dsimp only [side_X]; rw [← hMr_val.1.t0_t2]; exact (M_rim.toMap.sameFace_t0 _).symm)).mono fun _ _ f => Or.inl f
      rcases (M_rim.toMap.cycle_two_sides hMr_val.1 hMr_chi hΓX_cyc).2.2 _ (hrimX_mem_ΓX 0 (by omega))
          (M_rim.t2 (M_rim.t0 (rimX[j]'(Nat.lt_of_succ_lt hj)))) with h | h
      · exact (hnot_r (Relation.EqvGen.trans _ _ _ h (Relation.EqvGen.symm _ _ (Relation.EqvGen.trans _ _ _ hsf_r hsf_0)))).elim
      · exact Relation.EqvGen.trans _ _ _ h hsf_s
    exact ⟨ht1_eq, hlab_j, hside_j, hrimX_mem_ΓX (j + 1) hj, hrimX_mem_ΓX j _⟩
  have hrimY_t1_adj : ∀ j (hj : j + 1 < rimY_fwd.length),
      M_rim.t1 (rimY_fwd[j + 1]'hj) = M_rim.t0 (rimY_fwd[j]'(Nat.lt_of_succ_lt hj)) ∧
      M_rim.lab (rimY_fwd[j + 1]'hj) = some (inY.reverse[j]'(by rw [List.length_reverse]; omega)) ∧
      M_rim.SameFaceSide Γ_RecY (M_rim.t2 (rimY_fwd[j + 1]'hj)) side_Y ∧
      rimY_fwd[j]'(Nat.lt_of_succ_lt hj) ∈ Γ_RecY ∧ rimY_fwd[j + 1]'hj ∈ Γ_RecY := by
    intro j hj
    have hlab_j : M_rim.lab (rimY_fwd[j + 1]'hj) =
        some (inY.reverse[j]'(by rw [List.length_reverse]; omega)) := by
      rw [(hrimY_props (j + 1) hj).2.1]; congr 1
      have hlen_inY : inY.length = inY_fwd.length := List.length_reverse
      change Y_cut_fwd[j + 1]'(by rw [← hYcut_fwd_eq]; simp; omega) = inY.reverse[j]'(by rw [List.length_reverse]; omega)
      have h1 : Y_cut_fwd[j + 1]'(by rw [← hYcut_fwd_eq]; simp; omega) = ([yYL] ++ inY_fwd ++ [yYR])[j + 1]'(by simp; omega) := by
        simp only [hYcut_fwd_eq]
      rw [h1, List.getElem_append_left (by simp; omega),
          List.getElem_append_right (by simp)]
      simp [inY]
    have hside_j : M_rim.SameFaceSide Γ_RecY (M_rim.t2 (rimY_fwd[j + 1]'hj)) side_Y := by
      have hnot_r : ¬ M_rim.SameFaceSide Γ_RecY (M_rim.t2 (rimY_fwd[j + 1]'hj)) (rimY_fwd[j + 1]'hj) :=
        fun h => (M_rim.toMap.cycle_two_sides hMr_val.1 hMr_chi hΓY_cyc).2.1 _ (hrimY_mem_ΓY (j + 1) hj)
          (Relation.EqvGen.symm _ _ h)
      have hsf_r : M_rim.SameFaceSide Γ_RecY (rimY_fwd[j + 1]'hj) (rimY_fwd[0]'(by omega)) :=
        (Map.sameFace_iff_eqvGen.mp ((hrimY_props (j + 1) hj).1.symm.trans (hrimY_props 0 (by omega)).1)).mono fun _ _ f => Or.inl f
      rcases (M_rim.toMap.cycle_two_sides hMr_val.1 hMr_chi hΓY_cyc).2.2 _ (hrimY_mem_ΓY 0 (by omega))
          (M_rim.t2 (rimY_fwd[j + 1]'hj)) with h | h
      · exact (hnot_r (Relation.EqvGen.trans _ _ _ h (Relation.EqvGen.symm _ _ hsf_r))).elim
      · exact h
    exact ⟨hrimY_t1 j hj, hlab_j, hside_j, hrimY_mem_ΓY j _, hrimY_mem_ΓY (j + 1) hj⟩
  -- Step 8: Disjointness of sides (`hsides_disj`) and `hcenter_not_X/Y`:
  have hΓY_off_ΓX : ∀ w : Fin M_rim.F, M_rim.OnCycle Γ_RecY w →
      ¬ M_rim.OnCycle Γ_RecX w ∧ M_rim.SameFaceSide Γ_RecX w r_rim := by
    have hnot_on : ∀ w : Fin M_rim.F, M_rim.OnCycle Γ_RecY w → ¬ M_rim.OnCycle Γ_RecX w := by
      intro w ⟨cy, hcy, hsey⟩ ⟨cx, hcx, hsex⟩
      obtain ⟨qy, hqy, rfl⟩ := List.mem_iff_getElem.mp hcy
      obtain ⟨qx, hqx, rfl⟩ := List.mem_iff_getElem.mp hcx
      have hwy : ∃ u ∈ bdryY, M_rim.lab w = some u := by
        obtain ⟨⟨h1, hl1⟩, ⟨h2, hl2⟩⟩ := hΓY_step ⟨qy, hqy⟩
        rcases (M_rim.toMap.sameEdge_iff hMr_val.1).mp hsey with rfl | rfl | rfl | rfl
        · exact ⟨_, List.getElem_mem h1, hl1⟩
        · exact ⟨_, List.getElem_mem h2, hl2⟩
        · exact ⟨_, List.getElem_mem h1, (hMr_val.2.1 _).2.trans hl1⟩
        · rw [hMr_val.1.t0_t2]; exact ⟨_, List.getElem_mem h2, (hMr_val.2.1 _).2.trans hl2⟩
      have hwx : ∃ u ∈ bdryX, M_rim.lab w = some u := by
        obtain ⟨⟨h1, hl1⟩, ⟨h2, hl2⟩⟩ := hΓX_step ⟨qx, hqx⟩
        rcases (M_rim.toMap.sameEdge_iff hMr_val.1).mp hsex with rfl | rfl | rfl | rfl
        · exact ⟨_, List.getElem_mem h1, hl1⟩
        · exact ⟨_, List.getElem_mem h2, hl2⟩
        · exact ⟨_, List.getElem_mem h1, (hMr_val.2.1 _).2.trans hl1⟩
        · rw [hMr_val.1.t0_t2]; exact ⟨_, List.getElem_mem h2, (hMr_val.2.1 _).2.trans hl2⟩
      obtain ⟨uy, huy, hly⟩ := hwy; obtain ⟨ux, hux, hlx⟩ := hwx
      exact hbdry_disj ux hux ((Option.some.inj (hlx.symm.trans hly)) ▸ huy)
    have hall_Y0 : ∀ q (hq : q < Γ_RecY.length), M_rim.SameFaceSide Γ_RecX (Γ_RecY[q]'hq) (Γ_RecY[0]'hΓY_cyc.1) := by
      intro q; induction q with
      | zero => intro _; exact Relation.EqvGen.refl _
      | succ q ih =>
        intro hq; have hprev := ih (Nat.lt_of_succ_lt hq)
        have ht0 : M_rim.SameFaceSide Γ_RecX (M_rim.t0 (Γ_RecY[q]'(Nat.lt_of_succ_lt hq))) (Γ_RecY[q]'(Nat.lt_of_succ_lt hq)) :=
          Relation.EqvGen.rel _ _ (Or.inl (Or.inl (hMr_val.1.t0_t0 _).symm))
        obtain ⟨⟨h1, hl1⟩, _⟩ := hΓY_step ⟨q + 1, hq⟩
        obtain ⟨_, ⟨h2, hl2⟩⟩ := hΓY_step ⟨q, Nat.lt_of_succ_lt hq⟩
        have hmod : (q + 1) % Γ_RecY.length = q + 1 := Nat.mod_eq_of_lt hq
        have hl2' : M_rim.lab (M_rim.t0 (Γ_RecY[q]'(Nat.lt_of_succ_lt hq))) = some (bdryY[q + 1]'h1) := by
          dsimp only [Γ_RecY, bdryY] at hmod ⊢
          simpa only [Fin.getElem_fin, hmod] using hl2
        have hconn := cc_node_sameSide_off_bdry hMr_val hΓX_step _ _ _ hl1 hl2'
          (fun hX => hbdry_disj _ hX (List.getElem_mem h1))
        exact Relation.EqvGen.trans _ _ _ hconn (Relation.EqvGen.trans _ _ _ ht0 hprev)
    obtain ⟨q0, hq0, hq0_eq⟩ := List.mem_iff_getElem.mp (hrimY_mem_ΓY 0 (by omega))
    have hY0_rim : M_rim.SameFaceSide Γ_RecX (Γ_RecY[0]'hΓY_cyc.1) r_rim :=
      Relation.EqvGen.trans _ _ _ (Relation.EqvGen.symm _ _ (hall_Y0 q0 hq0))
        ((Map.sameFace_iff_eqvGen.mp (hq0_eq ▸ (hrimY_props 0 (by omega)).1.symm)).mono fun _ _ f => Or.inl f)
    intro w hw; refine ⟨hnot_on w hw, ?_⟩
    obtain ⟨c, hc, hse⟩ := hw; obtain ⟨q, hq, rfl⟩ := List.mem_iff_getElem.mp hc
    have hcw : M_rim.SameFaceSide Γ_RecX w (Γ_RecY[q]'hq) := by
      have hnot_c := hnot_on _ ⟨_, List.getElem_mem hq, M_rim.toMap.sameEdge_refl _⟩
      have hnot_t0 := hnot_on _ ⟨_, List.getElem_mem hq, M_rim.toMap.sameEdge_t0 _⟩
      rcases (M_rim.toMap.sameEdge_iff hMr_val.1).mp hse with rfl | rfl | rfl | rfl
      · exact Relation.EqvGen.refl _
      · exact Relation.EqvGen.rel _ _ (Or.inl (Or.inl (hMr_val.1.t0_t0 _).symm))
      · exact Relation.EqvGen.symm _ _ (Relation.EqvGen.rel _ _ (Or.inr ⟨rfl, hnot_c⟩))
      · rw [hMr_val.1.t0_t2]
        exact Relation.EqvGen.trans _ _ _
          (Relation.EqvGen.symm _ _ (Relation.EqvGen.rel _ _ (Or.inr ⟨rfl, hnot_t0⟩)))
          (Relation.EqvGen.rel _ _ (Or.inl (Or.inl (hMr_val.1.t0_t0 _).symm)))
    exact Relation.EqvGen.trans _ _ _ hcw (Relation.EqvGen.trans _ _ _ (hall_Y0 q hq) hY0_rim)
  have hΓX_off_ΓY : ∀ w : Fin M_rim.F, M_rim.OnCycle Γ_RecX w →
      ¬ M_rim.OnCycle Γ_RecY w ∧ M_rim.SameFaceSide Γ_RecY w r_rim := by
    have hall_X0 : ∀ q (hq : q < Γ_RecX.length), M_rim.SameFaceSide Γ_RecY (Γ_RecX[q]'hq) (Γ_RecX[0]'hΓX_cyc.1) := by
      intro q; induction q with
      | zero => intro _; exact Relation.EqvGen.refl _
      | succ q ih =>
        intro hq; have hprev := ih (Nat.lt_of_succ_lt hq)
        have ht0 : M_rim.SameFaceSide Γ_RecY (M_rim.t0 (Γ_RecX[q]'(Nat.lt_of_succ_lt hq))) (Γ_RecX[q]'(Nat.lt_of_succ_lt hq)) :=
          Relation.EqvGen.rel _ _ (Or.inl (Or.inl (hMr_val.1.t0_t0 _).symm))
        obtain ⟨⟨h1, hl1⟩, _⟩ := hΓX_step ⟨q + 1, hq⟩
        obtain ⟨_, ⟨h2, hl2⟩⟩ := hΓX_step ⟨q, Nat.lt_of_succ_lt hq⟩
        have hmod : (q + 1) % Γ_RecX.length = q + 1 := Nat.mod_eq_of_lt hq
        have hl2' : M_rim.lab (M_rim.t0 (Γ_RecX[q]'(Nat.lt_of_succ_lt hq))) = some (bdryX[q + 1]'h1) := by
          dsimp only [Γ_RecX, bdryX] at hmod ⊢
          simpa only [Fin.getElem_fin, hmod] using hl2
        have hconn := cc_node_sameSide_off_bdry hMr_val hΓY_step _ _ _ hl1 hl2'
          (fun hY => hbdry_disj _ (List.getElem_mem h1) hY)
        exact Relation.EqvGen.trans _ _ _ hconn (Relation.EqvGen.trans _ _ _ ht0 hprev)
    obtain ⟨q0, hq0, hq0_eq⟩ := List.mem_iff_getElem.mp (hrimX_mem_ΓX 0 (by omega))
    have hX0_rim : M_rim.SameFaceSide Γ_RecY (Γ_RecX[0]'hΓX_cyc.1) r_rim :=
      Relation.EqvGen.trans _ _ _ (Relation.EqvGen.symm _ _ (hall_X0 q0 hq0))
        ((Map.sameFace_iff_eqvGen.mp (hq0_eq ▸ ((hrimX_props 0 (by omega)).1.trans (M_rim.toMap.sameFace_t0 _)).symm)).mono fun _ _ f => Or.inl f)
    intro w hw; refine ⟨fun hY => (hΓY_off_ΓX w hY).1 hw, ?_⟩
    obtain ⟨c, hc, hse⟩ := hw; obtain ⟨q, hq, rfl⟩ := List.mem_iff_getElem.mp hc
    have hcw : M_rim.SameFaceSide Γ_RecY w (Γ_RecX[q]'hq) := by
      have hnot_c : ¬ M_rim.OnCycle Γ_RecY (Γ_RecX[q]'hq) := fun hY =>
        (hΓY_off_ΓX _ hY).1 ⟨_, List.getElem_mem hq, M_rim.toMap.sameEdge_refl _⟩
      have hnot_t0 : ¬ M_rim.OnCycle Γ_RecY (M_rim.t0 (Γ_RecX[q]'hq)) := fun hY =>
        (hΓY_off_ΓX _ hY).1 ⟨_, List.getElem_mem hq, M_rim.toMap.sameEdge_t0 _⟩
      rcases (M_rim.toMap.sameEdge_iff hMr_val.1).mp hse with rfl | rfl | rfl | rfl
      · exact Relation.EqvGen.refl _
      · exact Relation.EqvGen.rel _ _ (Or.inl (Or.inl (hMr_val.1.t0_t0 _).symm))
      · exact Relation.EqvGen.symm _ _ (Relation.EqvGen.rel _ _ (Or.inr ⟨rfl, hnot_c⟩))
      · rw [hMr_val.1.t0_t2]
        exact Relation.EqvGen.trans _ _ _
          (Relation.EqvGen.symm _ _ (Relation.EqvGen.rel _ _ (Or.inr ⟨rfl, hnot_t0⟩)))
          (Relation.EqvGen.rel _ _ (Or.inl (Or.inl (hMr_val.1.t0_t0 _).symm)))
    exact Relation.EqvGen.trans _ _ _ hcw (Relation.EqvGen.trans _ _ _ (hall_X0 q hq) hX0_rim)
  have hsides_disj : ∀ z : Fin M_rim.F,
      (onChosenSide M_rim.toMap Γ_RecX side_X z ∨ M_rim.OnCycle Γ_RecX z) →
      (onChosenSide M_rim.toMap Γ_RecY side_Y z ∨ M_rim.OnCycle Γ_RecY z) → False := by
    have honY_to_rimX : ∀ a b : Fin M_rim.F, M_rim.SameFaceSide Γ_RecY a b →
        onChosenSide M_rim.toMap Γ_RecY side_Y a → M_rim.SameFaceSide Γ_RecX a b := by
      intro a b h; induction h with
      | refl _ => intro _; exact Relation.EqvGen.refl _
      | symm _ _ hxy ih => intro hy; exact Relation.EqvGen.symm _ _ (ih (Relation.EqvGen.trans _ _ _ hxy hy))
      | trans _ _ _ h1 _ ih1 ih2 =>
        intro hx; exact Relation.EqvGen.trans _ _ _ (ih1 hx)
          (ih2 (Relation.EqvGen.trans _ _ _ (Relation.EqvGen.symm _ _ h1) hx))
      | rel x _ hxy =>
        intro hx; rcases hxy with hf | ⟨rfl, _⟩
        · exact Relation.EqvGen.rel _ _ (Or.inl hf)
        · exact Relation.EqvGen.rel _ _ (Or.inr ⟨rfl, fun hX =>
            hrim_not_Y (Relation.EqvGen.trans _ _ _ (Relation.EqvGen.symm _ _ (hΓX_off_ΓY x hX).2) hx)⟩)
    intro z hX hY
    have hz_rimX : M_rim.SameFaceSide Γ_RecX z r_rim := by
      rcases hY with hYs | hYc
      · exact Relation.EqvGen.trans _ _ _ (honY_to_rimX z side_Y hYs hYs)
          (hΓY_off_ΓX side_Y ⟨rimY_fwd[0]'(by omega), hrimY_mem_ΓY 0 (by omega), M_rim.toMap.sameEdge_t2 _⟩).2
      · exact (hΓY_off_ΓX z hYc).2
    rcases hX with hXs | hXc
    · exact hrim_not_X (Relation.EqvGen.trans _ _ _ (Relation.EqvGen.symm _ _ hz_rimX) hXs)
    · rcases hY with hYs | hYc
      · exact hrim_not_Y (Relation.EqvGen.trans _ _ _ (Relation.EqvGen.symm _ _ (hΓX_off_ΓY z hXc).2) hYs)
      · exact (hΓY_off_ΓX z hYc).1 hXc
  -- Helper: pick the `onDiskSide Γ0` flag of any edge `g` with `T.map.OnCycle Γ0 g`:
  have hdisk_side_of_onΓ0 : ∀ g : Fin T.map.F, T.map.OnCycle Γ0 g →
      ∃ w : Fin T.map.F, T.map.SameEdge g w ∧ T.onDiskSide Γ0 w := by
    intro g ⟨g0, hg0, hseg⟩
    rcases T.two_sides_dichotomy (T.fullTrace_isCycle hR (hN.grounded r0) (hN.avoids_center r0))
        (hN.separates r0) g with hd | ho
    · exact ⟨g, T.map.toMap.sameEdge_refl _, hd⟩
    · rcases T.two_sides_dichotomy (T.fullTrace_isCycle hR (hN.grounded r0) (hN.avoids_center r0))
          (hN.separates r0) (T.map.t2 g) with hd2 | ho2
      · exact ⟨T.map.t2 g, T.map.toMap.sameEdge_t2 _, hd2⟩
      · exfalso
        have htwo := T.map.toMap.cycle_two_sides T.valid.1 T.sphere
          (T.fullTrace_isCycle hR (hN.grounded r0) (hN.avoids_center r0))
        have hsame : T.map.SameFaceSide Γ0 g (T.map.t2 g) :=
          Relation.EqvGen.trans _ _ _ ho (Relation.EqvGen.symm _ _ ho2)
        have h1 : T.map.SameFaceSide Γ0 g0 (T.map.t0 g0) := Relation.EqvGen.rel _ _ (Or.inl (Or.inl rfl))
        have h2 : T.map.SameFaceSide Γ0 (T.map.t0 (T.map.t2 g0)) (T.map.t2 g0) :=
          Relation.EqvGen.rel _ _ (Or.inl (Or.inl (T.valid.1.t0_t0 _).symm))
        rcases (T.map.toMap.sameEdge_iff T.valid.1).mp hseg with h | h | h | h
        · subst h; exact htwo.2.1 g hg0 hsame
        · subst h; rw [← T.valid.1.t0_t2] at hsame
          exact htwo.2.1 g0 hg0 (Relation.EqvGen.trans _ _ _ h1 (Relation.EqvGen.trans _ _ _ hsame h2))
        · subst h; rw [T.valid.1.t2_t2] at hsame
          exact htwo.2.1 g0 hg0 (Relation.EqvGen.symm _ _ hsame)
        · subst h
          have ht2 : T.map.t2 (T.map.t0 (T.map.t2 g0)) = T.map.t0 g0 := by
            rw [← T.valid.1.t0_t2, T.valid.1.t2_t2]
          rw [ht2] at hsame
          exact htwo.2.1 g0 hg0 (Relation.EqvGen.trans _ _ _ h1 (Relation.EqvGen.trans _ _ _ (Relation.EqvGen.symm _ _ hsame) h2))
  have hlift_disk_X : ∀ a b : Fin T.map.F, T.map.SameFaceSide Γ0 a b → T.onDiskSide Γ0 a →
      M_rim.SameFaceSide Γ_RecX (embR a) (embR b) := by
    intro a b h; induction h with
    | refl _ => intro _; exact Relation.EqvGen.refl _
    | symm _ _ hxy ih => intro hy; exact Relation.EqvGen.symm _ _ (ih (Relation.EqvGen.trans _ _ _ hxy hy))
    | trans _ _ _ h1 _ ih1 ih2 =>
      intro hx; exact Relation.EqvGen.trans _ _ _ (ih1 hx)
        (ih2 (Relation.EqvGen.trans _ _ _ (Relation.EqvGen.symm _ _ h1) hx))
    | rel x _ hxy =>
      intro hx
      have hnot_out_x : ¬ T.map.SameFace T.outerFlag x := fun hsf =>
        hN.separates r0 (Relation.EqvGen.trans _ _ _ (Relation.EqvGen.symm _ _ hx)
          ((Map.sameFace_iff_eqvGen.mp hsf.symm).mono fun _ _ f => Or.inl f))
      rcases hxy with (rfl | rfl) | ⟨rfl, hnot_on0⟩
      · rw [← hMr_t0]; exact Relation.EqvGen.rel _ _ (Or.inl (Or.inl rfl))
      · have ht1 : M_rim.t1 (embR x) = embR (T.map.t1 x) := by
          have hfs := (hMr_unt (T.map.t0 x) (fun hsf => hnot_out_x (hsf.trans (T.map.toMap.sameFace_t0 x).symm))).1
          rw [← hMr_t0] at hfs; simpa only [Map.faceStep, hMr_val.1.t0_t0, T.valid.1.t0_t0] using hfs
        rw [← ht1]; exact Relation.EqvGen.rel _ _ (Or.inl (Or.inr rfl))
      · have hnot_onX : ¬ M_rim.OnCycle Γ_RecX (embR x) := by
          rintro ⟨c, hc, hse⟩; simp only [Γ_RecX, List.mem_append] at hc
          rcases hc with ((hc1 | hc2) | hc3) | hc4
          · obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hc1
            exact hN.separates r0 (Relation.EqvGen.trans _ _ _ (Relation.EqvGen.symm _ _ hx)
              (hΦXL_out g hg x ((hMr_se g x).mp hse)))
          · obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hc2
            obtain ⟨g0, hg0, hseg⟩ := hG0X_on_Γ0 g hg
            exact hnot_on0 ⟨g0, hg0, hseg.trans ((hMr_se g x).mp hse)⟩
          · obtain ⟨g1, hg1, rfl⟩ := List.mem_map.mp hc3
            obtain ⟨g, hg, rfl⟩ := List.mem_map.mp (List.mem_reverse.mp hg1)
            exact hN.separates r0 (Relation.EqvGen.trans _ _ _ (Relation.EqvGen.symm _ _ hx)
              (hΦXR_out g hg x ((hMr_se g x).mp ((M_rim.toMap.sameEdge_t0 (embR g)).trans hse))))
          · obtain ⟨g1, hg1, rfl⟩ := List.mem_map.mp hc4
            obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp (List.mem_reverse.mp hg1)
            obtain ⟨k, hk, hgk⟩ := (hrimX_props j hj).2.2.2
            exact hr_new k hk x (hgk ▸ (M_rim.toMap.sameEdge_t0 _).trans hse)
        rw [← hMr_t2]; exact Relation.EqvGen.rel _ _ (Or.inr ⟨rfl, hnot_onX⟩)
  have hlift_disk_Y : ∀ a b : Fin T.map.F, T.map.SameFaceSide Γ0 a b → T.onDiskSide Γ0 a →
      M_rim.SameFaceSide Γ_RecY (embR a) (embR b) := by
    intro a b h; induction h with
    | refl _ => intro _; exact Relation.EqvGen.refl _
    | symm _ _ hxy ih => intro hy; exact Relation.EqvGen.symm _ _ (ih (Relation.EqvGen.trans _ _ _ hxy hy))
    | trans _ _ _ h1 _ ih1 ih2 =>
      intro hx; exact Relation.EqvGen.trans _ _ _ (ih1 hx)
        (ih2 (Relation.EqvGen.trans _ _ _ (Relation.EqvGen.symm _ _ h1) hx))
    | rel x _ hxy =>
      intro hx
      have hnot_out_x : ¬ T.map.SameFace T.outerFlag x := fun hsf =>
        hN.separates r0 (Relation.EqvGen.trans _ _ _ (Relation.EqvGen.symm _ _ hx)
          ((Map.sameFace_iff_eqvGen.mp hsf.symm).mono fun _ _ f => Or.inl f))
      rcases hxy with (rfl | rfl) | ⟨rfl, hnot_on0⟩
      · rw [← hMr_t0]; exact Relation.EqvGen.rel _ _ (Or.inl (Or.inl rfl))
      · have ht1 : M_rim.t1 (embR x) = embR (T.map.t1 x) := by
          have hfs := (hMr_unt (T.map.t0 x) (fun hsf => hnot_out_x (hsf.trans (T.map.toMap.sameFace_t0 x).symm))).1
          rw [← hMr_t0] at hfs; simpa only [Map.faceStep, hMr_val.1.t0_t0, T.valid.1.t0_t0] using hfs
        rw [← ht1]; exact Relation.EqvGen.rel _ _ (Or.inl (Or.inr rfl))
      · have hnot_onY : ¬ M_rim.OnCycle Γ_RecY (embR x) := by
          rintro ⟨c, hc, hse⟩; simp only [Γ_RecY, List.mem_append] at hc
          rcases hc with ((hc1 | hc2) | hc3) | hc4
          · obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hc1
            exact hN.separates r0 (Relation.EqvGen.trans _ _ _ (Relation.EqvGen.symm _ _ hx)
              (hΦYR_out g hg x ((hMr_se g x).mp hse)))
          · obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hc2
            obtain ⟨g0, hg0, hseg⟩ := hG0Y_on_Γ0 g hg
            exact hnot_on0 ⟨g0, hg0, hseg.trans ((hMr_se g x).mp hse)⟩
          · obtain ⟨g1, hg1, rfl⟩ := List.mem_map.mp hc3
            obtain ⟨g, hg, rfl⟩ := List.mem_map.mp (List.mem_reverse.mp hg1)
            exact hN.separates r0 (Relation.EqvGen.trans _ _ _ (Relation.EqvGen.symm _ _ hx)
              (hΦYL_out g hg x ((hMr_se g x).mp ((M_rim.toMap.sameEdge_t0 (embR g)).trans hse))))
          · obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hc4
            obtain ⟨k, hk, hgk⟩ := (hrimY_props j hj).2.2.2
            exact hr_new k hk x (hgk ▸ hse)
        rw [← hMr_t2]; exact Relation.EqvGen.rel _ _ (Or.inr ⟨rfl, hnot_onY⟩)
  have hcenter_not_X : ¬ onChosenSide M_rim.toMap Γ_RecX side_X (embR T.centerFlag) := by
    let gY := G0_Y[0]'(by omega)
    obtain ⟨wY, hseY, hdY⟩ := hdisk_side_of_onΓ0 gY (hG0Y_on_Γ0 gY (List.getElem_mem _))
    have hctr_wY := hlift_disk_X T.centerFlag wY (Relation.EqvGen.symm _ _ hdY) (Relation.EqvGen.refl _)
    have hwY_onY : M_rim.OnCycle Γ_RecY (embR wY) :=
      ⟨embR gY, List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ (List.mem_map_of_mem (List.getElem_mem _)))),
        (hMr_se gY wY).mpr hseY⟩
    exact fun h => hrim_not_X (Relation.EqvGen.trans _ _ _
      (Relation.EqvGen.symm _ _ (Relation.EqvGen.trans _ _ _ hctr_wY (hΓY_off_ΓX _ hwY_onY).2)) h)
  have hcenter_not_Y : ¬ onChosenSide M_rim.toMap Γ_RecY side_Y (embR T.centerFlag) := by
    let gX := G0_X[0]'(by omega)
    obtain ⟨wX, hseX, hdX⟩ := hdisk_side_of_onΓ0 gX (hG0X_on_Γ0 gX (List.getElem_mem _))
    have hctr_wX := hlift_disk_Y T.centerFlag wX (Relation.EqvGen.symm _ _ hdX) (Relation.EqvGen.refl _)
    have hwX_onX : M_rim.OnCycle Γ_RecX (embR wX) :=
      ⟨embR gX, List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ (List.mem_map_of_mem (List.getElem_mem _)))),
        (hMr_se gX wX).mpr hseX⟩
    exact fun h => hrim_not_Y (Relation.EqvGen.trans _ _ _
      (Relation.EqvGen.symm _ _ (Relation.EqvGen.trans _ _ _ hctr_wX (hΓX_off_ΓY _ hwX_onX).2)) h)
  let rimData : RimMapData T := {
    M_rim := M_rim, embR := embR, r_rim := r_rim,
    hMr_val := hMr_val, hMr_chi := hMr_chi, hMr_node := hMr_node,
    hMr_lab := hMr_lab, hMr_t0 := hMr_t0, hMr_t2 := hMr_t2,
    hMr_sv := hMr_sv, hMr_se := hMr_se, hMr_unt := hMr_unt,
    hfl_r := hfl_r, hr_lab := hr_lab, hr_new := hr_new
  }
  exact ⟨{
    rim := rimData,
    xXL := xXL, xXR := xXR, yYL := yYL, yYR := yYR,
    vXL := vXL, vXR := vXR, vYL := vYL, vYR := vYR,
    inX := inX, inY := inY, inG0X := inG0X, inG0Y := inG0Y,
    inXL := inXL, inXR := inXR, inYR := inYR, inYL := inYL,
    hxXL := rfl, hxXR := rfl, hyYL := rfl, hyYR := rfl,
    hX_cut := hXcut_eq, hY_cut := hYcut_rev_eq,
    kXL := kXL, kXR := kXR, kYL := kYL, kYR := kYR,
    hkXL_lo := hkXL_lo, hkXL_hi := hkXL_hi, hkXR_lo := hkXR_lo, hkXR_hi := hkXR_hi,
    hkYL_lo := hkYL_lo, hkYL_hi := hkYL_hi, hkYR_lo := hkYR_lo, hkYR_hi := hkYR_hi,
    hkXL_lt := hkXL_lt, hkXR_lt := hkXR_lt, hkYL_lt := hkYL_lt, hkYR_lt := hkYR_lt,
    hvXL_eq := rfl, hvXR_eq := rfl, hvYL_eq := rfl, hvYR_eq := rfl,
    P_XL := P_XL, P_XR := P_XR, P_YL := P_YL, P_YR := P_YR,
    hPXL_eq := hPXL_eq, hPXR_eq := hPXR_eq, hPYL_eq := hPYL_eq, hPYR_eq := hPYR_eq,
    hnds_XL_sub := hndsXL_sub, hnds_XR_sub := hndsXR_sub,
    hnds_YL_sub := hndsYL_sub, hnds_YR_sub := hndsYR_sub,
    hnds_XL_iff := hndsXL_iff, hnds_XR_iff := hndsXR_iff,
    hnds_YL_iff := hndsYL_iff, hnds_YR_iff := hndsYR_iff,
    hG0X_iff := hG0X_iff, hG0Y_iff := hG0Y_iff,
    hall_nodup := hall_nodup,
    Φ_XL := Φ_XL, Φ_XR := Φ_XR, Φ_YL := Φ_YL, Φ_YR := Φ_YR,
    G0_X := G0_X, G0_Y := G0_Y, rimX := rimX, rimY_fwd := rimY_fwd,
    Γ_RecX := Γ_RecX, Γ_RecY := Γ_RecY, side_X := side_X, side_Y := side_Y,
    hΓX_eq := rfl, hΓY_eq := rfl,
    hΓX_cycle := hΓX_cyc, hΓY_cycle := hΓY_cyc,
    hΓX_labs := hΓX_labs, hΓY_labs := hΓY_labs,
    hΓX_step_labs := hΓX_step, hΓY_step_labs := hΓY_step,
    hrimX_len := hrimX_len, hrimY_len := hrimY_len,
    hrimX_t1_adj := hrimX_t1_adj, hrimY_t1_adj := hrimY_t1_adj,
    hsides_disj := hsides_disj,
    hcenter_not_X := hcenter_not_X, hcenter_not_Y := hcenter_not_Y,
    hrim_not_X := hrim_not_X, hrim_not_Y := hrim_not_Y,
    hG0X_on_Γ0 := hG0X_on_Γ0, hG0Y_on_Γ0 := hG0Y_on_Γ0,
    hΦ_cells := ⟨hΦXL_cells, hΦXR_cells, hΦYL_cells, hΦYR_cells⟩,
    hrimX_new := fun c hc z => by
      obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hc
      obtain ⟨k, hk, heq⟩ := (hrimX_props j hj).2.2.2
      exact heq.symm ▸ hr_new k hk z,
    hrimY_new := fun c hc z => by
      obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hc
      obtain ⟨k, hk, heq⟩ := (hrimY_props j hj).2.2.2
      exact heq.symm ▸ hr_new k hk z,
    hΦXL_len := hΦXL_len, hΦXR_len := hΦXR_len, hΦYL_len := hΦYL_len, hΦYR_len := hΦYR_len,
    hΦXL_st := hΦXL_st, hΦXR_st := hΦXR_st, hΦYL_st := hΦYL_st, hΦYR_st := hΦYR_st,
    hΦ_at := ⟨hΦXL_at, hΦXR_at, hΦYL_at, hΦYR_at⟩
  }⟩

end FlipRectsCtxBuild

end Wall

end MinorDecomp
