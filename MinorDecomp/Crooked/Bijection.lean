module

public import MinorDecomp.Crooked.CyclicOrder
public import Mathlib.GroupTheory.Perm.Basic
import Mathlib.Data.List.Perm.Basic
import Mathlib.Data.Sym.Sym2
import Mathlib.Logic.Equiv.List
import MinorDecomp.Wram.FastArithHook

/-!
# Crooked bijections on two consecutive ordered boundaries

This file proves the crooked-bijection characterization from Section 11, Subsection "Disjoint paths
with ordered ends", paragraph "Paths on allowed pairs" of M. Hajiaghayi
and M. JafariRaviz, *Graph Minor Decomposition in Almost-Linear Time* (version of November 27,
2026):

> For an integer `u` at least two, take two consecutive ordered boundary intervals
> `a_1, …, a_u, b_1, …, b_u`. Let `π` range over permutations of their indices. List those
> bijections `a_i ↦ b_{π(i)}` which avoid pairing the first vertex of either interval with the last
> vertex of the other. These are exactly the crooked bijections: a consecutive pair across the
> intervals can occur only at one of the two intervening gaps.

Main definitions:
* `pairEnds pairs`: the list of all endpoints of a list of pairs.
* `IsCrookedPairs Ω pairs`: no pair has consecutive ends among `pairEnds pairs` in `Ω`.
* `IsTwoBankPairing Ω pairs`: the endpoints are distinct and split across two disjoint segments of
  `Ω`, one per pair on each segment.
* `IsCrookedPairing Ω pairs`: `IsTwoBankPairing Ω pairs ∧ IsCrookedPairs Ω pairs`.
* `bijectionPairs a b π`: the list of pairs `(a i, b (π i))` for `i : Fin u`.

Main results:
* `crooked_bijection_iff`: for `u ≥ 2` and two consecutive ordered boundaries `a, b` in `Ω`,
  `IsCrookedPairs Ω (bijectionPairs a b π) ↔ π 0 ≠ u - 1 ∧ π (u - 1) ≠ 0`.
* `Transaction.isCrooked_bijection_iff`: the same characterization applied directly to
  `Transaction.IsCrooked` from `MinorDecomp/Statement/Society.lean`.
* `IsTwoBankPairing.exists_banks_perm`: every two-boundary pairing of order `m` arises from two
  consecutive ordered boundaries `a, b : Fin m → ℕ` and a bijection `π : Equiv.Perm (Fin m)`.
-/

namespace MinorDecomp

/-! ## Endpoint pairings and bridges to `Transaction` -/

/-- The list of all endpoints of a list of pairs. -/
@[expose] public def pairEnds (pairs : List (ℕ × ℕ)) : List ℕ :=
  pairs.flatMap fun p => [p.1, p.2]

/-- No pair in `pairs` has consecutive ends among `pairEnds pairs` in the cyclic order `Ω`. -/
@[expose] public def IsCrookedPairs (Ω : List ℕ) (pairs : List (ℕ × ℕ)) : Prop :=
  ∀ p ∈ pairs, ¬ ConsecutiveIn Ω (pairEnds pairs) p.1 p.2

/-- The pairs have pairwise distinct ends lying on two disjoint boundary segments of `Ω`, one on
each segment per pair. -/
@[expose] public def IsTwoBankPairing (Ω : List ℕ) (pairs : List (ℕ × ℕ)) : Prop :=
  (pairEnds pairs).Nodup ∧
  ∃ A B, IsSegment Ω A ∧ IsSegment Ω B ∧ Disjoint A B ∧
    ∀ p ∈ pairs, (p.1 ∈ A ∧ p.2 ∈ B) ∨ (p.1 ∈ B ∧ p.2 ∈ A)

/-- A crooked two-boundary pairing: distinct ends on two disjoint segments, with no consecutive
mates. -/
@[expose] public def IsCrookedPairing (Ω : List ℕ) (pairs : List (ℕ × ℕ)) : Prop :=
  IsTwoBankPairing Ω pairs ∧ IsCrookedPairs Ω pairs

/-- The pairing `a_i ↦ b_{π(i)}` for a bijection `π : Equiv.Perm (Fin u)`. -/
@[expose] public def bijectionPairs {u : ℕ} (a b : Fin u → ℕ) (π : Equiv.Perm (Fin u)) :
    List (ℕ × ℕ) :=
  List.ofFn fun i => (a i, b (π i))

public theorem mem_pairEnds_iff {pairs : List (ℕ × ℕ)} {v : ℕ} :
    v ∈ pairEnds pairs ↔ ∃ p ∈ pairs, v = p.1 ∨ v = p.2 := by
  simp [pairEnds]

public theorem length_pairEnds (pairs : List (ℕ × ℕ)) :
    (pairEnds pairs).length = 2 * pairs.length := by
  induction pairs with
  | nil => simp [pairEnds]
  | cons p ps ih => simp [pairEnds] at ih ⊢; omega

public theorem IsTwoBankPairing.mem_sites {Ω : List ℕ} {pairs : List (ℕ × ℕ)}
    (h : IsTwoBankPairing Ω pairs) {v : ℕ} (hv : v ∈ pairEnds pairs) : v ∈ Ω := by
  rcases h with ⟨_, A, B, hA, hB, _, hAB⟩
  rcases mem_pairEnds_iff.mp hv with ⟨p, hp, rfl | rfl⟩
  · rcases hAB p hp with ⟨h1, _⟩ | ⟨h1, _⟩
    · exact hA.mem_sites h1
    · exact hB.mem_sites h1
  · rcases hAB p hp with ⟨_, h2⟩ | ⟨_, h2⟩
    · exact hB.mem_sites h2
    · exact hA.mem_sites h2

public theorem IsTwoBankPairing.fst_ne_snd {Ω : List ℕ} {pairs : List (ℕ × ℕ)}
    (h : IsTwoBankPairing Ω pairs) {p : ℕ × ℕ} (hp : p ∈ pairs) : p.1 ≠ p.2 := by
  rcases h with ⟨_, A, B, _, _, hdisj, hAB⟩
  rcases hAB p hp with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · intro heq; exact Set.disjoint_left.mp hdisj h1 (heq ▸ h2)
  · intro heq; exact Set.disjoint_left.mp hdisj h2 (heq.symm ▸ h1)

/-! ## Bridges to `Transaction` in `MinorDecomp/Statement/Society.lean` -/

public theorem Transaction.pairEnds_eq_ends (T : Transaction) :
    pairEnds (T.paths.map fun P => (P.first, P.last)) = T.ends := by
  simp [pairEnds, Transaction.ends, List.flatMap_map]

public theorem Transaction.isCrooked_iff_isCrookedPairs (Ω : List ℕ) (T : Transaction) :
    T.IsCrooked Ω ↔ IsCrookedPairs Ω (T.paths.map fun P => (P.first, P.last)) := by
  simp [Transaction.IsCrooked, IsCrookedPairs, Transaction.pairEnds_eq_ends]

public theorem Transaction.IsTransactionIn.isTwoBankPairing {G : Graph} {V E : Set ℕ}
    {Ω : List ℕ} {T : Transaction} (hT : T.IsTransactionIn G V E Ω) :
    IsTwoBankPairing Ω (T.paths.map fun P => (P.first, P.last)) := by
  rcases hT with ⟨hpaths, hdisj_paths, A, B, hA, hB, hAB_disj, hAB⟩
  refine ⟨?_, A, B, hA, hB, hAB_disj, ?_⟩
  · rw [Transaction.pairEnds_eq_ends]
    -- Show `(T.paths.flatMap fun P => [P.first, P.last]).Nodup`
    have hfirst_mem : ∀ P ∈ T.paths, P.first ∈ P.verts := by
      intro P hP
      have hne := (hpaths P hP).1.1
      cases hv : P.verts with
      | nil => exact (hne hv).elim
      | cons x xs => simp [Path.first, hv]
    have hlast_mem : ∀ P ∈ T.paths, P.last ∈ P.verts := by
      intro P hP
      have hne := (hpaths P hP).1.1
      unfold Path.last
      generalize P.verts = vs at hne ⊢
      induction vs using List.reverseRecOn with
      | nil => exact (hne rfl).elim
      | append_singleton xs x _ => simp
    have hne_ends : ∀ P ∈ T.paths, P.first ≠ P.last := by
      intro P hP heq
      rcases hAB P hP with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact Set.disjoint_left.mp hAB_disj h1 (heq ▸ h2)
      · exact Set.disjoint_left.mp hAB_disj h2 (heq.symm ▸ h1)
    rw [Transaction.ends, List.nodup_flatMap]
    refine ⟨fun P hP => by simp [hne_ends P hP], ?_⟩
    rw [List.pairwise_iff_getElem]
    intro i j hi hj hij x hx hy
    have hxi : x ∈ T.paths[i].verts := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl
      · exact hfirst_mem _ (List.getElem_mem hi)
      · exact hlast_mem _ (List.getElem_mem hi)
    have hxj : x ∈ T.paths[j].verts := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
      rcases hy with rfl | rfl
      · exact hfirst_mem _ (List.getElem_mem hj)
      · exact hlast_mem _ (List.getElem_mem hj)
    exact hdisj_paths ⟨i, hi⟩ ⟨j, hj⟩ (by simp [Fin.ext_iff]; omega) x hxi hxj
  · intro p hp
    rcases List.mem_map.mp hp with ⟨P, hP, rfl⟩
    exact hAB P hP

public theorem Transaction.IsTransactionIn.isCrookedPairing {G : Graph} {V E : Set ℕ}
    {Ω : List ℕ} {T : Transaction} (hT : T.IsTransactionIn G V E Ω) (hC : T.IsCrooked Ω) :
    IsCrookedPairing Ω (T.paths.map fun P => (P.first, P.last)) :=
  ⟨hT.isTwoBankPairing, (Transaction.isCrooked_iff_isCrookedPairs Ω T).mp hC⟩

/-! ## Invariance under unordered-pair permutations and reversing `Ω` -/

private theorem consecutiveIn_symm {Ω ends : List ℕ} {x y : ℕ} :
    ConsecutiveIn Ω ends x y ↔ ConsecutiveIn Ω ends y x := by
  unfold ConsecutiveIn; exact or_comm

private theorem consecutiveIn_congr_ends {Ω ends₁ ends₂ : List ℕ}
    (h : ∀ z, z ∈ ends₁ ↔ z ∈ ends₂) (x y : ℕ) :
    ConsecutiveIn Ω ends₁ x y ↔ ConsecutiveIn Ω ends₂ x y := by
  unfold ConsecutiveIn
  simp only [h]

private theorem pairEnds_perm_of_sym2_perm {pairs₁ pairs₂ : List (ℕ × ℕ)}
    (h : (pairs₁.map fun p => s(p.1, p.2)).Perm (pairs₂.map fun p => s(p.1, p.2))) :
    (pairEnds pairs₁).Perm (pairEnds pairs₂) := by
  -- Prove by induction on `pairs₁`
  induction pairs₁ generalizing pairs₂ with
  | nil =>
    have hnil : pairs₂ = [] := by
      have := h.length_eq
      simp at this
      exact List.eq_nil_of_length_eq_zero this.symm
    subst hnil; exact List.Perm.refl _
  | cons p ps ih =>
    have hmem : s(p.1, p.2) ∈ pairs₂.map fun q => s(q.1, q.2) :=
      h.subset (by simp)
    rcases List.mem_map.mp hmem with ⟨q, hq, hqp⟩
    rcases List.append_of_mem hq with ⟨l₁, l₂, rfl⟩
    have hperm_rest : (ps.map fun r => s(r.1, r.2)).Perm ((l₁ ++ l₂).map fun r => s(r.1, r.2)) := by
      have h1 : (p :: ps).map (fun r => s(r.1, r.2)) = s(p.1, p.2) :: ps.map (fun r => s(r.1, r.2)) := rfl
      have h2 : ((l₁ ++ q :: l₂).map fun r => s(r.1, r.2)).Perm
          (s(q.1, q.2) :: (l₁ ++ l₂).map fun r => s(r.1, r.2)) := by
        simp only [List.map_append, List.map_cons]
        exact List.perm_middle
      have h3 : (s(p.1, p.2) :: ps.map fun r => s(r.1, r.2)).Perm
          (s(p.1, p.2) :: (l₁ ++ l₂).map fun r => s(r.1, r.2)) :=
        h1 ▸ (h.trans (hqp ▸ h2))
      exact (List.perm_cons _).mp h3
    have hih := ih hperm_rest
    have hpair : ([p.1, p.2] : List ℕ).Perm [q.1, q.2] := by
      rw [Sym2.eq_iff] at hqp
      rcases hqp with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rw [h1, h2]
      · rw [h1, h2]; exact List.Perm.swap _ _ []
    have hsplit2 : (pairEnds (l₁ ++ q :: l₂)).Perm ([q.1, q.2] ++ pairEnds (l₁ ++ l₂)) := by
      simp only [pairEnds, List.flatMap_append, List.flatMap_cons]
      exact (List.perm_append_comm_assoc [q.1, q.2] (l₁.flatMap fun p => [p.1, p.2])
        (l₂.flatMap fun p => [p.1, p.2])).symm
    have hsplit1 : pairEnds (p :: ps) = [p.1, p.2] ++ pairEnds ps := rfl
    rw [hsplit1]
    exact (hpair.append hih).trans hsplit2.symm

/-- `IsCrookedPairs` depends only on the multiset (in fact, set) of unordered pairs. -/
public theorem IsCrookedPairs.of_unordered_perm {Ω : List ℕ} {pairs₁ pairs₂ : List (ℕ × ℕ)}
    (h : (pairs₁.map fun p => s(p.1, p.2)).Perm (pairs₂.map fun p => s(p.1, p.2))) :
    IsCrookedPairs Ω pairs₁ ↔ IsCrookedPairs Ω pairs₂ := by
  have hends : ∀ z, z ∈ pairEnds pairs₁ ↔ z ∈ pairEnds pairs₂ :=
    fun z => (pairEnds_perm_of_sym2_perm h).mem_iff
  suffices hdir : ∀ (l₁ l₂ : List (ℕ × ℕ)),
      (l₁.map fun p => s(p.1, p.2)).Perm (l₂.map fun p => s(p.1, p.2)) →
      (∀ z, z ∈ pairEnds l₁ ↔ z ∈ pairEnds l₂) →
      IsCrookedPairs Ω l₁ → IsCrookedPairs Ω l₂ by
    exact ⟨hdir pairs₁ pairs₂ h hends, hdir pairs₂ pairs₁ h.symm (fun z => (hends z).symm)⟩
  intro l₁ l₂ hperm he hc p hp
  have hmem : s(p.1, p.2) ∈ l₁.map fun q => s(q.1, q.2) :=
    hperm.symm.subset (List.mem_map.mpr ⟨p, hp, rfl⟩)
  rcases List.mem_map.mp hmem with ⟨q, hq, hqp⟩
  rw [← consecutiveIn_congr_ends he]
  rw [Sym2.eq_iff] at hqp
  rcases hqp with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rw [← h1, ← h2]; exact hc q hq
  · rw [← h1, ← h2, consecutiveIn_symm]; exact hc q hq

/-- `IsTwoBankPairing` is preserved by permuting pairs and swapping the ends of any pair. -/
public theorem IsTwoBankPairing.of_unordered_perm {Ω : List ℕ} {pairs₁ pairs₂ : List (ℕ × ℕ)}
    (h : (pairs₁.map fun p => s(p.1, p.2)).Perm (pairs₂.map fun p => s(p.1, p.2))) :
    IsTwoBankPairing Ω pairs₁ ↔ IsTwoBankPairing Ω pairs₂ := by
  have hpe := pairEnds_perm_of_sym2_perm h
  suffices hdir : ∀ (l₁ l₂ : List (ℕ × ℕ)),
      (l₁.map fun p => s(p.1, p.2)).Perm (l₂.map fun p => s(p.1, p.2)) →
      (pairEnds l₁).Perm (pairEnds l₂) →
      IsTwoBankPairing Ω l₁ → IsTwoBankPairing Ω l₂ by
    exact ⟨hdir pairs₁ pairs₂ h hpe, hdir pairs₂ pairs₁ h.symm hpe.symm⟩
  intro l₁ l₂ hperm hpe' ⟨hnd, A, B, hA, hB, hdisj, hAB⟩
  refine ⟨hpe'.nodup_iff.mp hnd, A, B, hA, hB, hdisj, fun p hp => ?_⟩
  have hmem : s(p.1, p.2) ∈ l₁.map fun q => s(q.1, q.2) :=
    hperm.symm.subset (List.mem_map.mpr ⟨p, hp, rfl⟩)
  rcases List.mem_map.mp hmem with ⟨q, hq, hqp⟩
  rw [Sym2.eq_iff] at hqp
  rcases hAB q hq with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rcases hqp with ⟨ha, hb⟩ | ⟨ha, hb⟩
    · left; rw [← ha, ← hb]; exact ⟨h1, h2⟩
    · right; rw [← ha, ← hb]; exact ⟨h2, h1⟩
  · rcases hqp with ⟨ha, hb⟩ | ⟨ha, hb⟩
    · right; rw [← ha, ← hb]; exact ⟨h1, h2⟩
    · left; rw [← ha, ← hb]; exact ⟨h2, h1⟩

public theorem IsCrookedPairing.of_unordered_perm {Ω : List ℕ} {pairs₁ pairs₂ : List (ℕ × ℕ)}
    (h : (pairs₁.map fun p => s(p.1, p.2)).Perm (pairs₂.map fun p => s(p.1, p.2))) :
    IsCrookedPairing Ω pairs₁ ↔ IsCrookedPairing Ω pairs₂ :=
  and_congr (IsTwoBankPairing.of_unordered_perm h) (IsCrookedPairs.of_unordered_perm h)

public theorem IsTwoBankPairing.reverse_iff {Ω : List ℕ} {pairs : List (ℕ × ℕ)} :
    IsTwoBankPairing Ω.reverse pairs ↔ IsTwoBankPairing Ω pairs := by
  unfold IsTwoBankPairing
  simp only [isSegment_reverse_iff]

public theorem IsCrookedPairing.reverse_iff {Ω : List ℕ} (hΩ : Ω.Nodup) {pairs : List (ℕ × ℕ)} :
    IsCrookedPairing Ω.reverse pairs ↔ IsCrookedPairing Ω pairs := by
  unfold IsCrookedPairing
  constructor
  · rintro ⟨htb, hc⟩
    have htb' : IsTwoBankPairing Ω pairs := IsTwoBankPairing.reverse_iff.mp htb
    refine ⟨htb', fun p hp => ?_⟩
    have h1 := htb'.mem_sites (mem_pairEnds_iff.mpr ⟨p, hp, Or.inl rfl⟩)
    have h2 := htb'.mem_sites (mem_pairEnds_iff.mpr ⟨p, hp, Or.inr rfl⟩)
    have hne := htb'.fst_ne_snd hp
    rw [← consecutiveIn_reverse_iff hΩ (fun z hz => htb'.mem_sites hz) h1 h2 hne]
    exact hc p hp
  · rintro ⟨htb, hc⟩
    have htb' : IsTwoBankPairing Ω.reverse pairs := IsTwoBankPairing.reverse_iff.mpr htb
    refine ⟨htb', fun p hp => ?_⟩
    have h1 := htb.mem_sites (mem_pairEnds_iff.mpr ⟨p, hp, Or.inl rfl⟩)
    have h2 := htb.mem_sites (mem_pairEnds_iff.mpr ⟨p, hp, Or.inr rfl⟩)
    have hne := htb.fst_ne_snd hp
    rw [consecutiveIn_reverse_iff hΩ (fun z hz => htb.mem_sites hz) h1 h2 hne]
    exact hc p hp

/-! ## Crooked bijections on two consecutive ordered boundaries -/

private theorem mem_pairEnds_bijectionPairs_iff {u : ℕ} (a b : Fin u → ℕ)
    (π : Equiv.Perm (Fin u)) (z : ℕ) :
    z ∈ pairEnds (bijectionPairs a b π) ↔ z ∈ List.ofFn a ++ List.ofFn b := by
  rw [mem_pairEnds_iff, List.mem_append, List.mem_ofFn, List.mem_ofFn]
  simp only [bijectionPairs, List.mem_ofFn]
  constructor
  · rintro ⟨_, ⟨i, rfl⟩, rfl | rfl⟩
    · left; exact ⟨i, rfl⟩
    · right; exact ⟨π i, rfl⟩
  · rintro (⟨i, rfl⟩ | ⟨j, rfl⟩)
    · exact ⟨(a i, b (π i)), ⟨i, rfl⟩, Or.inl rfl⟩
    · exact ⟨(a (π.symm j), b j), ⟨π.symm j, by simp⟩, Or.inr rfl⟩

/-- Every bijection `a_i ↦ b_{π(i)}` between two consecutive ordered boundaries is a two-boundary
pairing. -/
public theorem isTwoBankPairing_bijection {u : ℕ} {Ω : List ℕ} (hΩ : Ω.Nodup)
    (a b : Fin u → ℕ) (hord : CyclicSublist (List.ofFn a ++ List.ofFn b) Ω)
    (π : Equiv.Perm (Fin u)) :
    IsTwoBankPairing Ω (bijectionPairs a b π) := by
  have hxs_nodup : (List.ofFn a ++ List.ofFn b).Nodup := hord.nodup hΩ
  have hlen : (pairEnds (bijectionPairs a b π)).length = (List.ofFn a ++ List.ofFn b).length := by
    simp [length_pairEnds, bijectionPairs]; omega
  have hnd : (pairEnds (bijectionPairs a b π)).Nodup := by
    have ⟨hnd_a, hnd_b, hdisj_ab⟩ := List.nodup_append.mp hxs_nodup
    have ha_inj : Function.Injective a := fun i j hij => by
      have hi : i.1 < (List.ofFn a).length := by simp
      have hj : j.1 < (List.ofFn a).length := by simp
      have hget : (List.ofFn a)[i.1]'hi = (List.ofFn a)[j.1]'hj := by simpa using hij
      exact Fin.ext ((List.Nodup.getElem_inj_iff hnd_a).mp hget)
    have hb_inj : Function.Injective b := fun i j hij => by
      have hi : i.1 < (List.ofFn b).length := by simp
      have hj : j.1 < (List.ofFn b).length := by simp
      have hget : (List.ofFn b)[i.1]'hi = (List.ofFn b)[j.1]'hj := by simpa using hij
      exact Fin.ext ((List.Nodup.getElem_inj_iff hnd_b).mp hget)
    have hab_ne : ∀ i j : Fin u, a i ≠ b j := fun i j =>
      hdisj_ab _ (List.mem_ofFn.mpr ⟨i, rfl⟩) _ (List.mem_ofFn.mpr ⟨j, rfl⟩)
    rw [pairEnds, List.nodup_flatMap]
    refine ⟨fun p hp => ?_, ?_⟩
    · rcases List.mem_ofFn.mp hp with ⟨i, rfl⟩
      simp [hab_ne i (π i)]
    · rw [List.pairwise_iff_getElem]
      intro i j hi hj hij x hx hy
      have hi' : i < u := by simpa [bijectionPairs] using hi
      have hj' : j < u := by simpa [bijectionPairs] using hj
      simp only [bijectionPairs, List.getElem_ofFn, List.mem_cons, List.not_mem_nil,
        or_false] at hx hy
      rcases hx with rfl | rfl <;> rcases hy with heq | heq
      · exact (Nat.ne_of_lt hij) (congrArg Fin.val (ha_inj heq))
      · exact hab_ne ⟨i, hi'⟩ (π ⟨j, hj'⟩) heq
      · exact hab_ne ⟨j, hj'⟩ (π ⟨i, hi'⟩) heq.symm
      · exact (Nat.ne_of_lt hij) (congrArg Fin.val (π.injective (hb_inj heq)))
  rcases hord.exists_disjoint_segments hΩ with ⟨A, B, hA, hB, hdisj, hmemA, hmemB⟩
  refine ⟨hnd, A, B, hA, hB, hdisj, fun p hp => ?_⟩
  rcases List.mem_ofFn.mp hp with ⟨i, rfl⟩
  left
  exact ⟨hmemA _ (List.mem_ofFn.mpr ⟨i, rfl⟩), hmemB _ (List.mem_ofFn.mpr ⟨π i, rfl⟩)⟩

/-- **Crooked bijections** (Section 11, Subsection "Disjoint paths with ordered ends", paragraph
"Paths on allowed pairs"):

> For an integer `u` at least two, take two consecutive ordered boundary intervals
> `a_1, …, a_u, b_1, …, b_u`. Let `π` range over permutations of their indices. List those
> bijections `a_i ↦ b_{π(i)}` which avoid pairing the first vertex of either interval with the last
> vertex of the other. These are exactly the crooked bijections: a consecutive pair across the
> intervals can occur only at one of the two intervening gaps.

In 0-indexed `Fin u`, the two extremes are `0` and `u - 1`. -/
public theorem crooked_bijection_iff {u : ℕ} (hu : 2 ≤ u) {Ω : List ℕ} (hΩ : Ω.Nodup)
    (a b : Fin u → ℕ) (hord : CyclicSublist (List.ofFn a ++ List.ofFn b) Ω)
    (π : Equiv.Perm (Fin u)) :
    IsCrookedPairs Ω (bijectionPairs a b π) ↔
      π ⟨0, by omega⟩ ≠ ⟨u - 1, by omega⟩ ∧ π ⟨u - 1, by omega⟩ ≠ ⟨0, by omega⟩ := by
  set xs := List.ofFn a ++ List.ofFn b
  have hxs_nodup : xs.Nodup := hord.nodup hΩ
  have hxs_len : xs.length = 2 * u := by simp [xs]; omega
  have hmem_a : ∀ i : Fin u, a i ∈ xs := fun i =>
    List.mem_append_left _ (List.mem_ofFn.mpr ⟨i, rfl⟩)
  have hmem_b : ∀ j : Fin u, b j ∈ xs := fun j =>
    List.mem_append_right _ (List.mem_ofFn.mpr ⟨j, rfl⟩)
  have hidx_a : ∀ i : Fin u, xs.idxOf (a i) = i.1 := by
    intro i
    have hlt : i.1 < xs.length := by omega
    have hget : xs[i.1]'hlt = a i := by
      simp [xs, List.getElem_append_left (show i.1 < (List.ofFn a).length by simp)]
    rw [← hget, List.Nodup.idxOf_getElem hxs_nodup i.1 hlt]
  have hidx_b : ∀ j : Fin u, xs.idxOf (b j) = u + j.1 := by
    intro j
    have hlt : u + j.1 < xs.length := by omega
    have hget : xs[u + j.1]'hlt = b j := by
      simp [xs, List.getElem_append_right (show (List.ofFn a).length ≤ u + j.1 by simp)]
    rw [← hget, List.Nodup.idxOf_getElem hxs_nodup (u + j.1) hlt]
  have hne_ab : ∀ i j : Fin u, a i ≠ b j := by
    intro i j heq
    have := congrArg xs.idxOf heq
    rw [hidx_a i, hidx_b j] at this
    omega
  have hconsec : ∀ i : Fin u,
      ConsecutiveIn Ω (pairEnds (bijectionPairs a b π)) (a i) (b (π i)) ↔
        (i.1 = u - 1 ∧ (π i).1 = 0) ∨ (i.1 = 0 ∧ (π i).1 = u - 1) := by
    intro i
    rw [hord.consecutiveIn_iff hΩ (mem_pairEnds_bijectionPairs_iff a b π) (hmem_a i) (hmem_b (π i)),
      consecutiveIn_self_iff hxs_nodup (hmem_a i) (hmem_b (π i)) (hne_ab i (π i)),
      hidx_a i, hidx_b (π i), hxs_len]
    have hi : i.1 < u := i.2
    have hj : (π i).1 < u := (π i).2
    have h1 : (i.1 + 1) % (2 * u) = i.1 + 1 := Nat.mod_eq_of_lt (by omega)
    rw [h1]
    constructor
    · rintro (h | h)
      · left; omega
      · right
        by_cases hlt : u + (π i).1 + 1 < 2 * u
        · rw [Nat.mod_eq_of_lt hlt] at h; omega
        · have htop : u + (π i).1 + 1 = 2 * u := by omega
          rw [htop, Nat.mod_self] at h
          omega
    · rintro (⟨h1', h2'⟩ | ⟨h1', h2'⟩)
      · left; omega
      · right
        have htop : u + (π i).1 + 1 = 2 * u := by omega
        rw [htop, Nat.mod_self, h1']
  unfold IsCrookedPairs
  constructor
  · intro hall
    constructor
    · intro heq
      have hmem : (a ⟨0, by omega⟩, b (π ⟨0, by omega⟩)) ∈ bijectionPairs a b π :=
        List.mem_ofFn.mpr ⟨⟨0, by omega⟩, rfl⟩
      apply hall _ hmem
      rw [hconsec ⟨0, by omega⟩]
      right
      exact ⟨rfl, by rw [heq]⟩
    · intro heq
      have hmem : (a ⟨u - 1, by omega⟩, b (π ⟨u - 1, by omega⟩)) ∈ bijectionPairs a b π :=
        List.mem_ofFn.mpr ⟨⟨u - 1, by omega⟩, rfl⟩
      apply hall _ hmem
      rw [hconsec ⟨u - 1, by omega⟩]
      left
      exact ⟨rfl, by rw [heq]⟩
  · rintro ⟨h0, hu'⟩ p hp
    rcases List.mem_ofFn.mp hp with ⟨i, rfl⟩
    rw [hconsec i]
    rintro (⟨hi, hpi⟩ | ⟨hi, hpi⟩)
    · apply hu'
      ext
      have hi' : i = ⟨u - 1, by omega⟩ := Fin.ext hi
      rw [← hi', hpi]
    · apply h0
      ext
      have hi' : i = ⟨0, by omega⟩ := Fin.ext hi
      rw [← hi', hpi]

/-- Combined characterization for `IsCrookedPairing`: a bijection between two consecutive ordered
boundaries gives a crooked two-boundary pairing iff `π 0 ≠ u - 1` and `π (u - 1) ≠ 0`. -/
public theorem isCrookedPairing_bijection_iff {u : ℕ} (hu : 2 ≤ u) {Ω : List ℕ} (hΩ : Ω.Nodup)
    (a b : Fin u → ℕ) (hord : CyclicSublist (List.ofFn a ++ List.ofFn b) Ω)
    (π : Equiv.Perm (Fin u)) :
    IsCrookedPairing Ω (bijectionPairs a b π) ↔
      π ⟨0, by omega⟩ ≠ ⟨u - 1, by omega⟩ ∧ π ⟨u - 1, by omega⟩ ≠ ⟨0, by omega⟩ := by
  constructor
  · intro h; exact (crooked_bijection_iff hu hΩ a b hord π).mp h.2
  · intro h; exact ⟨isTwoBankPairing_bijection hΩ a b hord π,
      (crooked_bijection_iff hu hΩ a b hord π).mpr h⟩

/-- The crooked-bijection characterization applied directly to `Transaction.IsCrooked`. -/
public theorem Transaction.isCrooked_bijection_iff {u : ℕ} (hu : 2 ≤ u) {Ω : List ℕ} (hΩ : Ω.Nodup)
    (a b : Fin u → ℕ) (hord : CyclicSublist (List.ofFn a ++ List.ofFn b) Ω)
    (π : Equiv.Perm (Fin u)) (T : Transaction)
    (hT : (T.paths.map fun P => s(P.first, P.last)).Perm
      ((bijectionPairs a b π).map fun p => s(p.1, p.2))) :
    T.IsCrooked Ω ↔
      π ⟨0, by omega⟩ ≠ ⟨u - 1, by omega⟩ ∧ π ⟨u - 1, by omega⟩ ≠ ⟨0, by omega⟩ := by
  have hmap : ((T.paths.map fun P => (P.first, P.last)).map fun p => s(p.1, p.2)).Perm
      ((bijectionPairs a b π).map fun p => s(p.1, p.2)) := by
    rw [List.map_map]; exact hT
  rw [Transaction.isCrooked_iff_isCrookedPairs, IsCrookedPairs.of_unordered_perm hmap,
    crooked_bijection_iff hu hΩ a b hord π]

/-! ## Extracting consecutive ordered boundaries and a bijection from any two-boundary pairing -/

/-- Any two-boundary pairing `pairs` on `Ω` (`Ω.Nodup`) can be represented by two consecutive
ordered boundaries `a, b : Fin pairs.length → ℕ`, a bijection `π : Equiv.Perm (Fin pairs.length)`,
and an indexing `e : Fin pairs.length ≃ Fin pairs.length` matching each pair `pairs[k]` with
`{a (e k), b (π (e k))}`. -/
public theorem IsTwoBankPairing.exists_banks_perm {Ω : List ℕ} (hΩ : Ω.Nodup)
    {pairs : List (ℕ × ℕ)} (h : IsTwoBankPairing Ω pairs) :
    ∃ (a b : Fin pairs.length → ℕ) (π : Equiv.Perm (Fin pairs.length))
      (e : Fin pairs.length ≃ Fin pairs.length),
      CyclicSublist (List.ofFn a ++ List.ofFn b) Ω ∧
      ∀ k : Fin pairs.length,
        (pairs[k].1 = a (e k) ∧ pairs[k].2 = b (π (e k))) ∨
        (pairs[k].1 = b (π (e k)) ∧ pairs[k].2 = a (e k)) := by
  classical
  rcases h with ⟨hnd, A, B, hA, hB, hdisj, hAB⟩
  set m := pairs.length
  let S : Finset ℕ := (pairEnds pairs).toFinset
  have hS : ∀ v ∈ S, v ∈ A ∨ v ∈ B := by
    intro v hv
    rcases mem_pairEnds_iff.mp (List.mem_toFinset.mp hv) with ⟨p, hp, rfl | rfl⟩
    · rcases hAB p hp with ⟨h1, _⟩ | ⟨h1, _⟩
      · exact Or.inl h1
      · exact Or.inr h1
    · rcases hAB p hp with ⟨_, h2⟩ | ⟨_, h2⟩
      · exact Or.inr h2
      · exact Or.inl h2
  rcases exists_cyclicSublist_of_disjoint_segments hΩ hA hB hdisj S hS with
    ⟨as, bs, hord_ab, has, hbs⟩
  have hnd_ab : (as ++ bs).Nodup := hord_ab.nodup hΩ
  have hnd_as : as.Nodup := (List.nodup_append.mp hnd_ab).1
  have hnd_bs : bs.Nodup := (List.nodup_append.mp hnd_ab).2.1
  -- For each pair `k : Fin m`, define its A-end and B-end
  let aEnd : Fin m → ℕ := fun k => if pairs[k].1 ∈ A then pairs[k].1 else pairs[k].2
  let bEnd : Fin m → ℕ := fun k => if pairs[k].1 ∈ A then pairs[k].2 else pairs[k].1
  have hpair_ends : ∀ k : Fin m,
      (pairs[k].1 = aEnd k ∧ pairs[k].2 = bEnd k) ∨
      (pairs[k].1 = bEnd k ∧ pairs[k].2 = aEnd k) := by
    intro k
    by_cases h1 : pairs[k].1 ∈ A
    · left; simp only [aEnd, bEnd, h1, ↓reduceIte, and_self]
    · right; simp only [aEnd, bEnd, h1, ↓reduceIte, and_self]
  have haEnd_mem : ∀ k : Fin m, aEnd k ∈ as := by
    intro k
    rw [has]
    have hp : pairs[k] ∈ pairs := List.getElem_mem k.2
    rcases hAB pairs[k] hp with ⟨h1, _⟩ | ⟨h1, h2⟩
    · simp only [aEnd, h1, ↓reduceIte, and_true]
      simp only [S, List.mem_toFinset, mem_pairEnds_iff]
      exact ⟨pairs[k], hp, Or.inl rfl⟩
    · have hnotA : pairs[k].1 ∉ A := Set.disjoint_right.mp hdisj h1
      simp only [aEnd, hnotA, ↓reduceIte]
      refine ⟨?_, h2⟩
      simp only [S, List.mem_toFinset, mem_pairEnds_iff]
      exact ⟨pairs[k], hp, Or.inr rfl⟩
  have hbEnd_mem : ∀ k : Fin m, bEnd k ∈ bs := by
    intro k
    rw [hbs]
    have hp : pairs[k] ∈ pairs := List.getElem_mem k.2
    rcases hAB pairs[k] hp with ⟨h1, h2⟩ | ⟨h1, _⟩
    · simp only [bEnd, h1, ↓reduceIte]
      refine ⟨?_, h2⟩
      simp only [S, List.mem_toFinset, mem_pairEnds_iff]
      exact ⟨pairs[k], hp, Or.inr rfl⟩
    · have hnotA : pairs[k].1 ∉ A := Set.disjoint_right.mp hdisj h1
      simp only [bEnd, hnotA, ↓reduceIte]
      refine ⟨?_, h1⟩
      simp only [S, List.mem_toFinset, mem_pairEnds_iff]
      exact ⟨pairs[k], hp, Or.inl rfl⟩
  -- Injectivity of `aEnd` and `bEnd` from `(pairEnds pairs).Nodup`
  have hdisj_idx : ∀ k₁ k₂ : Fin m, k₁ ≠ k₂ →
      pairs[k₁].1 ≠ pairs[k₂].1 ∧ pairs[k₁].1 ≠ pairs[k₂].2 ∧
      pairs[k₁].2 ≠ pairs[k₂].1 ∧ pairs[k₁].2 ≠ pairs[k₂].2 := by
    intro k₁ k₂ hne
    have hpw := (List.nodup_flatMap.mp hnd).2
    rw [List.pairwise_iff_getElem] at hpw
    have hstep : ∀ (i j : Fin m), i.1 < j.1 →
        pairs[i].1 ≠ pairs[j].1 ∧ pairs[i].1 ≠ pairs[j].2 ∧
        pairs[i].2 ≠ pairs[j].1 ∧ pairs[i].2 ≠ pairs[j].2 := by
      intro i j hij
      have hdis := hpw i.1 j.1 i.2 j.2 hij
      refine ⟨fun h => hdis (a := pairs[i.1].1) (by simp) (by simp only [List.mem_cons, List.not_mem_nil, or_false]; exact Or.inl h),
        fun h => hdis (a := pairs[i.1].1) (by simp) (by simp only [List.mem_cons, List.not_mem_nil, or_false]; exact Or.inr h),
        fun h => hdis (a := pairs[i.1].2) (by simp) (by simp only [List.mem_cons, List.not_mem_nil, or_false]; exact Or.inl h),
        fun h => hdis (a := pairs[i.1].2) (by simp) (by simp only [List.mem_cons, List.not_mem_nil, or_false]; exact Or.inr h)⟩
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
    · exact hstep k₁ k₂ hlt
    · have := hstep k₂ k₁ hgt
      exact ⟨this.1.symm, this.2.2.1.symm, this.2.1.symm, this.2.2.2.symm⟩
  have haEnd_inj : Function.Injective aEnd := by
    intro k₁ k₂ heq
    by_contra hne
    have hd := hdisj_idx k₁ k₂ hne
    rcases hpair_ends k₁ with ⟨h1, _⟩ | ⟨_, h1⟩ <;> rcases hpair_ends k₂ with ⟨h2, _⟩ | ⟨_, h2⟩
    · exact hd.1 (h1.trans (heq.trans h2.symm))
    · exact hd.2.1 (h1.trans (heq.trans h2.symm))
    · exact hd.2.2.1 (h1.trans (heq.trans h2.symm))
    · exact hd.2.2.2 (h1.trans (heq.trans h2.symm))
  have hbEnd_inj : Function.Injective bEnd := by
    intro k₁ k₂ heq
    by_contra hne
    have hd := hdisj_idx k₁ k₂ hne
    rcases hpair_ends k₁ with ⟨_, h1⟩ | ⟨h1, _⟩ <;> rcases hpair_ends k₂ with ⟨_, h2⟩ | ⟨h2, _⟩
    · exact hd.2.2.2 (h1.trans (heq.trans h2.symm))
    · exact hd.2.2.1 (h1.trans (heq.trans h2.symm))
    · exact hd.2.1 (h1.trans (heq.trans h2.symm))
    · exact hd.1 (h1.trans (heq.trans h2.symm))
  -- Surjectivity of `aEnd` onto `as` and `bEnd` onto `bs`
  have haEnd_surj : ∀ v ∈ as, ∃ k : Fin m, aEnd k = v := by
    intro v hv
    rcases (has v).mp hv with ⟨hvS, hvA⟩
    rcases mem_pairEnds_iff.mp (List.mem_toFinset.mp hvS) with ⟨p, hp, rfl | rfl⟩
    · rcases List.mem_iff_getElem.mp hp with ⟨i, hi, rfl⟩
      exact ⟨⟨i, hi⟩, by simp [aEnd, hvA]⟩
    · rcases List.mem_iff_getElem.mp hp with ⟨i, hi, rfl⟩
      have h1notA : pairs[i].1 ∉ A := by
        rcases hAB pairs[i] hp with ⟨_, h2B⟩ | ⟨h1B, _⟩
        · exact (Set.disjoint_left.mp hdisj hvA h2B).elim
        · exact Set.disjoint_right.mp hdisj h1B
      exact ⟨⟨i, hi⟩, by simp [aEnd, h1notA]⟩
  have hbEnd_surj : ∀ v ∈ bs, ∃ k : Fin m, bEnd k = v := by
    intro v hv
    rcases (hbs v).mp hv with ⟨hvS, hvB⟩
    rcases mem_pairEnds_iff.mp (List.mem_toFinset.mp hvS) with ⟨p, hp, rfl | rfl⟩
    · rcases List.mem_iff_getElem.mp hp with ⟨i, hi, rfl⟩
      have h1notA : pairs[i].1 ∉ A := Set.disjoint_right.mp hdisj hvB
      exact ⟨⟨i, hi⟩, by simp [bEnd, h1notA]⟩
    · rcases List.mem_iff_getElem.mp hp with ⟨i, hi, rfl⟩
      have h1A : pairs[i].1 ∈ A := by
        rcases hAB pairs[i] hp with ⟨h1A, _⟩ | ⟨_, h2A⟩
        · exact h1A
        · exact (Set.disjoint_left.mp hdisj h2A hvB).elim
      exact ⟨⟨i, hi⟩, by simp [bEnd, h1A]⟩
  -- Lengths of `as` and `bs` equal `m`
  have has_len : as.length = m := by
    have h1 : as.toFinset = Finset.univ.image aEnd := by
      ext v; simp only [List.mem_toFinset, Finset.mem_image, Finset.mem_univ, true_and]
      exact ⟨haEnd_surj v, fun ⟨k, hk⟩ => hk ▸ haEnd_mem k⟩
    have := congrArg Finset.card h1
    rw [List.toFinset_card_of_nodup hnd_as, Finset.card_image_of_injective _ haEnd_inj,
      Finset.card_fin] at this
    exact this
  have hbs_len : bs.length = m := by
    have h1 : bs.toFinset = Finset.univ.image bEnd := by
      ext v; simp only [List.mem_toFinset, Finset.mem_image, Finset.mem_univ, true_and]
      exact ⟨hbEnd_surj v, fun ⟨k, hk⟩ => hk ▸ hbEnd_mem k⟩
    have := congrArg Finset.card h1
    rw [List.toFinset_card_of_nodup hnd_bs, Finset.card_image_of_injective _ hbEnd_inj,
      Finset.card_fin] at this
    exact this
  let a : Fin m → ℕ := fun i => as[i.1]'(by omega)
  let b : Fin m → ℕ := fun j => bs[j.1]'(by omega)
  have hofFn_a : List.ofFn a = as := by
    apply List.ext_getElem (by simp [has_len])
    intro i hi _; simp [a]
  have hofFn_b : List.ofFn b = bs := by
    apply List.ext_getElem (by simp [hbs_len])
    intro i hi _; simp [b]
  -- Bijections `e : Fin m ≃ Fin m` (via `aEnd k = a (e k)`) and `f : Fin m ≃ Fin m` (via `bEnd k = b (f k)`)
  have ha_inj : Function.Injective a := fun i j hij =>
    Fin.ext ((List.Nodup.getElem_inj_iff hnd_as).mp hij)
  have hb_inj : Function.Injective b := fun i j hij =>
    Fin.ext ((List.Nodup.getElem_inj_iff hnd_bs).mp hij)
  let eFun : Fin m → Fin m := fun k => ⟨as.idxOf (aEnd k), by
    have := List.idxOf_lt_length_iff.mpr (haEnd_mem k); omega⟩
  have heFun_eq : ∀ k : Fin m, a (eFun k) = aEnd k := fun k => by
    simp [a, eFun, List.getElem_idxOf]
  have heFun_inj : Function.Injective eFun := fun k₁ k₂ h =>
    haEnd_inj (by rw [← heFun_eq k₁, ← heFun_eq k₂, h])
  let e : Fin m ≃ Fin m := Equiv.ofBijective eFun (Finite.injective_iff_bijective.mp heFun_inj)
  let fFun : Fin m → Fin m := fun k => ⟨bs.idxOf (bEnd k), by
    have := List.idxOf_lt_length_iff.mpr (hbEnd_mem k); omega⟩
  have hfFun_eq : ∀ k : Fin m, b (fFun k) = bEnd k := fun k => by
    simp [b, fFun, List.getElem_idxOf]
  have hfFun_inj : Function.Injective fFun := fun k₁ k₂ h =>
    hbEnd_inj (by rw [← hfFun_eq k₁, ← hfFun_eq k₂, h])
  let f : Fin m ≃ Fin m := Equiv.ofBijective fFun (Finite.injective_iff_bijective.mp hfFun_inj)
  let π : Equiv.Perm (Fin m) := e.symm.trans f
  refine ⟨a, b, π, e, ?_, ?_⟩
  · rwa [hofFn_a, hofFn_b]
  · intro k
    have ha_k : a (e k) = aEnd k := heFun_eq k
    have hb_k : b (π (e k)) = bEnd k := by
      simp only [π, Equiv.trans_apply, Equiv.symm_apply_apply]
      exact hfFun_eq k
    rw [ha_k, hb_k]
    exact hpair_ends k

end MinorDecomp
