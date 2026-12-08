module

public import MinorDecomp.Statement.Society
public import MinorDecomp.Society.Stars
public import MinorDecomp.Society.Peel
import MinorDecomp.Maps.Faces
import MinorDecomp.Maps.KeepSurface
import MinorDecomp.Maps.BaseOps
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.IntervalCases
import MinorDecomp.Wram.FastArithHook

/-!
# Cap connectivity and sphere-map operations for Lemma 8.7

This file provides the reusable graph and sphere-map lemmas used by the cap construction of
**Lemma 8.7 (Lifting through terminal partitions)** (Section 8) of
M. Hajiaghayi and M. JafariRaviz, *Graph Minor Decomposition in Almost-Linear Time*
(version of November 27, 2026):

* `cap_connected_after_three_deletions`: the square of a `2m`-cycle (`m ≥ 4`) formed by the
  alternating cap `c_0, c'_0, c_1, c'_1, …, c_{m-1}, c'_{m-1}` stays connected after deleting at
  most three vertices.
* `NodeMap.addLabeledLeaf`: adds a fresh vertex with a chosen fresh label inside a face.
* `NodeMap.addEdge_triangle_and_shrunk`: cuts off a triangle `[u, v, w]` from a face of length
  `L ≥ 4` via a single chord across two steps, leaving a shrunk face of length `L - 1`.
* `NodeMap.addRimBigons`: splits off `r` pairwise distinct bigon faces `[ω[t], ω[(t+1)%r]]` along
  a simple face of length `r ≥ 3`, preserving a shrunk face carrying `ω` and all other faces.
* `NodeMap.addCapInFace`: draws the `m` cap vertices `c'_0, …, c'_{m-1}` and `2m` triangles
  inside a simple `m`-gon face `C = [c_0, …, c_{m-1}]` (`m ≥ 4`), yielding `2m` pairwise distinct
  triangular faces for the cap cells of the ordinary pre-exchange drawing.
* `peel_cap_to_inner_face`: given an `ExteriorDiskDrawing` of the capped torso `T_cap` on `B_cap`,
  uses `claim_8_A_triple_faces`, `NodeMap.peelToConnectedSubgraph_rot`, and `NodeMap.addRimCycle`
  to peel `C'` and produce an `ExteriorDiskDrawing` on `V_ext = B_cap \ C'` with dedicated inner
  vortex boundary `C`.
-/

namespace MinorDecomp

/-! ## Section 1: 4-connectivity of the alternating cap (`C_{2m}^2`) -/

private theorem fin2m_arc_walk {H : SimpleGraph ℕ} {m : ℕ} (hm : 4 ≤ m)
    {pos : Fin (2 * m) → ℕ}
    (hstep1 : ∀ i : Fin (2 * m), H.Adj (pos i) (pos ⟨(i.1 + 1) % (2 * m), Nat.mod_lt _ (by omega)⟩))
    (hstep2 : ∀ i : Fin (2 * m), H.Adj (pos i) (pos ⟨(i.1 + 2) % (2 * m), Nat.mod_lt _ (by omega)⟩))
    (S : Finset ℕ) (a : Fin (2 * m)) (L : ℕ)
    (ha : pos a ∉ S)
    (hend : pos ⟨(a.1 + L) % (2 * m), Nat.mod_lt _ (by omega)⟩ ∉ S)
    (hno_gap : ∀ t : ℕ, 1 ≤ t → t + 1 < L →
      pos ⟨(a.1 + t) % (2 * m), Nat.mod_lt _ (by omega)⟩ ∉ S ∨
      pos ⟨(a.1 + (t + 1)) % (2 * m), Nat.mod_lt _ (by omega)⟩ ∉ S) :
    ∃ w : H.Walk (pos a) (pos ⟨(a.1 + L) % (2 * m), Nat.mod_lt _ (by omega)⟩),
      ∀ v ∈ w.support, v ∉ S := by
  induction L using Nat.strong_induction_on generalizing a with
  | _ L ih =>
    by_cases hL0 : L = 0
    · subst hL0
      have heq : (⟨(a.1 + 0) % (2 * m), Nat.mod_lt _ (by omega)⟩ : Fin (2 * m)) = a := by
        apply Fin.ext; simp [Nat.mod_eq_of_lt a.2]
      rw [heq]
      exact ⟨SimpleGraph.Walk.nil, fun v hv => by simp at hv; subst hv; exact ha⟩
    · by_cases hL1 : L = 1
      · subst hL1
        refine ⟨SimpleGraph.Walk.cons (hstep1 a) SimpleGraph.Walk.nil, fun v hv => ?_⟩
        simp only [SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil, List.mem_cons,
          List.not_mem_nil, or_false] at hv
        rcases hv with rfl | rfl
        · exact ha
        · exact hend
      · by_cases hL2 : L = 2
        · subst hL2
          refine ⟨SimpleGraph.Walk.cons (hstep2 a) SimpleGraph.Walk.nil, fun v hv => ?_⟩
          simp only [SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil, List.mem_cons,
            List.not_mem_nil, or_false] at hv
          rcases hv with rfl | rfl
          · exact ha
          · exact hend
        · have hL3 : 3 ≤ L := by omega
          rcases hno_gap 1 (le_refl 1) (by omega) with h1 | h2
          · let a1 : Fin (2 * m) := ⟨(a.1 + 1) % (2 * m), Nat.mod_lt _ (by omega)⟩
            have hmod : ∀ k, (a1.1 + k) % (2 * m) = (a.1 + (k + 1)) % (2 * m) := fun k => by
              dsimp only [a1]; rw [Nat.mod_add_mod]; congr 1; omega
            have hend1 : pos ⟨(a1.1 + (L - 1)) % (2 * m), Nat.mod_lt _ (by omega)⟩ ∉ S := by
              have : (⟨(a1.1 + (L - 1)) % (2 * m), Nat.mod_lt _ (by omega)⟩ : Fin (2 * m)) =
                  ⟨(a.1 + L) % (2 * m), Nat.mod_lt _ (by omega)⟩ := by
                apply Fin.ext; dsimp only; rw [hmod]; congr 2; omega
              rw [this]; exact hend
            obtain ⟨w, hw⟩ := ih (L - 1) (by omega) a1 h1 hend1 (fun t ht1 ht2 => by
              have e1 : (⟨(a1.1 + t) % (2 * m), Nat.mod_lt _ (by omega)⟩ : Fin (2 * m)) =
                  ⟨(a.1 + (t + 1)) % (2 * m), Nat.mod_lt _ (by omega)⟩ := Fin.ext (hmod t)
              have e2 : (⟨(a1.1 + (t + 1)) % (2 * m), Nat.mod_lt _ (by omega)⟩ : Fin (2 * m)) =
                  ⟨(a.1 + ((t + 1) + 1)) % (2 * m), Nat.mod_lt _ (by omega)⟩ := Fin.ext (hmod (t + 1))
              rw [e1, e2]; exact hno_gap (t + 1) (by omega) (by omega))
            have hEq : (⟨(a1.1 + (L - 1)) % (2 * m), Nat.mod_lt _ (by omega)⟩ : Fin (2 * m)) =
                ⟨(a.1 + L) % (2 * m), Nat.mod_lt _ (by omega)⟩ := by
              apply Fin.ext; dsimp only; rw [hmod]; congr 2; omega
            refine ⟨SimpleGraph.Walk.cons (hstep1 a) (w.copy rfl (congrArg pos hEq)), fun v hv => ?_⟩
            simp only [SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_copy, List.mem_cons] at hv
            rcases hv with rfl | hv'
            · exact ha
            · exact hw v hv'
          · let a2 : Fin (2 * m) := ⟨(a.1 + 2) % (2 * m), Nat.mod_lt _ (by omega)⟩
            have hmod : ∀ k, (a2.1 + k) % (2 * m) = (a.1 + (k + 2)) % (2 * m) := fun k => by
              dsimp only [a2]; rw [Nat.mod_add_mod]; congr 1; omega
            have hend2 : pos ⟨(a2.1 + (L - 2)) % (2 * m), Nat.mod_lt _ (by omega)⟩ ∉ S := by
              have : (⟨(a2.1 + (L - 2)) % (2 * m), Nat.mod_lt _ (by omega)⟩ : Fin (2 * m)) =
                  ⟨(a.1 + L) % (2 * m), Nat.mod_lt _ (by omega)⟩ := by
                apply Fin.ext; dsimp only; rw [hmod]; congr 2; omega
              rw [this]; exact hend
            obtain ⟨w, hw⟩ := ih (L - 2) (by omega) a2 h2 hend2 (fun t ht1 ht2 => by
              have e1 : (⟨(a2.1 + t) % (2 * m), Nat.mod_lt _ (by omega)⟩ : Fin (2 * m)) =
                  ⟨(a.1 + (t + 2)) % (2 * m), Nat.mod_lt _ (by omega)⟩ := Fin.ext (hmod t)
              have e2 : (⟨(a2.1 + (t + 1)) % (2 * m), Nat.mod_lt _ (by omega)⟩ : Fin (2 * m)) =
                  ⟨(a.1 + ((t + 2) + 1)) % (2 * m), Nat.mod_lt _ (by omega)⟩ := Fin.ext (hmod (t + 1))
              rw [e1, e2]; exact hno_gap (t + 2) (by omega) (by omega))
            have hEq : (⟨(a2.1 + (L - 2)) % (2 * m), Nat.mod_lt _ (by omega)⟩ : Fin (2 * m)) =
                ⟨(a.1 + L) % (2 * m), Nat.mod_lt _ (by omega)⟩ := by
              apply Fin.ext; dsimp only; rw [hmod]; congr 2; omega
            refine ⟨SimpleGraph.Walk.cons (hstep2 a) (w.copy rfl (congrArg pos hEq)), fun v hv => ?_⟩
            simp only [SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_copy, List.mem_cons] at hv
            rcases hv with rfl | hv'
            · exact ha
            · exact hw v hv'

public section

/-- **Cap connectivity after three deletions (Lemma 8.7):**
the alternating cap `c_0, c'_0, c_1, c'_1, …, c_{m-1}, c'_{m-1}` (`m ≥ 4`) forms the square of a
`2m`-cycle and therefore remains connected after deleting any set `S` of at most `3` vertices. -/
theorem cap_connected_after_three_deletions {H : SimpleGraph ℕ} {m : ℕ} (hm : 4 ≤ m)
    {pos : Fin (2 * m) → ℕ} (hinj : Function.Injective pos)
    (hstep1 : ∀ i : Fin (2 * m), H.Adj (pos i) (pos ⟨(i.1 + 1) % (2 * m), Nat.mod_lt _ (by omega)⟩))
    (hstep2 : ∀ i : Fin (2 * m), H.Adj (pos i) (pos ⟨(i.1 + 2) % (2 * m), Nat.mod_lt _ (by omega)⟩))
    {S : Finset ℕ} (hS : S.card ≤ 3) {a b : Fin (2 * m)}
    (ha : pos a ∉ S) (hb : pos b ∉ S) :
    ∃ w : H.Walk (pos a) (pos b), ∀ v ∈ w.support, v ∉ S := by
  by_cases hab : a = b
  · subst hab; exact ⟨SimpleGraph.Walk.nil, fun v hv => by simp at hv; subst hv; exact ha⟩
  let L₁ : ℕ := (b.1 + 2 * m - a.1) % (2 * m)
  let L₂ : ℕ := (a.1 + 2 * m - b.1) % (2 * m)
  have hL_sum : L₁ + L₂ = 2 * m := by
    have ha_lt := a.2; have hb_lt := b.2; have hne : a.1 ≠ b.1 := fun h => hab (Fin.ext h)
    dsimp only [L₁, L₂]
    by_cases hlt : a.1 < b.1
    · rw [show b.1 + 2 * m - a.1 = 2 * m + (b.1 - a.1) by omega, Nat.add_mod_left,
        Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
      omega
    · rw [Nat.mod_eq_of_lt (by omega), show a.1 + 2 * m - b.1 = 2 * m + (a.1 - b.1) by omega,
        Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
      omega
  have hL₁_end : (⟨(a.1 + L₁) % (2 * m), Nat.mod_lt _ (by omega)⟩ : Fin (2 * m)) = b := by
    have ha_lt := a.2; have hb_lt := b.2; apply Fin.ext; dsimp only [L₁]
    by_cases hlt : a.1 < b.1
    · rw [show b.1 + 2 * m - a.1 = 2 * m + (b.1 - a.1) by omega, Nat.add_mod_left,
        Nat.mod_eq_of_lt (by omega : b.1 - a.1 < 2 * m),
        show a.1 + (b.1 - a.1) = b.1 by omega, Nat.mod_eq_of_lt hb_lt]
    · have hne : a.1 ≠ b.1 := fun h => hab (Fin.ext h)
      rw [Nat.mod_eq_of_lt (by omega : b.1 + 2 * m - a.1 < 2 * m),
        show a.1 + (b.1 + 2 * m - a.1) = b.1 + 2 * m by omega,
        Nat.add_mod_right, Nat.mod_eq_of_lt hb_lt]
  have hL₂_end : (⟨(b.1 + L₂) % (2 * m), Nat.mod_lt _ (by omega)⟩ : Fin (2 * m)) = a := by
    have ha_lt := a.2; have hb_lt := b.2; apply Fin.ext; dsimp only [L₂]
    by_cases hlt : b.1 < a.1
    · rw [show a.1 + 2 * m - b.1 = 2 * m + (a.1 - b.1) by omega, Nat.add_mod_left,
        Nat.mod_eq_of_lt (by omega : a.1 - b.1 < 2 * m),
        show b.1 + (a.1 - b.1) = a.1 by omega, Nat.mod_eq_of_lt ha_lt]
    · have hne : a.1 ≠ b.1 := fun h => hab (Fin.ext h)
      rw [Nat.mod_eq_of_lt (by omega : a.1 + 2 * m - b.1 < 2 * m),
        show b.1 + (a.1 + 2 * m - b.1) = a.1 + 2 * m by omega,
        Nat.add_mod_right, Nat.mod_eq_of_lt ha_lt]
  by_cases hg1 : ∀ t : ℕ, 1 ≤ t → t + 1 < L₁ →
      pos ⟨(a.1 + t) % (2 * m), Nat.mod_lt _ (by omega)⟩ ∉ S ∨
      pos ⟨(a.1 + (t + 1)) % (2 * m), Nat.mod_lt _ (by omega)⟩ ∉ S
  · obtain ⟨w, hw⟩ := fin2m_arc_walk hm hstep1 hstep2 S a L₁ ha (hL₁_end.symm ▸ hb) hg1
    exact ⟨w.copy rfl (congrArg pos hL₁_end), fun v hv => by
      rw [SimpleGraph.Walk.support_copy] at hv; exact hw v hv⟩
  · by_cases hg2 : ∀ t : ℕ, 1 ≤ t → t + 1 < L₂ →
        pos ⟨(b.1 + t) % (2 * m), Nat.mod_lt _ (by omega)⟩ ∉ S ∨
        pos ⟨(b.1 + (t + 1)) % (2 * m), Nat.mod_lt _ (by omega)⟩ ∉ S
    · obtain ⟨w, hw⟩ := fin2m_arc_walk hm hstep1 hstep2 S b L₂ hb (hL₂_end.symm ▸ ha) hg2
      refine ⟨(w.copy rfl (congrArg pos hL₂_end)).reverse, fun v hv => ?_⟩
      rw [SimpleGraph.Walk.support_reverse, List.mem_reverse, SimpleGraph.Walk.support_copy] at hv
      exact hw v hv
    · exfalso
      push Not at hg1 hg2
      obtain ⟨t₁, ht1_ge, ht1_lt, h1a, h1b⟩ := hg1
      obtain ⟨t₂, ht2_ge, ht2_lt, h2a, h2b⟩ := hg2
      let idx1a : Fin (2 * m) := ⟨(a.1 + t₁) % (2 * m), Nat.mod_lt _ (by omega)⟩
      let idx1b : Fin (2 * m) := ⟨(a.1 + (t₁ + 1)) % (2 * m), Nat.mod_lt _ (by omega)⟩
      let idx2a : Fin (2 * m) := ⟨(b.1 + t₂) % (2 * m), Nat.mod_lt _ (by omega)⟩
      let idx2b : Fin (2 * m) := ⟨(b.1 + (t₂ + 1)) % (2 * m), Nat.mod_lt _ (by omega)⟩
      have hb_eq : ∀ k, (b.1 + k) % (2 * m) = (a.1 + (L₁ + k)) % (2 * m) := fun k => by
        have := congrArg Fin.val hL₁_end; dsimp only at this
        rw [← this, Nat.mod_add_mod, add_assoc]
      have hmod_inj : ∀ x y : ℕ, x < 2 * m → y < 2 * m →
          (a.1 + x) % (2 * m) = (a.1 + y) % (2 * m) → x = y := by
        intro x y hx hy h
        have ha_lt := a.2
        by_cases h1 : a.1 + x < 2 * m <;> by_cases h2 : a.1 + y < 2 * m
        · rw [Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2] at h; omega
        · rw [Nat.mod_eq_of_lt h1, show a.1 + y = 2 * m + (a.1 + y - 2 * m) by omega,
            Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)] at h; omega
        · rw [show a.1 + x = 2 * m + (a.1 + x - 2 * m) by omega, Nat.add_mod_left,
            Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt h2] at h; omega
        · rw [show a.1 + x = 2 * m + (a.1 + x - 2 * m) by omega, Nat.add_mod_left,
            Nat.mod_eq_of_lt (by omega), show a.1 + y = 2 * m + (a.1 + y - 2 * m) by omega,
            Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)] at h; omega
      have hdist : ({pos idx1a, pos idx1b, pos idx2a, pos idx2b} : Finset ℕ).card = 4 := by
        have hne12 : pos idx1a ≠ pos idx1b := fun h => by
          have := hmod_inj t₁ (t₁ + 1) (by omega) (by omega) (congrArg Fin.val (hinj h)); omega
        have hne13 : pos idx1a ≠ pos idx2a := fun h => by
          have hval := congrArg Fin.val (hinj h); dsimp only [idx1a, idx2a] at hval; rw [hb_eq] at hval
          have := hmod_inj t₁ (L₁ + t₂) (by omega) (by omega) hval; omega
        have hne14 : pos idx1a ≠ pos idx2b := fun h => by
          have hval := congrArg Fin.val (hinj h); dsimp only [idx1a, idx2b] at hval; rw [hb_eq] at hval
          have := hmod_inj t₁ (L₁ + (t₂ + 1)) (by omega) (by omega) hval; omega
        have hne23 : pos idx1b ≠ pos idx2a := fun h => by
          have hval := congrArg Fin.val (hinj h); dsimp only [idx1b, idx2a] at hval; rw [hb_eq] at hval
          have := hmod_inj (t₁ + 1) (L₁ + t₂) (by omega) (by omega) hval; omega
        have hne24 : pos idx1b ≠ pos idx2b := fun h => by
          have hval := congrArg Fin.val (hinj h); dsimp only [idx1b, idx2b] at hval; rw [hb_eq] at hval
          have := hmod_inj (t₁ + 1) (L₁ + (t₂ + 1)) (by omega) (by omega) hval; omega
        have hne34 : pos idx2a ≠ pos idx2b := fun h => by
          have hval := congrArg Fin.val (hinj h); dsimp only [idx2a, idx2b] at hval
          rw [hb_eq, hb_eq] at hval
          have := hmod_inj (L₁ + t₂) (L₁ + (t₂ + 1)) (by omega) (by omega) hval; omega
        rw [Finset.card_insert_of_notMem (by simp [hne12, hne13, hne14]),
          Finset.card_insert_of_notMem (by simp [hne23, hne24]),
          Finset.card_insert_of_notMem (by simp [hne34]), Finset.card_singleton]
      have hsub : ({pos idx1a, pos idx1b, pos idx2a, pos idx2b} : Finset ℕ) ⊆ S := by
        intro v hv
        simp only [Finset.mem_insert, Finset.mem_singleton] at hv
        rcases hv with rfl | rfl | rfl | rfl <;> assumption
      have hle := Finset.card_le_card hsub
      omega

end

/-! ## Section 2: Labeled leaf insertion (`NodeMap.addLabeledLeaf`) -/

@[expose] public section

/-- Add a fresh leaf vertex labeled `some v` inside the face of `x`, joined to corner `x`. -/
abbrev NodeMap.addLabeledLeaf (M : NodeMap) (x : Fin M.F) (v : ℕ) : NodeMap where
  toMap := M.toMap.addLeaf x
  lab z :=
    if h : z.1 < M.F then M.lab ⟨z.1, h⟩
    else if z.1 = M.F ∨ z.1 = M.F + 2 then M.lab x
    else some v

end

public section

theorem NodeMap.addLabeledLeaf_isValid {M : NodeMap} (hM : M.IsValid) (x : Fin M.F)
    {v : ℕ} (hv : ¬ M.IsNode v) : (M.addLabeledLeaf x v).IsValid := by
  have hcl : (M.toMap.addLeaf x).IsClosed := Map.addLeaf_isClosed hM.1 x
  have hleaf := M.addLeaf_isValid hM x
  refine ⟨hcl, ?_, ?_⟩
  · intro z
    rcases M.toMap.cases_add4 z with ⟨w, rfl⟩ | rfl | rfl | rfl | rfl
    · have h1 := (hleaf.2.1 (M.oldFlag w)).1
      have h2 := (hleaf.2.1 (M.oldFlag w)).2
      have ht1_ne1 : (M.toMap.addLeaf x).t1 (M.oldFlag w) ≠ M.newFlag1 := by
        intro h; have := congrArg (M.toMap.addLeaf x).t1 h
        rw [hcl.t1_t1] at this
        have ht1 : (M.toMap.addLeaf x).t1 M.newFlag1 = M.newFlag3 := by
          simp [Map.addLeaf, Map.newFlag1, Map.newFlag3]
        rw [ht1] at this; exact M.oldFlag_ne_newFlag3 w this
      have ht1_ne3 : (M.toMap.addLeaf x).t1 (M.oldFlag w) ≠ M.newFlag3 := by
        intro h; have := congrArg (M.toMap.addLeaf x).t1 h
        rw [hcl.t1_t1] at this
        have ht1 : (M.toMap.addLeaf x).t1 M.newFlag3 = M.newFlag1 := by
          simp [Map.addLeaf, Map.newFlag1, Map.newFlag3]
        rw [ht1] at this; exact M.oldFlag_ne_newFlag1 w this
      have hlab_eq : ∀ q : Fin (M.F + 4), q ≠ M.newFlag1 → q ≠ M.newFlag3 →
          (M.addLabeledLeaf x v).lab q = (M.addLeaf x).lab q := fun q hq1 hq3 => by
        rcases M.toMap.cases_add4 q with ⟨u, rfl⟩ | rfl | rfl | rfl | rfl
        · simp [Map.oldFlag, u.2]
        · simp [Map.newFlag0]
        · exact (hq1 rfl).elim
        · simp [Map.newFlag2]
        · exact (hq3 rfl).elim
      constructor
      · rw [hlab_eq _ ht1_ne1 ht1_ne3, hlab_eq _ (M.oldFlag_ne_newFlag1 w) (M.oldFlag_ne_newFlag3 w)]
        exact h1
      · change (M.addLabeledLeaf x v).lab (M.extT2 (M.oldFlag w)) = _
        rw [Map.extT2_old, hlab_eq _ (M.oldFlag_ne_newFlag1 _) (M.oldFlag_ne_newFlag3 _),
          hlab_eq _ (M.oldFlag_ne_newFlag1 _) (M.oldFlag_ne_newFlag3 _)]
        exact (congrArg (M.addLeaf x).lab (Map.extT2_old M.toMap w)).symm.trans h2
    · constructor
      · have : (M.toMap.addLeaf x).t1 M.newFlag0 = M.oldFlag x := by
          simp [Map.addLeaf, Map.newFlag0, Map.oldFlag]
        change (M.addLabeledLeaf x v).lab ((M.toMap.addLeaf x).t1 M.newFlag0) = _
        rw [this]; simp [Map.oldFlag, Map.newFlag0, x.2]
      · change (M.addLabeledLeaf x v).lab (M.extT2 M.newFlag0) = _
        rw [Map.extT2_new0]; simp [Map.newFlag0, Map.newFlag2]
    · constructor
      · have : (M.toMap.addLeaf x).t1 M.newFlag1 = M.newFlag3 := by
          simp [Map.addLeaf, Map.newFlag1, Map.newFlag3]
        change (M.addLabeledLeaf x v).lab ((M.toMap.addLeaf x).t1 M.newFlag1) = _
        rw [this]; simp [Map.newFlag1, Map.newFlag3]
      · change (M.addLabeledLeaf x v).lab (M.extT2 M.newFlag1) = _
        rw [Map.extT2_new1]; simp [Map.newFlag1, Map.newFlag3]
    · constructor
      · have : (M.toMap.addLeaf x).t1 M.newFlag2 = M.oldFlag (M.t1 x) := by
          simp [Map.addLeaf, Map.newFlag2, Map.oldFlag]
        change (M.addLabeledLeaf x v).lab ((M.toMap.addLeaf x).t1 M.newFlag2) = _
        rw [this]; simp [Map.oldFlag, Map.newFlag2, (M.t1 x).2, (hM.2.1 x).1]
      · change (M.addLabeledLeaf x v).lab (M.extT2 M.newFlag2) = _
        rw [Map.extT2_new2]; simp [Map.newFlag0, Map.newFlag2]
    · constructor
      · have : (M.toMap.addLeaf x).t1 M.newFlag3 = M.newFlag1 := by
          simp [Map.addLeaf, Map.newFlag1, Map.newFlag3]
        change (M.addLabeledLeaf x v).lab ((M.toMap.addLeaf x).t1 M.newFlag3) = _
        rw [this]; simp [Map.newFlag1, Map.newFlag3]
      · change (M.addLabeledLeaf x v).lab (M.extT2 M.newFlag3) = _
        rw [Map.extT2_new3]; simp [Map.newFlag1, Map.newFlag3]
  · intro a b u ha hb
    have hlab_old : ∀ q : Fin (M.F + 4), q ≠ M.newFlag1 → q ≠ M.newFlag3 →
        (M.addLabeledLeaf x v).lab q = (M.addLeaf x).lab q := fun q hq1 hq3 => by
      rcases M.toMap.cases_add4 q with ⟨w, rfl⟩ | rfl | rfl | rfl | rfl
      · simp [Map.oldFlag, w.2]
      · simp [Map.newFlag0]
      · exact (hq1 rfl).elim
      · simp [Map.newFlag2]
      · exact (hq3 rfl).elim
    by_cases huv : u = v
    · subst huv
      have ha_new : a = M.newFlag1 ∨ a = M.newFlag3 := by
        by_contra h; push Not at h
        rw [hlab_old a h.1 h.2] at ha
        exact hv ((M.addLeaf_isNode_iff x u).mp ⟨a, ha⟩)
      have hb_new : b = M.newFlag1 ∨ b = M.newFlag3 := by
        by_contra h; push Not at h
        rw [hlab_old b h.1 h.2] at hb
        exact hv ((M.addLeaf_isNode_iff x u).mp ⟨b, hb⟩)
      have h13 : (M.addLabeledLeaf x u).SameVertex M.newFlag1 M.newFlag3 := by
        have ht2 : (M.addLabeledLeaf x u).t2 M.newFlag1 = M.newFlag3 := Map.extT2_new1 M.toMap
        exact ((M.addLabeledLeaf x u).sameVertex_t2 M.newFlag1).trans (by rw [ht2])
      rcases ha_new with rfl | rfl <;> rcases hb_new with rfl | rfl
      · exact (M.addLabeledLeaf x u).sameVertex_refl _
      · exact h13
      · exact h13.symm
      · exact (M.addLabeledLeaf x u).sameVertex_refl _
    · have ha_ne1 : a ≠ M.newFlag1 := fun h => by
        rw [h] at ha; simp [Map.newFlag1] at ha; exact huv ha.symm
      have ha_ne3 : a ≠ M.newFlag3 := fun h => by
        rw [h] at ha; simp [Map.newFlag3] at ha; exact huv ha.symm
      have hb_ne1 : b ≠ M.newFlag1 := fun h => by
        rw [h] at hb; simp [Map.newFlag1] at hb; exact huv hb.symm
      have hb_ne3 : b ≠ M.newFlag3 := fun h => by
        rw [h] at hb; simp [Map.newFlag3] at hb; exact huv hb.symm
      rw [hlab_old a ha_ne1 ha_ne3] at ha
      rw [hlab_old b hb_ne1 hb_ne3] at hb
      exact hleaf.2.2 a b u ha hb

theorem NodeMap.addLabeledLeaf_eulerChar {M : NodeMap} (hM : M.IsValid) (x : Fin M.F) (v : ℕ) :
    (M.addLabeledLeaf x v).eulerChar = M.eulerChar :=
  Map.eulerChar_addLeaf hM.1 x

theorem NodeMap.addLabeledLeaf_isNode_iff (M : NodeMap) (x : Fin M.F) (v w : ℕ) :
    (M.addLabeledLeaf x v).IsNode w ↔ M.IsNode w ∨ w = v := by
  constructor
  · rintro ⟨z, hz⟩
    rcases M.toMap.cases_add4 z with ⟨u, rfl⟩ | rfl | rfl | rfl | rfl
    · left; simp [Map.oldFlag, u.2] at hz; exact ⟨u, hz⟩
    · left; simp [Map.newFlag0] at hz; exact ⟨x, hz⟩
    · right; simp [Map.newFlag1] at hz; exact hz.symm
    · left; simp [Map.newFlag2] at hz; exact ⟨x, hz⟩
    · right; simp [Map.newFlag3] at hz; exact hz.symm
  · rintro (⟨u, hu⟩ | rfl)
    · exact ⟨M.oldFlag u, by simp [Map.oldFlag, u.2, hu]⟩
    · exact ⟨M.newFlag1, by simp [Map.newFlag1]⟩

theorem NodeMap.addLabeledLeaf_appearsAround_untouched {M : NodeMap} (hM : M.IsClosed)
    {x f₀ : Fin M.F} (v : ℕ) (hf : ¬ M.SameFace x f₀) {ω : List ℕ}
    (h : M.AppearsAround f₀ ω) : (M.addLabeledLeaf x v).AppearsAround (M.oldFlag f₀) ω := by
  obtain ⟨r, hfr, pos, hsm, hlt, hlab⟩ := h
  have hrx : ¬ M.SameFace x r := fun hr => hf (hr.trans hfr.symm)
  have hsf : (M.addLabeledLeaf x v).SameFace (M.oldFlag f₀) (M.oldFlag r) :=
    (Map.sameFace_addLeaf_old_iff hM x).mpr hfr
  have hfl : (M.addLabeledLeaf x v).faceLength (M.oldFlag r) = M.faceLength r :=
    Map.addLeaf_faceLength_untouched M.toMap x hrx
  have hiter : ∀ k, (M.addLabeledLeaf x v).faceStep^[k] (M.oldFlag r) = M.oldFlag (M.faceStep^[k] r) := by
    intro k; induction k with
    | zero => rfl
    | succ k ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih]
      exact Map.addLeaf_faceStep_untouched M.toMap x
        (fun h => hrx (h.trans (M.sameFace_faceStep_iterate r k).symm))
  refine ⟨M.oldFlag r, hsf, pos, hsm, fun i => by rw [hfl]; exact hlt i, fun i => ?_⟩
  rw [hiter (pos i)]
  simp [Map.oldFlag, (M.faceStep^[pos i] r).2, hlab i]

/-- Exact face-step trace of `M.addLabeledLeaf x v` on the face of `x`: length increases by `2`,
with `0..L-1` at `M.oldFlag (M.faceStep^[j] x)`, `L` at `M.newFlag2` (label `M.lab x`), and
`L + 1` at `M.newFlag1` (label `some v`). -/
theorem NodeMap.addLabeledLeaf_face_trace {M : NodeMap} (hM : M.IsClosed) (x : Fin M.F) (v : ℕ) :
    let M' := M.addLabeledLeaf x v
    let L := M.faceLength x
    M'.faceLength (M.oldFlag x) = L + 2 ∧
    (∀ j < L, M'.faceStep^[j] (M.oldFlag x) = M.oldFlag (M.faceStep^[j] x) ∧
      M'.lab (M'.faceStep^[j] (M.oldFlag x)) = M.lab (M.faceStep^[j] x)) ∧
    M'.faceStep^[L] (M.oldFlag x) = M.newFlag2 ∧
    M'.lab (M'.faceStep^[L] (M.oldFlag x)) = M.lab x ∧
    M'.faceStep^[L + 1] (M.oldFlag x) = M.newFlag1 ∧
    M'.lab (M'.faceStep^[L + 1] (M.oldFlag x)) = some v := by
  intro M' L
  have hLpos : 0 < L := hM.faceLength_pos x
  have hfl : M'.faceLength (M.oldFlag x) = L + 2 := Map.faceLength_addLeaf hM x
  have hpref : ∀ j ≤ L - 1, M'.faceStep^[j] (M.oldFlag x) = M.oldFlag (M.faceStep^[j] x) := by
    intro j hj
    induction j with
    | zero => rfl
    | succ j ih =>
      rw [Function.iterate_succ_apply', ih (by omega)]
      change (M.toMap.addLeaf x).t1 (M.extT0 (M.oldFlag (M.faceStep^[j] x))) = M.oldFlag (M.faceStep^[j + 1] x)
      rw [Map.extT0_old]
      have hne1 : M.t0 (M.faceStep^[j] x) ≠ x := fun h =>
        hM.not_sameFaceOrbit_t0 x ⟨j, hM.t0_injective (by rw [h, hM.t0_t0])⟩
      have hne2 : M.t0 (M.faceStep^[j] x) ≠ M.t1 x := fun h => by
        have h1 : M.faceStep^[j + 1] x = x := by
          rw [Function.iterate_succ_apply']; change M.t1 (M.t0 _) = x; rw [h, hM.t1_t1]
        have := (Function.iterate_eq_iterate_iff_of_lt_minimalPeriod (by omega : j + 1 < L) hLpos).mp h1
        omega
      simp only [Map.addLeaf, Map.oldFlag, (M.t0 (M.faceStep^[j] x)).2, ↓reduceDIte, hne1, hne2, ↓reduceIte]
      rw [Function.iterate_succ_apply']; rfl
  have hL0 : M'.faceStep^[L] (M.oldFlag x) = M.newFlag2 := by
    have hL1 : L = (L - 1) + 1 := by omega
    conv_lhs => rw [hL1]
    rw [Function.iterate_succ_apply', hpref (L - 1) (le_refl _)]
    change (M.toMap.addLeaf x).t1 (M.extT0 (M.oldFlag (M.faceStep^[L - 1] x))) = M.newFlag2
    rw [Map.extT0_old]
    have ht0 : M.t0 (M.faceStep^[L - 1] x) = M.t1 x := by
      have hper : M.faceStep^[L - 1 + 1] x = x := by rw [← hL1]; exact M.faceStep_iterate_faceLength x
      rw [Function.iterate_succ_apply'] at hper
      exact hM.t1_injective (by rw [hM.t1_t1]; exact hper)
    rw [ht0]
    simp only [Map.addLeaf, Map.oldFlag, (M.t1 x).2, ↓reduceDIte, hM.t1_ne x, ↓reduceIte]
  have hL1 : M'.faceStep^[L + 1] (M.oldFlag x) = M.newFlag1 := by
    rw [Function.iterate_succ_apply', hL0]
    change (M.toMap.addLeaf x).t1 (M.extT0 M.newFlag2) = M.newFlag1
    rw [Map.extT0_new2]
    simp [Map.addLeaf, Map.newFlag3, Map.newFlag1]
  refine ⟨hfl, fun j hj => ?_, hL0, ?_, hL1, ?_⟩
  · have heq := hpref j (by omega)
    exact ⟨heq, by rw [heq]; simp [M', Map.oldFlag, (M.faceStep^[j] x).2]⟩
  · rw [hL0]; simp [M', Map.newFlag2]
  · rw [hL1]; simp [M', Map.newFlag1]

end

/-! ## Section 3: Triangle split, boundary cycle bigons, and cap drawing inside a face -/

private theorem faceStep_iterate_mod' {M : Map} {f : Fin M.F} (n : ℕ) :
    M.faceStep^[n] f = M.faceStep^[n % M.faceLength f] f := by
  have hmul : ∀ q, M.faceStep^[M.faceLength f * q] f = f := by
    intro q; induction q with
    | zero => rfl
    | succ q ih =>
      rw [Nat.mul_succ, add_comm, Function.iterate_add_apply, ih]
      exact M.faceStep_iterate_faceLength f
  conv_lhs => rw [← Nat.div_add_mod n (M.faceLength f), add_comm]
  rw [Function.iterate_add_apply, hmul]

private theorem appearsAround_of_len_lab {M : NodeMap} {f : Fin M.F} {ω : List ℕ}
    (hlen : M.faceLength f = ω.length)
    (hlab : ∀ i : Fin ω.length, M.lab (M.faceStep^[i.1] f) = some ω[i]) :
    M.AppearsAround f ω :=
  ⟨f, M.sameFace_refl f, fun i => i.1, fun _ _ h => h, fun i => by rw [hlen]; exact i.2, hlab⟩

private theorem faceStep_iterate_t0 {M : Map} (hM : M.IsClosed) (x : Fin M.F) (n : ℕ) :
    ∃ k < M.faceLength x, M.faceStep^[n] (M.t0 x) = M.t0 (M.faceStep^[k] x) := by
  have hpos : 0 < M.faceLength x := hM.faceLength_pos x
  induction n with
  | zero => exact ⟨0, hpos, rfl⟩
  | succ n ih =>
    obtain ⟨j, hj, hjk⟩ := ih
    let j' := (j + M.faceLength x - 1) % M.faceLength x
    have hj' : j' < M.faceLength x := Nat.mod_lt _ hpos
    refine ⟨j', hj', ?_⟩
    rw [Function.iterate_succ_apply', hjk]
    change M.t1 (M.t0 (M.t0 (M.faceStep^[j] x))) = M.t0 (M.faceStep^[j'] x)
    rw [hM.t0_t0]
    have hstep : M.faceStep (M.faceStep^[j'] x) = M.faceStep^[j] x := by
      rw [← Function.iterate_succ_apply' M.faceStep j' x, faceStep_iterate_mod']
      congr 2; dsimp only [j']
      rw [Nat.succ_eq_add_one, Nat.add_mod, Nat.mod_mod, ← Nat.add_mod,
        show j + M.faceLength x - 1 + 1 = j + M.faceLength x by omega,
        Nat.add_mod_right, Nat.mod_eq_of_lt hj]
    exact hM.t1_injective (by rw [hM.t1_t1]; exact hstep.symm)

private theorem addEdge_sameFace_untouched_iff {M : Map} (hM : M.IsClosed) {x y f₀ f₁ : Fin M.F}
    (hxy : M.SameFaceOrbit x y) (hne : x ≠ y)
    (hf₀ : ¬ M.SameFace x f₀) :
    (M.addEdge x y).SameFace (M.oldFlag f₀) (M.oldFlag f₁) ↔ M.SameFace f₀ f₁ := by
  have hM' := Map.addEdge_isClosed hM hxy hne
  have hiter : ∀ n, (M.addEdge x y).faceStep^[n] (M.oldFlag f₀) = M.oldFlag (M.faceStep^[n] f₀) := by
    intro n; induction n with
    | zero => rfl
    | succ n ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih]
      exact Map.addEdge_faceStep_untouched hM hxy (u := M.faceStep^[n] f₀)
        (fun h => hf₀ (h.trans (M.sameFace_faceStep_iterate f₀ n).symm))
  constructor
  · intro h
    rcases hM'.sameFace_iff_orbits.mp h with ⟨n, hn⟩ | ⟨n, hn⟩
    · rw [hiter n] at hn
      exact M.oldFlag_injective hn ▸ M.sameFace_faceStep_iterate f₀ n
    · obtain ⟨k, _, hk⟩ := faceStep_iterate_t0 hM' (M.oldFlag f₀) n
      rw [hk, hiter k] at hn
      change M.extT0 (M.oldFlag (M.faceStep^[k] f₀)) = M.oldFlag f₁ at hn
      rw [Map.extT0_old] at hn
      exact (M.oldFlag_injective hn ▸ (M.sameFace_faceStep_iterate f₀ k).trans (M.sameFace_t0 _))
  · intro h
    rcases hM.sameFace_iff_orbits.mp h with ⟨n, hn⟩ | ⟨n, hn⟩
    · exact hM'.sameFace_iff_orbits.mpr (Or.inl ⟨n, by rw [hiter n, hn]⟩)
    · obtain ⟨k, _, hk⟩ := faceStep_iterate_t0 hM f₀ n
      rw [hk] at hn
      have hsf_k : (M.addEdge x y).SameFace (M.oldFlag f₀) (M.oldFlag (M.faceStep^[k] f₀)) := by
        rw [← hiter k]; exact (M.addEdge x y).sameFace_faceStep_iterate _ k
      have hsf_t0 : (M.addEdge x y).SameFace (M.oldFlag (M.faceStep^[k] f₀)) (M.oldFlag f₁) := by
        rw [← hn, ← Map.extT0_old M]; exact (M.addEdge x y).sameFace_t0 _
      exact hsf_k.trans hsf_t0

private theorem addEdge_not_sameFace_of_untouched {M : Map} (hM : M.IsClosed) {x y f₀ : Fin M.F}
    (hxy : M.SameFaceOrbit x y) (hne : x ≠ y) (hf₀ : ¬ M.SameFace x f₀) :
    ¬ (M.addEdge x y).SameFace (M.oldFlag x) (M.oldFlag f₀) ∧
    ¬ (M.addEdge x y).SameFace (M.oldFlag y) (M.oldFlag f₀) := by
  have h1 : ¬ (M.addEdge x y).SameFace (M.oldFlag x) (M.oldFlag f₀) := fun h =>
    hf₀ ((addEdge_sameFace_untouched_iff hM hxy hne hf₀).mp h.symm).symm
  have h2 : ¬ (M.addEdge x y).SameFace (M.oldFlag y) (M.oldFlag f₀) := fun h => by
    have hsf_xy : M.SameFace x y := by
      rcases hxy with ⟨n, rfl⟩; exact M.sameFace_faceStep_iterate x n
    exact hf₀ (hsf_xy.trans ((addEdge_sameFace_untouched_iff hM hxy hne hf₀).mp h.symm).symm)
  exact ⟨h1, h2⟩

public section

/-- Cutting off a triangle `[u, v, w]` across two steps `(x, faceStep x, faceStep^[2] x)` of a
face of length `L ≥ 4` via `M.addEdge x (M.faceStep^[2] x)`. Produces:
* a triangular face at `M.oldFlag x` of length `3` carrying `[u, v, w]`,
* a shrunk face at `M.oldFlag (M.faceStep^[2] x)` of length `L - 1` carrying the cyclic labels
  starting at `faceStep^[2] x` followed by `x` (dropping `faceStep x`),
* distinctness of the two new faces and of both from every untouched old face. -/
theorem NodeMap.addEdge_triangle_and_shrunk {M : NodeMap} (hM : M.IsValid) {x : Fin M.F}
    (hL4 : 4 ≤ M.faceLength x) {u v w : ℕ}
    (hu : M.lab x = some u) (hv : M.lab (M.faceStep x) = some v)
    (hw : M.lab (M.faceStep^[2] x) = some w) :
    let y := M.faceStep^[2] x
    let M' := M.addEdge x y
    M'.IsValid ∧ M'.eulerChar = M.eulerChar ∧ (∀ a, M'.IsNode a ↔ M.IsNode a) ∧
    M'.faceLength (M.oldFlag x) = 3 ∧
    M'.AppearsAround (M.oldFlag x) [u, v, w] ∧
    ¬ M'.SameFace (M.oldFlag x) (M.oldFlag y) ∧
    M'.faceLength (M.oldFlag y) = M.faceLength x - 1 ∧
    (∀ j < M.faceLength x - 2,
      M'.faceStep^[j] (M.oldFlag y) = M.oldFlag (M.faceStep^[2 + j] x) ∧
      M'.lab (M'.faceStep^[j] (M.oldFlag y)) = M.lab (M.faceStep^[2 + j] x)) ∧
    M'.faceStep^[M.faceLength x - 2] (M.oldFlag y) = M.newFlag2 ∧
    M'.lab (M'.faceStep^[M.faceLength x - 2] (M.oldFlag y)) = some u ∧
    (∀ f₀ : Fin M.F, ¬ M.SameFace x f₀ →
      ¬ M'.SameFace (M.oldFlag x) (M.oldFlag f₀) ∧
      ¬ M'.SameFace (M.oldFlag y) (M.oldFlag f₀) ∧
      (∀ f₁ : Fin M.F, M'.SameFace (M.oldFlag f₀) (M.oldFlag f₁) ↔ M.SameFace f₀ f₁) ∧
      (∀ ω, M.AppearsAround f₀ ω → M'.AppearsAround (M.oldFlag f₀) ω)) := by
  intro y M'
  have hxy : M.SameFaceOrbit x y := ⟨2, rfl⟩
  have hne : x ≠ y := by
    intro h
    have h0 := (Function.iterate_eq_iterate_iff_of_lt_minimalPeriod (by omega : 2 < M.faceLength x)
      (hM.1.faceLength_pos x)).mp h.symm
    omega
  have hM'v : M'.IsValid := M.addEdge_isValid hM hxy hne
  have hM'χ : M'.eulerChar = M.eulerChar := M.addEdge_eulerChar hM hxy hne
  have hM'N : ∀ a, M'.IsNode a ↔ M.IsNode a := M.addEdge_isNode_iff x y
  obtain ⟨hfl_x, hfl_y⟩ := Map.faceLength_addEdge hM.1 hxy hne (by omega : 2 < M.faceLength x) rfl
  obtain ⟨hpref1, hk1, _, hpref2, hk2, _⟩ :=
    Map.addEdge_faceStep_prefix hM.1 hxy hne (by omega : 2 < M.faceLength x) rfl
  have hneq_xy : ¬ M'.SameFace (M.oldFlag x) (M.oldFlag y) :=
    (Map.addEdge_not_sameFace_left_right hM.1 hxy hne).1
  have htri_app : M'.AppearsAround (M.oldFlag x) [u, v, w] := by
    apply appearsAround_of_len_lab (by simpa using hfl_x)
    intro ⟨i, hi⟩
    simp only [List.length_cons, List.length_nil] at hi
    interval_cases i
    · simp [M', NodeMap.addEdge, Map.oldFlag, x.2, hu]
    · rw [hpref1 1 (by omega)]
      simp [M', Map.oldFlag, (M.faceStep x).2, hv]
    · rw [hk1]
      simp only [M', Map.newFlag1, ↓reduceDIte, show ¬ M.F + 1 < M.F by omega,
        show ¬ M.F + 1 = M.F by omega, show ¬ M.F + 1 = M.F + 2 by omega, or_self, ↓reduceIte]
      exact hw
  refine ⟨hM'v, hM'χ, hM'N, hfl_x, htri_app, hneq_xy, hfl_y.trans (by omega), ?_, hk2, ?_, ?_⟩
  · intro j hj
    have heq := hpref2 j (by omega)
    exact ⟨heq, by rw [heq]; simp [M', Map.oldFlag, (M.faceStep^[2 + j] x).2]⟩
  · rw [hk2]; simp [M', Map.newFlag2, hu]
  · intro f₀ hf₀
    obtain ⟨h1, h2⟩ := addEdge_not_sameFace_of_untouched hM.1 hxy hne hf₀
    exact ⟨h1, h2, fun f₁ => addEdge_sameFace_untouched_iff hM.1 hxy hne hf₀,
      fun ω hω => M.addEdge_appearsAround_untouched hM.1 hxy hf₀ hω⟩

/-- Split off `ω.length` pairwise distinct bigon faces `[ω[t], ω[(t+1)%r]]` along a simple face `f`
of exact length `r = ω.length ≥ 3` (`ω.Nodup`), keeping a shrunk face `f'` of exact length `r`
carrying `ω` bounded solely by brand-new edges, and leaving all other faces untouched. -/
theorem NodeMap.addRimBigons {M : NodeMap} (hM : M.IsValid) {f : Fin M.F} {ω : List ℕ}
    (h3 : 3 ≤ ω.length) (hnd : ω.Nodup)
    (hlen : M.faceLength f = ω.length)
    (hlab : ∀ i : Fin ω.length, M.lab (M.faceStep^[i.1] f) = some ω[i]) :
    ∃ (M' : NodeMap) (emb : Fin M.F ↪ Fin M'.F) (f' : Fin M'.F)
      (bg : Fin ω.length → Fin M'.F),
      M'.IsValid ∧ M'.eulerChar = M.eulerChar ∧ (∀ a, M'.IsNode a ↔ M.IsNode a) ∧
      (∀ z : Fin M.F, M'.lab (emb z) = M.lab z) ∧
      (∀ z : Fin M.F, M'.t0 (emb z) = emb (M.t0 z)) ∧
      (∀ a b : Fin M.F, M'.SameEdge (emb a) (emb b) ↔ M.SameEdge a b) ∧
      ((∀ z : Fin M.F, ∃ v, M.lab z = some v) → ∀ z : Fin M'.F, ∃ v, M'.lab z = some v) ∧
      M'.faceLength f' = ω.length ∧
      (∀ i : Fin ω.length, M'.lab (M'.faceStep^[i.1] f') = some ω[i]) ∧
      M'.AppearsAround f' ω ∧
      (∀ i : Fin ω.length, ∀ w : Fin M.F, ¬ M'.SameEdge (M'.faceStep^[i.1] f') (emb w)) ∧
      (∀ z : Fin M'.F, (∀ i : Fin ω.length, ¬ M'.SameEdge z (M'.faceStep^[i.1] f')) →
        ∃ w : Fin M.F, M'.SameEdge z (emb w)) ∧
      (∀ t : Fin ω.length,
        M'.AppearsAround (bg t) [ω[t], ω[(t.1 + 1) % ω.length]'(Nat.mod_lt _ (by omega))] ∧
        ¬ M'.SameFace f' (bg t)) ∧
      (∀ t₁ t₂ : Fin ω.length, t₁ ≠ t₂ → ¬ M'.SameFace (bg t₁) (bg t₂)) ∧
      (∀ f₀ : Fin M.F, ¬ M.SameFace f f₀ →
        ¬ M'.SameFace f' (emb f₀) ∧
        (∀ t : Fin ω.length, ¬ M'.SameFace (bg t) (emb f₀)) ∧
        (∀ f₁ : Fin M.F, M'.SameFace (emb f₀) (emb f₁) ↔ M.SameFace f₀ f₁) ∧
        (∀ n : ℕ, M'.faceStep^[n] (emb f₀) = emb (M.faceStep^[n] f₀)) ∧
        M'.faceLength (emb f₀) = M.faceLength f₀ ∧
        (∀ ω', M.AppearsAround f₀ ω' → M'.AppearsAround (emb f₀) ω')) := by
  let r := ω.length
  have hse_old : ∀ (N : NodeMap) (x y a b : Fin N.F),
      (N.addEdge x y).SameEdge (N.oldFlag a) (N.oldFlag b) ↔ N.SameEdge a b := by
    intro N x y a b
    let B := N.toMap.addEdge x y
    let cls : Fin (N.F + 4) → Option (Quot N.eStep) := fun z =>
      if h : z.1 < N.F then some (Quot.mk N.eStep ⟨z.1, h⟩) else none
    constructor
    · intro h
      have hinv : ∀ u v, B.eStep u v → cls u = cls v := by
        intro u v huv; rcases huv with rfl | rfl
        · rcases N.toMap.cases_add4 u with ⟨w, rfl⟩ | rfl | rfl | rfl | rfl
          · change cls (N.oldFlag w) = cls (N.extT0 (N.oldFlag w)); rw [Map.extT0_old]
            simp [cls, Map.oldFlag, w.2, (N.t0 w).2]; exact N.sameEdge_t0 w
          · change cls N.newFlag0 = cls (N.extT0 N.newFlag0); rw [Map.extT0_new0]
            simp [cls, Map.newFlag0, Map.newFlag1]
          · change cls N.newFlag1 = cls (N.extT0 N.newFlag1); rw [Map.extT0_new1]
            simp [cls, Map.newFlag0, Map.newFlag1]
          · change cls N.newFlag2 = cls (N.extT0 N.newFlag2); rw [Map.extT0_new2]
            simp [cls, Map.newFlag2, Map.newFlag3]
          · change cls N.newFlag3 = cls (N.extT0 N.newFlag3); rw [Map.extT0_new3]
            simp [cls, Map.newFlag2, Map.newFlag3]
        · rcases N.toMap.cases_add4 u with ⟨w, rfl⟩ | rfl | rfl | rfl | rfl
          · change cls (N.oldFlag w) = cls (N.extT2 (N.oldFlag w)); rw [Map.extT2_old]
            simp [cls, Map.oldFlag, w.2, (N.t2 w).2]; exact N.sameEdge_t2 w
          · change cls N.newFlag0 = cls (N.extT2 N.newFlag0); rw [Map.extT2_new0]
            simp [cls, Map.newFlag0, Map.newFlag2]
          · change cls N.newFlag1 = cls (N.extT2 N.newFlag1); rw [Map.extT2_new1]
            simp [cls, Map.newFlag1, Map.newFlag3]
          · change cls N.newFlag2 = cls (N.extT2 N.newFlag2); rw [Map.extT2_new2]
            simp [cls, Map.newFlag0, Map.newFlag2]
          · change cls N.newFlag3 = cls (N.extT2 N.newFlag3); rw [Map.extT2_new3]
            simp [cls, Map.newFlag1, Map.newFlag3]
      have hgen : ∀ u v, Relation.EqvGen B.eStep u v → cls u = cls v := fun u v hg => by
        induction hg with
        | refl _ => rfl
        | symm _ _ _ ih => exact ih.symm
        | trans _ _ _ _ _ ih1 ih2 => exact ih1.trans ih2
        | rel _ _ hr => exact hinv _ _ hr
      have heq := hgen _ _ (Map.sameEdge_iff_eqvGen.mp h)
      simp [cls, Map.oldFlag, a.2, b.2] at heq
      exact heq
    · intro h
      have hgen : ∀ u v, Relation.EqvGen N.eStep u v →
          Relation.EqvGen B.eStep (N.oldFlag u) (N.oldFlag v) := fun u v hg => by
        induction hg with
        | refl _ => exact Relation.EqvGen.refl _
        | symm _ _ _ ih => exact ih.symm
        | trans _ _ _ _ _ ih1 ih2 => exact Relation.EqvGen.trans _ _ _ ih1 ih2
        | rel u v hr =>
          rcases hr with rfl | rfl
          · exact Relation.EqvGen.rel _ _ (Or.inl (Map.extT0_old N.toMap u).symm)
          · exact Relation.EqvGen.rel _ _ (Or.inr (Map.extT2_old N.toMap u).symm)
      exact Map.sameEdge_iff_eqvGen.mpr (hgen a b (Map.sameEdge_iff_eqvGen.mp h))
  have hse_new_not_old : ∀ (N : NodeMap) (x y w : Fin N.F),
      ¬ (N.addEdge x y).SameEdge N.newFlag2 (N.oldFlag w) := by
    intro N x y w h
    let B := N.toMap.addEdge x y
    let cls : Fin (N.F + 4) → Bool := fun z => decide (z.1 < N.F)
    have hinv : ∀ u v, B.eStep u v → cls u = cls v := by
      intro u v huv; rcases huv with rfl | rfl
      · rcases N.toMap.cases_add4 u with ⟨z, rfl⟩ | rfl | rfl | rfl | rfl
        · change cls (N.oldFlag z) = cls (N.extT0 (N.oldFlag z)); rw [Map.extT0_old]
          simp [cls, Map.oldFlag, z.2, (N.t0 z).2]
        · change cls N.newFlag0 = cls (N.extT0 N.newFlag0); rw [Map.extT0_new0]; simp [cls, Map.newFlag0, Map.newFlag1]
        · change cls N.newFlag1 = cls (N.extT0 N.newFlag1); rw [Map.extT0_new1]; simp [cls, Map.newFlag0, Map.newFlag1]
        · change cls N.newFlag2 = cls (N.extT0 N.newFlag2); rw [Map.extT0_new2]; simp [cls, Map.newFlag2, Map.newFlag3]
        · change cls N.newFlag3 = cls (N.extT0 N.newFlag3); rw [Map.extT0_new3]; simp [cls, Map.newFlag2, Map.newFlag3]
      · rcases N.toMap.cases_add4 u with ⟨z, rfl⟩ | rfl | rfl | rfl | rfl
        · change cls (N.oldFlag z) = cls (N.extT2 (N.oldFlag z)); rw [Map.extT2_old]
          simp [cls, Map.oldFlag, z.2, (N.t2 z).2]
        · change cls N.newFlag0 = cls (N.extT2 N.newFlag0); rw [Map.extT2_new0]; simp [cls, Map.newFlag0, Map.newFlag2]
        · change cls N.newFlag1 = cls (N.extT2 N.newFlag1); rw [Map.extT2_new1]; simp [cls, Map.newFlag1, Map.newFlag3]
        · change cls N.newFlag2 = cls (N.extT2 N.newFlag2); rw [Map.extT2_new2]; simp [cls, Map.newFlag0, Map.newFlag2]
        · change cls N.newFlag3 = cls (N.extT2 N.newFlag3); rw [Map.extT2_new3]; simp [cls, Map.newFlag1, Map.newFlag3]
    have hgen : ∀ u v, Relation.EqvGen B.eStep u v → cls u = cls v := fun u v hg => by
      induction hg with
      | refl _ => rfl
      | symm _ _ _ ih => exact ih.symm
      | trans _ _ _ _ _ ih1 ih2 => exact ih1.trans ih2
      | rel _ _ hr => exact hinv _ _ hr
    have heq := hgen _ _ (Map.sameEdge_iff_eqvGen.mp h)
    simp [cls, Map.newFlag2, Map.oldFlag, w.2] at heq
  have hse_new2_all : ∀ (N : NodeMap) (x y : Fin N.F) (z : Fin (N.F + 4)),
      N.F ≤ z.1 → (N.addEdge x y).SameEdge z N.newFlag2 := by
    intro N x y z hz
    let B := N.addEdge x y
    rcases N.toMap.cases_add4 z with ⟨w, rfl⟩ | rfl | rfl | rfl | rfl
    · exfalso; have := w.2; simp [Map.oldFlag] at hz; omega
    · exact (B.sameEdge_t2 N.newFlag0).trans (by rw [show B.t2 N.newFlag0 = N.newFlag2 from Map.extT2_new0 N.toMap])
    · exact ((B.sameEdge_t0 N.newFlag1).trans (by rw [show B.t0 N.newFlag1 = N.newFlag0 from Map.extT0_new1 N.toMap])).trans
        ((B.sameEdge_t2 N.newFlag0).trans (by rw [show B.t2 N.newFlag0 = N.newFlag2 from Map.extT2_new0 N.toMap]))
    · exact B.sameEdge_refl _
    · exact (B.sameEdge_t0 N.newFlag3).trans (by rw [show B.t0 N.newFlag3 = N.newFlag2 from Map.extT0_new3 N.toMap])
  suffices hstep : ∀ k (hk : k ≤ r),
      ∃ (M' : NodeMap) (emb : Fin M.F ↪ Fin M'.F) (f' : Fin M'.F)
        (bg : Fin k → Fin M'.F),
        M'.IsValid ∧ M'.eulerChar = M.eulerChar ∧ (∀ a, M'.IsNode a ↔ M.IsNode a) ∧
        (∀ z : Fin M.F, M'.lab (emb z) = M.lab z) ∧
        (∀ z : Fin M.F, M'.t0 (emb z) = emb (M.t0 z)) ∧
        (∀ a b : Fin M.F, M'.SameEdge (emb a) (emb b) ↔ M.SameEdge a b) ∧
        ((∀ z : Fin M.F, ∃ v, M.lab z = some v) → ∀ z : Fin M'.F, ∃ v, M'.lab z = some v) ∧
        M'.faceLength f' = r ∧
        (∀ i : Fin r, M'.lab (M'.faceStep^[i.1] f') = some ω[i]) ∧
        (∀ i : Fin k, ∀ w : Fin M.F, ¬ M'.SameEdge (M'.faceStep^[i.1] f') (emb w)) ∧
        (∀ z : Fin M'.F, (∀ i : Fin k, ¬ M'.SameEdge z (M'.faceStep^[i.1] f')) →
          ∃ w : Fin M.F, M'.SameEdge z (emb w)) ∧
        (∀ t : Fin k,
          M'.AppearsAround (bg t) [ω[t.1]'(by omega), ω[(t.1 + 1) % r]'(Nat.mod_lt _ (by omega))] ∧
          ¬ M'.SameFace f' (bg t)) ∧
        (∀ t₁ t₂ : Fin k, t₁ ≠ t₂ → ¬ M'.SameFace (bg t₁) (bg t₂)) ∧
        (∀ f₀ : Fin M.F, ¬ M.SameFace f f₀ →
          ¬ M'.SameFace f' (emb f₀) ∧
          (∀ t : Fin k, ¬ M'.SameFace (bg t) (emb f₀)) ∧
          (∀ f₁ : Fin M.F, M'.SameFace (emb f₀) (emb f₁) ↔ M.SameFace f₀ f₁) ∧
          (∀ n : ℕ, M'.faceStep^[n] (emb f₀) = emb (M.faceStep^[n] f₀)) ∧
          M'.faceLength (emb f₀) = M.faceLength f₀ ∧
          (∀ ω', M.AppearsAround f₀ ω' → M'.AppearsAround (emb f₀) ω')) by
    obtain ⟨M', emb, f', bg, h1, h2, h3', h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14⟩ := hstep r (le_refl r)
    exact ⟨M', emb, f', bg, h1, h2, h3', h4, h5, h6, h7, h8, h9, appearsAround_of_len_lab h8 h9,
      h10, h11, h12, h13, h14⟩
  intro k
  induction k with
  | zero =>
    intro _
    exact ⟨M, Function.Embedding.refl _, f, fun t => Fin.elim0 t, hM, rfl, fun _ => Iff.rfl,
      fun _ => rfl, fun _ => rfl, fun _ _ => Iff.rfl, fun h => h,
      hlen, hlab, fun i => Fin.elim0 i, fun z _ => ⟨z, M.sameEdge_refl z⟩,
      fun t => Fin.elim0 t, fun t => Fin.elim0 t,
      fun f₀ hf₀ => ⟨hf₀, fun t => Fin.elim0 t, fun _ => Iff.rfl, fun _ => rfl, rfl, fun _ h => h⟩⟩
  | succ k ih =>
    intro hk
    obtain ⟨M₁, emb₁, f₁, bg₁, hM₁v, hM₁χ, hM₁N, hlab_e₁, ht0_e₁, hse_e₁, hall₁,
      hfl₁, hlab₁, hfresh₁, hcov₁, hbg₁, hbg₁_dist, hunt₁⟩ := ih (by omega)
    let x := M₁.faceStep^[k] f₁
    let y := M₁.faceStep x
    have hx_sf : M₁.SameFace f₁ x := M₁.sameFace_faceStep_iterate f₁ k
    have hx_fl : M₁.faceLength x = r := (hM₁v.1.faceLength_eq_of_sameFace hx_sf).trans hfl₁
    have hx_lab : M₁.lab x = some ω[k] := hlab₁ ⟨k, by omega⟩
    have hy_eq : y = M₁.faceStep^[(k + 1) % r] f₁ := by
      dsimp only [y, x]; rw [← Function.iterate_succ_apply' M₁.faceStep k f₁,
        faceStep_iterate_mod' (k + 1), hfl₁]
    have hy_lab : M₁.lab y = some (ω[(k + 1) % r]'(Nat.mod_lt _ (by omega))) := by
      rw [hy_eq]; exact hlab₁ ⟨(k + 1) % r, Nat.mod_lt _ (by omega)⟩
    have hne_uv : ω[k]'(by omega) ≠ ω[(k + 1) % r]'(Nat.mod_lt _ (by omega)) := fun h => by
      have := (List.Nodup.getElem_inj_iff hnd).mp h
      by_cases hkr : k + 1 < r
      · rw [Nat.mod_eq_of_lt hkr] at this; omega
      · have hkr' : k + 1 = r := by omega
        rw [hkr', Nat.mod_self] at this; omega
    have hxy : M₁.SameFaceOrbit x y := ⟨1, rfl⟩
    have hne_xy : x ≠ y := fun h => hne_uv (Option.some.inj (hx_lab.symm.trans ((congrArg M₁.lab h).trans hy_lab)))
    obtain ⟨hM₂v, hM₂χ, hM₂N, hbg_app, hneq_lr, hsf_y2, hstep_new2, hlab_new2, _, _, hunt₂⟩ :=
      M₁.addEdge_bigon_and_shrunk hM₁v hx_lab hy_lab hne_uv
    let M₂ := M₁.addEdge x y
    let emb₂ : Fin M.F ↪ Fin M₂.F := emb₁.trans ⟨M₁.oldFlag, M₁.oldFlag_injective⟩
    have hfl_sh : M₂.faceLength (M₁.oldFlag y) = r := by
      have ⟨_, hR⟩ := Map.faceLength_addEdge hM₁v.1 hxy hne_xy (by omega : 1 < M₁.faceLength x) rfl
      change (M₁.toMap.addEdge x y).faceLength (M₁.oldFlag y) = r
      rw [hR, hx_fl]; omega
    obtain ⟨_, _, _, hprefR, hRL, _⟩ :=
      Map.addEdge_faceStep_prefix hM₁v.1 hxy hne_xy (by omega : 1 < M₁.faceLength x) rfl
    have hsh_step : ∀ j < r - 1, M₂.faceStep^[j] (M₁.oldFlag y) = M₁.oldFlag (M₁.faceStep^[1 + j] x) :=
      fun j hj => hprefR j (by omega)
    have hsh_last : M₂.faceStep^[r - 1] (M₁.oldFlag y) = M₁.newFlag2 := by
      rw [show r - 1 = M₁.faceLength x - 1 by omega]; exact hRL
    have hsh_lab : ∀ j < r, M₂.lab (M₂.faceStep^[j] (M₁.oldFlag y)) =
        some (ω[(k + 1 + j) % r]'(Nat.mod_lt _ (by omega))) := by
      intro j hj
      by_cases hj' : j < r - 1
      · rw [hsh_step j hj']
        simp only [M₂, Map.oldFlag, (M₁.faceStep^[1 + j] x).2, ↓reduceDIte]
        have heq : M₁.faceStep^[1 + j] x = M₁.faceStep^[(k + 1 + j) % r] f₁ := by
          dsimp only [x]; rw [← Function.iterate_add_apply, faceStep_iterate_mod', hfl₁]; congr 2; omega
        rw [heq]; exact hlab₁ ⟨(k + 1 + j) % r, Nat.mod_lt _ (by omega)⟩
      · have hj_eq : j = r - 1 := by omega
        rw [hj_eq, hsh_last, hlab_new2]
        congr 2
        rw [show k + 1 + (r - 1) = k + r by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    let shift := (r - (k + 1)) % r
    let f₂ : Fin M₂.F := M₂.faceStep^[shift] (M₁.oldFlag y)
    have hf₂_sf : M₂.SameFace (M₁.oldFlag y) f₂ := M₂.sameFace_faceStep_iterate _ shift
    have hf₂_fl : M₂.faceLength f₂ = r :=
      (hM₂v.1.faceLength_eq_of_sameFace hf₂_sf).trans hfl_sh
    -- Express `M₂.faceStep^[i] f₂`:
    -- For `i < k`: `M₁.oldFlag (M₁.faceStep^[i] f₁)`.
    -- For `i = k`: `M₁.newFlag2`!
    have hf₂_eq_lt : ∀ i < k, M₂.faceStep^[i] f₂ = M₁.oldFlag (M₁.faceStep^[i] f₁) := by
      intro i hi
      dsimp only [f₂]
      rw [← Function.iterate_add_apply, faceStep_iterate_mod', hfl_sh]
      have hmod : (i + shift) % r = i + (r - (k + 1)) := by
        dsimp only [shift]
        by_cases hkr : k + 1 < r
        · rw [Nat.mod_eq_of_lt (by omega : r - (k + 1) < r), Nat.mod_eq_of_lt (by omega)]
        · have : k + 1 = r := by omega
          rw [this, Nat.sub_self, Nat.zero_mod, add_zero]
          exact Nat.mod_eq_of_lt (by omega)
      rw [hmod, hsh_step _ (by omega)]
      congr 1; dsimp only [x]
      rw [← Function.iterate_add_apply, faceStep_iterate_mod', hfl₁]
      congr 2
      rw [show 1 + (i + (r - (k + 1))) + k = i + r by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    have hf₂_eq_k : M₂.faceStep^[k] f₂ = M₁.newFlag2 := by
      dsimp only [f₂]
      rw [← Function.iterate_add_apply, faceStep_iterate_mod', hfl_sh]
      have hmod : (k + shift) % r = r - 1 := by
        dsimp only [shift]
        by_cases hkr : k + 1 < r
        · rw [Nat.mod_eq_of_lt (by omega : r - (k + 1) < r),
            show k + (r - (k + 1)) = r - 1 by omega, Nat.mod_eq_of_lt (by omega)]
        · have : k + 1 = r := by omega
          rw [this, Nat.sub_self, Nat.zero_mod, add_zero, show k = r - 1 by omega, Nat.mod_eq_of_lt (by omega)]
      rw [hmod, hsh_last]
    have hf₂_lab : ∀ i : Fin r, M₂.lab (M₂.faceStep^[i.1] f₂) = some ω[i] := by
      intro i
      dsimp only [f₂]
      rw [← Function.iterate_add_apply, faceStep_iterate_mod', hfl_sh]
      rw [hsh_lab _ (Nat.mod_lt _ (by omega))]
      congr 2
      rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
      dsimp only [shift]
      by_cases hkr : k + 1 < r
      · rw [Nat.mod_eq_of_lt (by omega : r - (k + 1) < r),
          show k + 1 + (i.1 + (r - (k + 1))) = i.1 + r by omega,
          Nat.add_mod_right, Nat.mod_eq_of_lt i.2]
      · have hkr' : k + 1 = r := by omega
        rw [hkr', Nat.sub_self, Nat.zero_mod, add_zero, Nat.add_mod_left, Nat.mod_eq_of_lt i.2]
    let bg₂ : Fin (k + 1) → Fin M₂.F := fun t =>
      if ht : t.1 < k then M₁.oldFlag (bg₁ ⟨t.1, ht⟩) else M₁.oldFlag x
    refine ⟨M₂, emb₂, f₂, bg₂, hM₂v, hM₂χ.trans hM₁χ, fun a => (hM₂N a).trans (hM₁N a),
      fun z => by simp [M₂, emb₂, Map.oldFlag, (emb₁ z).2, hlab_e₁ z],
      fun z => by change M₁.extT0 (M₁.oldFlag (emb₁ z)) = M₁.oldFlag (emb₁ (M.t0 z)); rw [Map.extT0_old, ht0_e₁ z],
      fun a b => (hse_old M₁ x y (emb₁ a) (emb₁ b)).trans (hse_e₁ a b),
      fun hall z => ?_, hf₂_fl, hf₂_lab, ?_, ?_, ?_, ?_, ?_⟩
    · have hallM₁ := hall₁ hall
      rcases M₁.toMap.cases_add4 z with ⟨w, rfl⟩ | rfl | rfl | rfl | rfl
      · simp [M₂, Map.oldFlag, w.2]; exact hallM₁ w
      · exact ⟨ω[k], by simp [M₂, Map.newFlag0, hx_lab]⟩
      · exact ⟨ω[(k + 1) % r]'(Nat.mod_lt _ (by omega)), by simp [M₂, Map.newFlag1, hy_lab]⟩
      · exact ⟨ω[k], by simp [M₂, Map.newFlag2, hx_lab]⟩
      · exact ⟨ω[(k + 1) % r]'(Nat.mod_lt _ (by omega)), by simp [M₂, Map.newFlag3, hy_lab]⟩
    · intro i w
      by_cases hik : i.1 < k
      · rw [hf₂_eq_lt i.1 hik]
        exact fun h => hfresh₁ ⟨i.1, hik⟩ w ((hse_old M₁ x y _ _).mp h)
      · have hik' : i.1 = k := by omega
        rw [hik', hf₂_eq_k]
        exact hse_new_not_old M₁ x y (emb₁ w)
    · intro z hz
      by_cases hlt : z.1 < M₁.F
      · let z₁ : Fin M₁.F := ⟨z.1, hlt⟩
        have hz_eq : z = M₁.oldFlag z₁ := Fin.ext rfl
        rw [hz_eq]
        obtain ⟨w, hw⟩ := hcov₁ z₁ (fun i hi => by
          have hzi : ¬ M₂.SameEdge z (M₂.faceStep^[i.1] f₂) := hz ⟨i.1, by omega⟩
          rw [hz_eq, hf₂_eq_lt i.1 i.2] at hzi
          exact hzi ((hse_old M₁ x y z₁ _).mpr hi))
        exact ⟨w, (hse_old M₁ x y z₁ (emb₁ w)).mpr hw⟩
      · exfalso
        have hge : M₁.F ≤ z.1 := by omega
        exact hz ⟨k, by omega⟩ (hf₂_eq_k ▸ hse_new2_all M₁ x y z hge)
    · intro t
      dsimp only [bg₂]
      split_ifs with ht
      · have hnot_sf : ¬ M₁.SameFace x (bg₁ ⟨t.1, ht⟩) := fun h =>
          (hbg₁ ⟨t.1, ht⟩).2 (hx_sf.trans h)
        obtain ⟨_, hnot_y, happ⟩ := hunt₂ (bg₁ ⟨t.1, ht⟩) hnot_sf
        exact ⟨happ _ (hbg₁ ⟨t.1, ht⟩).1, fun h => hnot_y (hf₂_sf.trans h)⟩
      · have htk : t.1 = k := by omega
        exact ⟨by simpa only [htk] using hbg_app, fun h => hneq_lr (h.symm.trans hf₂_sf.symm)⟩
    · intro t₁ t₂ hne_t
      dsimp only [bg₂]
      by_cases h1 : t₁.1 < k <;> by_cases h2 : t₂.1 < k
      · simp only [h1, h2, ↓reduceDIte]
        have hnot1 : ¬ M₁.SameFace x (bg₁ ⟨t₁.1, h1⟩) := fun h => (hbg₁ ⟨t₁.1, h1⟩).2 (hx_sf.trans h)
        rw [addEdge_sameFace_untouched_iff hM₁v.1 hxy hne_xy hnot1]
        exact hbg₁_dist ⟨t₁.1, h1⟩ ⟨t₂.1, h2⟩ (fun h => hne_t (Fin.ext (Fin.mk.inj h)))
      · simp only [h1, h2, ↓reduceDIte]
        have hnot1 : ¬ M₁.SameFace x (bg₁ ⟨t₁.1, h1⟩) := fun h => (hbg₁ ⟨t₁.1, h1⟩).2 (hx_sf.trans h)
        exact fun h => (hunt₂ _ hnot1).1 h.symm
      · simp only [h1, h2, ↓reduceDIte]
        have hnot2 : ¬ M₁.SameFace x (bg₁ ⟨t₂.1, h2⟩) := fun h => (hbg₁ ⟨t₂.1, h2⟩).2 (hx_sf.trans h)
        exact (hunt₂ _ hnot2).1
      · exfalso; exact hne_t (Fin.ext (by omega))
    · intro f₀ hf₀
      obtain ⟨hnot_f₁, hnot_bg₁, hsf₁_iff, hiter₁, hfl₁_0, happ₁⟩ := hunt₁ f₀ hf₀
      have hnot_x : ¬ M₁.SameFace x (emb₁ f₀) := fun h => hnot_f₁ (hx_sf.trans h)
      obtain ⟨hnot_bg_new, hnot_y_f0, happ₂⟩ := hunt₂ (emb₁ f₀) hnot_x
      have hiter₂ : ∀ n : ℕ, M₂.faceStep^[n] (emb₂ f₀) = emb₂ (M.faceStep^[n] f₀) := by
        intro n; induction n with
        | zero => rfl
        | succ n ihn =>
          rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ihn]
          have hstep := Map.addEdge_faceStep_untouched hM₁v.1 hxy (u := emb₁ (M.faceStep^[n] f₀))
            (fun h => hnot_x (h.trans (by
              have := M₁.sameFace_faceStep_iterate (emb₁ f₀) n
              rw [hiter₁ n] at this; exact this.symm)))
          have h1 := hiter₁ (n + 1)
          rw [Function.iterate_succ_apply', Function.iterate_succ_apply', hiter₁ n] at h1
          exact hstep.trans (congrArg M₁.oldFlag h1)
      have hfl₂_0 : M₂.faceLength (emb₂ f₀) = M.faceLength f₀ :=
        (Map.addEdge_faceLength_untouched hM₁v.1 hxy hnot_x).trans hfl₁_0
      refine ⟨fun h => hnot_y_f0 (hf₂_sf.trans h), fun t => ?_, fun f₁ => ?_, hiter₂, hfl₂_0,
        fun ω' hω' => happ₂ ω' (happ₁ ω' hω')⟩
      · dsimp only [bg₂]
        split_ifs with ht
        · intro h
          exact hnot_bg₁ ⟨t.1, ht⟩ ((addEdge_sameFace_untouched_iff hM₁v.1 hxy hne_xy hnot_x).mp h.symm).symm
        · exact hnot_bg_new
      · exact (addEdge_sameFace_untouched_iff hM₁v.1 hxy hne_xy hnot_x).trans (hsf₁_iff f₁)

/-- Existential wrapper around `NodeMap.addLabeledLeaf` to keep `M'` opaque during proofs. -/
private theorem addLabeledLeaf_step {M : NodeMap} (hM : M.IsValid) (x : Fin M.F)
    {v : ℕ} (hv : ¬ M.IsNode v) :
    ∃ (M' : NodeMap) (emb : Fin M.F ↪ Fin M'.F),
      M'.IsValid ∧ M'.eulerChar = M.eulerChar ∧
      (∀ w, M'.IsNode w ↔ M.IsNode w ∨ w = v) ∧
      M'.faceLength (emb x) = M.faceLength x + 2 ∧
      (∀ j < M.faceLength x, M'.faceStep^[j] (emb x) = emb (M.faceStep^[j] x) ∧
        M'.lab (M'.faceStep^[j] (emb x)) = M.lab (M.faceStep^[j] x)) ∧
      M'.lab (M'.faceStep^[M.faceLength x] (emb x)) = M.lab x ∧
      M'.lab (M'.faceStep^[M.faceLength x + 1] (emb x)) = some v ∧
      (∀ f₀ : Fin M.F, ¬ M.SameFace x f₀ →
        ¬ M'.SameFace (emb x) (emb f₀) ∧
        (∀ f₁ : Fin M.F, M'.SameFace (emb f₀) (emb f₁) ↔ M.SameFace f₀ f₁) ∧
        (∀ ω, M.AppearsAround f₀ ω → M'.AppearsAround (emb f₀) ω)) := by
  obtain ⟨hfl, hpref, _, hmlab, _, hm1lab⟩ := M.addLabeledLeaf_face_trace hM.1 x v
  refine ⟨M.addLabeledLeaf x v, ⟨M.oldFlag, M.oldFlag_injective⟩,
    M.addLabeledLeaf_isValid hM x hv, M.addLabeledLeaf_eulerChar hM x v,
    M.addLabeledLeaf_isNode_iff x v, hfl, hpref, hmlab, hm1lab, fun f₀ hf₀ => ?_⟩
  have hsf_iff : ∀ a b : Fin M.F,
      (M.addLabeledLeaf x v).SameFace (M.oldFlag a) (M.oldFlag b) ↔ M.SameFace a b :=
    fun a b => Map.sameFace_addLeaf_old_iff hM.1 x
  exact ⟨fun h => hf₀ ((hsf_iff x f₀).mp h), fun f₁ => hsf_iff f₀ f₁,
    fun ω hω => M.addLabeledLeaf_appearsAround_untouched hM.1 v hf₀ hω⟩

/-- Existential wrapper around `NodeMap.addEdge_triangle_and_shrunk` to keep `M'` opaque. -/
private theorem addEdge_triangle_step {M : NodeMap} (hM : M.IsValid) {x : Fin M.F}
    (hL4 : 4 ≤ M.faceLength x) {u v w : ℕ}
    (hu : M.lab x = some u) (hv : M.lab (M.faceStep x) = some v)
    (hw : M.lab (M.faceStep^[2] x) = some w) :
    ∃ (M' : NodeMap) (emb : Fin M.F ↪ Fin M'.F) (f_tri f_sh : Fin M'.F),
      M'.IsValid ∧ M'.eulerChar = M.eulerChar ∧ (∀ a, M'.IsNode a ↔ M.IsNode a) ∧
      M'.AppearsAround f_tri [u, v, w] ∧
      ¬ M'.SameFace f_tri f_sh ∧
      M'.faceLength f_sh = M.faceLength x - 1 ∧
      (∀ j < M.faceLength x - 2, M'.lab (M'.faceStep^[j] f_sh) = M.lab (M.faceStep^[2 + j] x)) ∧
      M'.lab (M'.faceStep^[M.faceLength x - 2] f_sh) = some u ∧
      (∀ f₀ : Fin M.F, ¬ M.SameFace x f₀ →
        ¬ M'.SameFace f_tri (emb f₀) ∧
        ¬ M'.SameFace f_sh (emb f₀) ∧
        (∀ f₁ : Fin M.F, M'.SameFace (emb f₀) (emb f₁) ↔ M.SameFace f₀ f₁) ∧
        (∀ ω, M.AppearsAround f₀ ω → M'.AppearsAround (emb f₀) ω)) := by
  obtain ⟨h1, h2, h3, _, h4, h5, h6, h7, _, h8, h9⟩ :=
    M.addEdge_triangle_and_shrunk hM hL4 hu hv hw
  exact ⟨M.addEdge x (M.faceStep^[2] x), ⟨M.oldFlag, M.oldFlag_injective⟩,
    M.oldFlag x, M.oldFlag (M.faceStep^[2] x), h1, h2, h3, h4, h5, h6,
    fun j hj => (h7 j hj).2, h8, h9⟩

/-- **Drawing the cap inside the `m`-gon face `C` (Lemma 8.7):**
given a simple face `f_C` of exact length `m ≥ 4` carrying `C = [c_0, …, c_{m-1}]` (`C.Nodup`) and
fresh vertex labels `C' = [c'_0, …, c'_{m-1}]` (`C'.length = m`, `C'.Nodup`, disjoint from
`M.IsNode`), draws the cap vertices `C'` and triangles inside `f_C`, producing `2m` pairwise
distinct triangular faces:
* `tri1 r` carrying `[C'[r], C[r], C[(r+1)%m]]`,
* `tri2 r` carrying `[C'[r], C[(r+1)%m], C'[(r+1)%m]]`,
while preserving `IsValid`, `eulerChar`, all untouched faces, and adding precisely `C'` as nodes. -/
private def CapIndInv (M : NodeMap) (f_C : Fin M.F) (C C' : List ℕ)
    (h4 : 4 ≤ C.length) (hC'_len : C'.length = C.length) (r : ℕ) (hrm : r ≤ C.length) : Prop :=
  ∃ (M₁ : NodeMap) (emb : Fin M.F ↪ Fin M₁.F) (f_rem : Fin M₁.F)
    (t1 : Fin r → Fin M₁.F) (t2 : Fin (r - 1) → Fin M₁.F),
    M₁.IsValid ∧ M₁.eulerChar = M.eulerChar ∧
    (∀ v, M₁.IsNode v ↔ M.IsNode v ∨ ∃ j, ∃ (_ : j < r), C'[j]'(by omega) = v) ∧
    M₁.faceLength f_rem = C.length + 1 ∧
    (∀ i : Fin (C.length + 1), M₁.lab (M₁.faceStep^[i.1] f_rem) =
      some (if h1 : i.1 < r then C'[i.1]'(by omega)
            else if h2 : i.1 < C.length then C[i.1]'h2
            else C[0]'(by omega))) ∧
    (∀ j : Fin r,
      M₁.AppearsAround (t1 j) [C'[j.1]'(by omega), C[j.1]'(by omega), C[(j.1 + 1) % C.length]'(Nat.mod_lt _ (by omega))] ∧
      ¬ M₁.SameFace f_rem (t1 j)) ∧
    (∀ j : Fin (r - 1),
      M₁.AppearsAround (t2 j) [C'[j.1]'(by omega), C[j.1 + 1]'(by omega), C'[j.1 + 1]'(by omega)] ∧
      ¬ M₁.SameFace f_rem (t2 j)) ∧
    (∀ a b : Fin r, a ≠ b → ¬ M₁.SameFace (t1 a) (t1 b)) ∧
    (∀ a b : Fin (r - 1), a ≠ b → ¬ M₁.SameFace (t2 a) (t2 b)) ∧
    (∀ a : Fin r, ∀ b : Fin (r - 1), ¬ M₁.SameFace (t1 a) (t2 b)) ∧
    (∀ f₀ : Fin M.F, ¬ M.SameFace f_C f₀ →
      ¬ M₁.SameFace f_rem (emb f₀) ∧
      (∀ j : Fin r, ¬ M₁.SameFace (t1 j) (emb f₀)) ∧
      (∀ j : Fin (r - 1), ¬ M₁.SameFace (t2 j) (emb f₀)) ∧
      (∀ f₁ : Fin M.F, M₁.SameFace (emb f₀) (emb f₁) ↔ M.SameFace f₀ f₁) ∧
      (∀ ω', M.AppearsAround f₀ ω' → M₁.AppearsAround (emb f₀) ω'))

private theorem addCapInFace_base {M : NodeMap} (hM : M.IsValid) {f_C : Fin M.F} {C C' : List ℕ}
    (h4 : 4 ≤ C.length) (hC'_len : C'.length = C.length)
    (hC'_fresh : ∀ v ∈ C', ¬ M.IsNode v)
    (hlen : M.faceLength f_C = C.length)
    (hlab : ∀ i : Fin C.length, M.lab (M.faceStep^[i.1] f_C) = some C[i]) :
    CapIndInv M f_C C C' h4 hC'_len 1 (by omega) := by
  let m := C.length
  have hm4 : 4 ≤ m := h4
  obtain ⟨M_a, emb_a, hMa_v, hMa_χ, hMa_N, hMa_fl, hMa_pref, hMa_mlab, hMa_m1lab, hunt_a⟩ :=
    addLabeledLeaf_step hM f_C (v := C'[0]'(by omega)) (hC'_fresh _ (List.getElem_mem _))
  rw [hlen] at hMa_fl hMa_pref hMa_mlab hMa_m1lab
  let x : Fin M_a.F := M_a.faceStep^[m + 1] (emb_a f_C)
  have hx_sf : M_a.SameFace (emb_a f_C) x := M_a.sameFace_faceStep_iterate _ (m + 1)
  have hx_fl : M_a.faceLength x = m + 2 := (hMa_v.1.faceLength_eq_of_sameFace hx_sf).trans hMa_fl
  have hx_step : ∀ j, M_a.faceStep^[j] x = M_a.faceStep^[(m + 1 + j) % (m + 2)] (emb_a f_C) := by
    intro j; dsimp only [x]; rw [← Function.iterate_add_apply, faceStep_iterate_mod', hMa_fl]; congr 2; omega
  have hx0_lab : M_a.lab x = some (C'[0]'(by omega)) := hMa_m1lab
  have hx1_lab : M_a.lab (M_a.faceStep x) = some (C[0]'(by omega)) := by
    have h1 : M_a.faceStep x = M_a.faceStep^[1] x := rfl
    rw [h1, hx_step 1, show (m + 1 + 1) % (m + 2) = 0 by exact Nat.mod_self _]
    exact (hMa_pref 0 (by omega)).2.trans (hlab ⟨0, by omega⟩)
  have hx2_lab : M_a.lab (M_a.faceStep^[2] x) = some (C[1]'(by omega)) := by
    rw [hx_step 2, show (m + 1 + 2) % (m + 2) = 1 by
      rw [show m + 1 + 2 = (m + 2) + 1 by omega, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]]
    exact (hMa_pref 1 (by omega)).2.trans (hlab ⟨1, by omega⟩)
  obtain ⟨M_b, emb_b0, f_tri0, f_sh0, hMb_v, hMb_χ, hMb_N, htri0_app, hneq_0, hfl_y,
    hsh_y, hsh_y_last, hunt_b⟩ :=
    addEdge_triangle_step hMa_v (by omega : 4 ≤ M_a.faceLength x) hx0_lab hx1_lab hx2_lab
  let emb_b : Fin M.F ↪ Fin M_b.F := emb_a.trans emb_b0
  let f_rem : Fin M_b.F := M_b.faceStep^[m] f_sh0
  have hfl_y' : M_b.faceLength f_sh0 = m + 1 := by omega
  have hf_rem_sf : M_b.SameFace f_sh0 f_rem := M_b.sameFace_faceStep_iterate _ m
  have hf_rem_fl : M_b.faceLength f_rem = m + 1 :=
    (hMb_v.1.faceLength_eq_of_sameFace hf_rem_sf).trans hfl_y'
  have hf_rem_lab : ∀ i : Fin (C.length + 1), M_b.lab (M_b.faceStep^[i.1] f_rem) =
      some (if h1 : i.1 < 1 then C'[i.1]'(by omega)
            else if h2 : i.1 < C.length then C[i.1]'h2
            else C[0]'(by omega)) := by
    intro i
    dsimp only [f_rem]
    rw [← Function.iterate_add_apply, faceStep_iterate_mod', hfl_y']
    by_cases hi0 : i.1 = 0
    · have hmod : (i.1 + m) % (m + 1) = m := by rw [hi0, zero_add, Nat.mod_eq_of_lt (by omega)]
      rw [hmod, show m = M_a.faceLength x - 2 by omega, hsh_y_last]
      simp [hi0]
    · have hmod : (i.1 + m) % (m + 1) = i.1 - 1 := by
        rw [show i.1 + m = (m + 1) + (i.1 - 1) by omega, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
      rw [hmod]
      have hlt : i.1 - 1 < M_a.faceLength x - 2 := by omega
      rw [hsh_y (i.1 - 1) hlt, hx_step (2 + (i.1 - 1))]
      by_cases him : i.1 < m
      · have hmod2 : (m + 1 + (2 + (i.1 - 1))) % (m + 2) = i.1 := by
          rw [show m + 1 + (2 + (i.1 - 1)) = (m + 2) + i.1 by omega, Nat.add_mod_left,
            Nat.mod_eq_of_lt (by omega)]
        rw [hmod2, (hMa_pref i.1 him).2, hlab ⟨i.1, him⟩]
        simp [show ¬ i.1 < 1 by omega, show i.1 < C.length from him]
      · have him' : i.1 = m := by omega
        have hmod2 : (m + 1 + (2 + (i.1 - 1))) % (m + 2) = m := by
          rw [show m + 1 + (2 + (i.1 - 1)) = (m + 2) + m by omega, Nat.add_mod_left,
            Nat.mod_eq_of_lt (by omega)]
        rw [hmod2, hMa_mlab]
        have hlab0 := hlab ⟨0, by omega⟩
        simp only [Function.iterate_zero_apply] at hlab0
        rw [hlab0]
        simp [show ¬ i.1 < 1 by omega, show ¬ i.1 < C.length from him]
  refine ⟨M_b, emb_b, f_rem, fun _ => f_tri0, fun j => Fin.elim0 j,
    hMb_v, hMb_χ.trans hMa_χ, fun v => ?_, hf_rem_fl, hf_rem_lab, ?_,
    fun j => Fin.elim0 j, fun a b hab => absurd (Fin.ext (by omega)) hab,
    fun j => Fin.elim0 j, fun _ j => Fin.elim0 j, fun f₀ hf₀ => ?_⟩
  · rw [hMb_N v, hMa_N v]
    constructor
    · rintro (h | rfl)
      · exact Or.inl h
      · exact Or.inr ⟨0, by omega, rfl⟩
    · rintro (h | ⟨j, hj, rfl⟩)
      · exact Or.inl h
      · have : j = 0 := by omega
        subst this; exact Or.inr rfl
  · intro j
    have hj0 : j.1 = 0 := by omega
    have h1mod : (0 + 1) % C.length = 1 := Nat.mod_eq_of_lt (by omega)
    refine ⟨?_, fun h => hneq_0 (h.symm.trans hf_rem_sf.symm)⟩
    simpa only [hj0, h1mod] using htri0_app
  · obtain ⟨hnot_a, hsf_a, happ_a⟩ := hunt_a f₀ hf₀
    have hnot_x : ¬ M_a.SameFace x (emb_a f₀) := fun h => hnot_a (hx_sf.trans h)
    obtain ⟨hnot_t0, hnot_y0, hsf_b, happ_b⟩ := hunt_b (emb_a f₀) hnot_x
    refine ⟨fun h => hnot_y0 (hf_rem_sf.trans h), fun _ => hnot_t0, fun j => Fin.elim0 j,
      fun f₁ => (hsf_b (emb_a f₁)).trans (hsf_a f₁),
      fun ω' hω' => happ_b ω' (happ_a ω' hω')⟩

private theorem cap_mod_eq_m {m r i : ℕ} (hr1 : 1 ≤ r) (hrlt : r < m) (hi : i < m + 1)
    (h : (i + (m - r)) % (m + 1) = m) : i = r := by
  by_cases h1 : i + (m - r) < m + 1
  · rw [Nat.mod_eq_of_lt h1] at h; omega
  · rw [show i + (m - r) = (m + 1) + (i + (m - r) - (m + 1)) by omega,
      Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)] at h; omega

private theorem cap_mod_eq_m_sub_1 {m r i : ℕ} (hr1 : 1 ≤ r) (hrlt : r < m) (hi : i < m + 1)
    (h : (i + (m - r)) % (m + 1) = m - 1) : i = r - 1 := by
  by_cases h1 : i + (m - r) < m + 1
  · rw [Nat.mod_eq_of_lt h1] at h; omega
  · rw [show i + (m - r) = (m + 1) + (i + (m - r) - (m + 1)) by omega,
      Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)] at h; omega

private theorem cap_mod_inv {m r i : ℕ} (hrlt : r < m) (hi : i < m + 1) :
    (r + ((i + (m - r)) % (m + 1) + 1)) % (m + 1) = i := by
  rw [show r + ((i + (m - r)) % (m + 1) + 1) = (r + 1) + (i + (m - r)) % (m + 1) by omega,
    Nat.add_mod, Nat.mod_mod, ← Nat.add_mod,
    show r + 1 + (i + (m - r)) = i + (m + 1) by omega,
    Nat.add_mod_right, Nat.mod_eq_of_lt hi]

private theorem addCapInFace_step {M : NodeMap} {f_C : Fin M.F} {C C' : List ℕ}
    (h4 : 4 ≤ C.length) (hC'_len : C'.length = C.length) (hC'_nd : C'.Nodup)
    (hC'_fresh : ∀ v ∈ C', ¬ M.IsNode v)
    {r : ℕ} (hr1 : 1 ≤ r) (hrlt : r < C.length)
    (hprev : CapIndInv M f_C C C' h4 hC'_len r (by omega)) :
    CapIndInv M f_C C C' h4 hC'_len (r + 1) (by omega) := by
  let m := C.length
  have hm4 : 4 ≤ m := h4
  let remLab : (k : ℕ) → k ≤ m → Fin (m + 1) → ℕ := fun k hk i =>
    if h1 : i.1 < k then C'[i.1]'(by omega)
    else if h2 : i.1 < m then C[i.1]'h2
    else C[0]'(by omega)
  obtain ⟨M₁, emb₁, f₁, t1₁, t2₁, hM₁v, hM₁χ, hM₁N, hfl₁, hlab₁, ht1₁, ht2₁,
    ht1₁_dist, ht2₁_dist, ht12₁_dist, hunt₁⟩ := hprev
  have hC'r_fresh : ¬ M₁.IsNode (C'[r]'(by omega)) := by
    rw [hM₁N]
    rintro (h | ⟨j, hj, heq⟩)
    · exact hC'_fresh _ (List.getElem_mem _) h
    · have := (List.Nodup.getElem_inj_iff hC'_nd).mp heq; omega
  let c_r : Fin M₁.F := M₁.faceStep^[r] f₁
  have hcr_sf : M₁.SameFace f₁ c_r := M₁.sameFace_faceStep_iterate f₁ r
  have hcr_fl : M₁.faceLength c_r = m + 1 :=
    (hM₁v.1.faceLength_eq_of_sameFace hcr_sf).trans hfl₁
  have hcr_lab : ∀ j, M₁.lab (M₁.faceStep^[j] c_r) =
      some (remLab r (by omega) ⟨(r + j) % (m + 1), Nat.mod_lt _ (by omega)⟩) := by
    intro j; dsimp only [c_r]; rw [← Function.iterate_add_apply, faceStep_iterate_mod', hfl₁, add_comm j r]
    exact hlab₁ ⟨(r + j) % (m + 1), Nat.mod_lt _ (by omega)⟩
  obtain ⟨M_a, emb_a, hMa_v, hMa_χ, hMa_N, hMa_fl, hMa_pref, hMa_m1lab, hMa_m2lab, hunt_a⟩ :=
    addLabeledLeaf_step hM₁v c_r (v := C'[r]'(by omega)) hC'r_fresh
  rw [hcr_fl] at hMa_fl hMa_pref hMa_m1lab hMa_m2lab
  let x₂ : Fin M_a.F := M_a.faceStep^[m] (emb_a c_r)
  have hx2_sf : M_a.SameFace (emb_a c_r) x₂ := M_a.sameFace_faceStep_iterate _ m
  have hx2_fl : M_a.faceLength x₂ = m + 3 :=
    (hMa_v.1.faceLength_eq_of_sameFace hx2_sf).trans hMa_fl
  have hx2_step : ∀ j, M_a.faceStep^[j] x₂ = M_a.faceStep^[(m + j) % (m + 3)] (emb_a c_r) := by
    intro j; dsimp only [x₂]; rw [← Function.iterate_add_apply, faceStep_iterate_mod', hMa_fl]; congr 2; omega
  have hx2_0 : M_a.lab x₂ = some (C'[r - 1]'(by omega)) := by
    have h := (hMa_pref m (by omega)).2.trans (hcr_lab m)
    have hmod : (r + m) % (m + 1) = r - 1 := by
      rw [show r + m = (m + 1) + (r - 1) by omega, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
    simpa [x₂, remLab, hmod, show r - 1 < r by omega] using h
  have hx2_1 : M_a.lab (M_a.faceStep x₂) = some (C[r]'(by omega)) := by
    have : M_a.faceStep x₂ = M_a.faceStep^[1] x₂ := rfl
    rw [this, hx2_step 1, show (m + 1) % (m + 3) = m + 1 by exact Nat.mod_eq_of_lt (by omega), hMa_m1lab]
    have h0 := hcr_lab 0
    simp only [Function.iterate_zero_apply, add_zero, Nat.mod_eq_of_lt (by omega : r < m + 1),
      remLab, lt_irrefl, ↓reduceDIte, show r < m by omega] at h0
    exact h0
  have hx2_2 : M_a.lab (M_a.faceStep^[2] x₂) = some (C'[r]'(by omega)) := by
    rw [hx2_step 2, show (m + 2) % (m + 3) = m + 2 by exact Nat.mod_eq_of_lt (by omega), hMa_m2lab]
  obtain ⟨M_b, emb_b0, f_tri2, x₁, hMb_v, hMb_χ, hMb_N, htri2_app, hneq_b, hfl_y2,
    hsh_y2, hsh_y2_last, hunt_b⟩ :=
    addEdge_triangle_step hMa_v (by omega : 4 ≤ M_a.faceLength x₂) hx2_0 hx2_1 hx2_2
  have hx1_fl : M_b.faceLength x₁ = m + 2 := by omega
  have hx1_0 : M_b.lab x₁ = some (C'[r]'(by omega)) := by
    have h := hsh_y2 0 (by omega)
    simp only [Function.iterate_zero_apply, add_zero] at h
    exact h.trans hx2_2
  have hx1_1 : M_b.lab (M_b.faceStep x₁) = some (C[r]'(by omega)) := by
    have h := hsh_y2 1 (by omega)
    simp only [Function.iterate_one] at h
    rw [hx2_step 3, show (m + 3) % (m + 3) = 0 by exact Nat.mod_self _] at h
    have h0 := (hMa_pref 0 (by omega)).2.trans (hcr_lab 0)
    simp only [Function.iterate_zero_apply, add_zero, Nat.mod_eq_of_lt (by omega : r < m + 1),
      remLab, lt_irrefl, ↓reduceDIte, show r < m by omega] at h0
    exact h.trans h0
  have hx1_2 : M_b.lab (M_b.faceStep^[2] x₁) = some (C[(r + 1) % m]'(Nat.mod_lt _ (by omega))) := by
    have h := hsh_y2 2 (by omega)
    rw [hx2_step 4, show (m + 4) % (m + 3) = 1 by
      rw [show m + 4 = (m + 3) + 1 by omega, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]] at h
    have h1 := (hMa_pref 1 (by omega)).2.trans (hcr_lab 1)
    have hmod1 : (r + 1) % (m + 1) = r + 1 := Nat.mod_eq_of_lt (by omega)
    have hrem1 : remLab r (by omega) ⟨(r + 1) % (m + 1), Nat.mod_lt _ (by omega)⟩ =
        C[(r + 1) % m]'(Nat.mod_lt _ (by omega)) := by
      simp only [remLab, hmod1, show ¬ r + 1 < r by omega, ↓reduceDIte]
      by_cases hrm1 : r + 1 < m
      · simp [hrm1, Nat.mod_eq_of_lt hrm1]
      · have heq : r + 1 = m := by omega
        simp [heq]
    rw [hrem1] at h1
    exact h.trans h1
  obtain ⟨M_c, emb_c0, f_tri1, f_sh1, hMc_v, hMc_χ, hMc_N, htri1_app, hneq_c, hfl_y1,
    hsh_y1, hsh_y1_last, hunt_c⟩ :=
    addEdge_triangle_step hMb_v (by omega : 4 ≤ M_b.faceLength x₁) hx1_0 hx1_1 hx1_2
  let emb_step : Fin M₁.F ↪ Fin M_c.F := emb_a.trans (emb_b0.trans emb_c0)
  let emb_c : Fin M.F ↪ Fin M_c.F := emb₁.trans emb_step
  let f_rem : Fin M_c.F := M_c.faceStep^[m - r] f_sh1
  have hfl_y1' : M_c.faceLength f_sh1 = m + 1 := by omega
  have hf_rem_sf : M_c.SameFace f_sh1 f_rem := M_c.sameFace_faceStep_iterate _ (m - r)
  have hf_rem_fl : M_c.faceLength f_rem = m + 1 :=
    (hMc_v.1.faceLength_eq_of_sameFace hf_rem_sf).trans hfl_y1'
  have hf_rem_lab : ∀ i : Fin (C.length + 1), M_c.lab (M_c.faceStep^[i.1] f_rem) =
      some (remLab (r + 1) (by omega) i) := by
    intro i
    dsimp only [f_rem]
    rw [← Function.iterate_add_apply, faceStep_iterate_mod', hfl_y1']
    set q := (i.1 + (m - r)) % (m + 1) with hq_def
    have hq_lt : q < m + 1 := Nat.mod_lt _ (by omega)
    by_cases hqm : q = m
    · have hir : i.1 = r := cap_mod_eq_m hr1 hrlt i.2 (hq_def ▸ hqm)
      have hlast1 : M_c.lab (M_c.faceStep^[m] f_sh1) = some (C'[r]'(by omega)) := by
        simpa only [show M_b.faceLength x₁ - 2 = m by omega] using hsh_y1_last
      rw [hqm, hlast1]
      simp only [remLab, hir, show r < r + 1 by omega, ↓reduceDIte]
    · have hq_lt_m : q < M_b.faceLength x₁ - 2 := by omega
      rw [hsh_y1 q hq_lt_m]
      by_cases hqm1 : q = m - 1
      · have hir : i.1 = r - 1 := cap_mod_eq_m_sub_1 hr1 hrlt i.2 (hq_def ▸ hqm1)
        have hlast2 : M_b.lab (M_b.faceStep^[2 + (m - 1)] x₁) = some (C'[r - 1]'(by omega)) := by
          simpa only [show M_a.faceLength x₂ - 2 = 2 + (m - 1) by omega] using hsh_y2_last
        rw [hqm1, hlast2]
        simp only [remLab, hir, show r - 1 < r + 1 by omega, ↓reduceDIte]
      · have h2q_lt : 2 + q < M_a.faceLength x₂ - 2 := by omega
        rw [hsh_y2 (2 + q) h2q_lt, hx2_step (2 + (2 + q))]
        have hmod3 : (m + (2 + (2 + q))) % (m + 3) = q + 1 := by
          rw [show m + (2 + (2 + q)) = (m + 3) + (q + 1) by omega, Nat.add_mod_left,
            Nat.mod_eq_of_lt (by omega)]
        rw [hmod3, (hMa_pref (q + 1) (by omega)).2, hcr_lab (q + 1)]
        have hidx_eq : (r + (q + 1)) % (m + 1) = i.1 := by
          rw [hq_def]; exact cap_mod_inv hrlt i.2
        have hi_ne_r : i.1 ≠ r := by
          intro hir; rw [hq_def, hir, show r + (m - r) = m by omega, Nat.mod_eq_of_lt (by omega)] at hqm; exact hqm rfl
        have hrem_eq : remLab r (by omega) ⟨(r + (q + 1)) % (m + 1), Nat.mod_lt _ (by omega)⟩ =
            remLab (r + 1) (by omega) i := by
          simp only [remLab, hidx_eq]
          by_cases h1 : i.1 < r
          · simp only [h1, show i.1 < r + 1 by omega, ↓reduceDIte]
          · simp only [h1, show ¬ i.1 < r + 1 by omega, ↓reduceDIte]
        rw [hrem_eq]
  let t1_c : Fin (r + 1) → Fin M_c.F := fun j =>
    if hj : j.1 < r then emb_step (t1₁ ⟨j.1, hj⟩) else f_tri1
  let t2_c : Fin r → Fin M_c.F := fun j =>
    if hj : j.1 < r - 1 then emb_step (t2₁ ⟨j.1, hj⟩) else emb_c0 f_tri2
  have hlift_unt : ∀ z : Fin M₁.F, ¬ M₁.SameFace f₁ z →
      ¬ M_c.SameFace f_rem (emb_step z) ∧
      ¬ M_c.SameFace f_tri1 (emb_step z) ∧
      ¬ M_c.SameFace (emb_c0 f_tri2) (emb_step z) ∧
      (∀ z' : Fin M₁.F, M_c.SameFace (emb_step z) (emb_step z') ↔ M₁.SameFace z z') ∧
      (∀ ω', M₁.AppearsAround z ω' → M_c.AppearsAround (emb_step z) ω') := by
    intro z hz
    have hz_cr : ¬ M₁.SameFace c_r z := fun h => hz (hcr_sf.trans h)
    obtain ⟨hnot_a, hsf_a, happ_a⟩ := hunt_a z hz_cr
    have hz_x2 : ¬ M_a.SameFace x₂ (emb_a z) := fun h => hnot_a (hx2_sf.trans h)
    obtain ⟨hnot_b_x2, hnot_b_y2, hsf_b, happ_b⟩ := hunt_b (emb_a z) hz_x2
    obtain ⟨hnot_c_x1, hnot_c_y1, hsf_c, happ_c⟩ := hunt_c (emb_b0 (emb_a z)) hnot_b_y2
    have hnot_c_x2 : ¬ M_c.SameFace (emb_c0 f_tri2) (emb_step z) := fun h =>
      hnot_b_x2 ((hsf_c f_tri2).mp h.symm).symm
    refine ⟨fun h => hnot_c_y1 (hf_rem_sf.trans h), hnot_c_x1, hnot_c_x2,
      fun z' => (hsf_c _).trans ((hsf_b _).trans (hsf_a z')),
      fun ω' hω' => happ_c ω' (happ_b ω' (happ_a ω' hω'))⟩
  have hx2_unt_c := hunt_c f_tri2 (fun h => hneq_b h.symm)
  refine ⟨M_c, emb_c, f_rem, t1_c, t2_c, hMc_v, hMc_χ.trans (hMb_χ.trans (hMa_χ.trans hM₁χ)),
    fun v => ?_, hf_rem_fl, hf_rem_lab, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hMc_N v, hMb_N v, hMa_N v, hM₁N v]
    constructor
    · rintro ((h | ⟨j, hj, rfl⟩) | rfl)
      · exact Or.inl h
      · exact Or.inr ⟨j, by omega, rfl⟩
      · exact Or.inr ⟨r, by omega, rfl⟩
    · rintro (h | ⟨j, hj, rfl⟩)
      · exact Or.inl (Or.inl h)
      · by_cases hjr : j < r
        · exact Or.inl (Or.inr ⟨j, hjr, rfl⟩)
        · have : j = r := by omega
          subst this; exact Or.inr rfl
  · intro j
    dsimp only [t1_c]
    split_ifs with hj
    · obtain ⟨hnot_rem, _, _, _, happ⟩ := hlift_unt (t1₁ ⟨j.1, hj⟩) (ht1₁ ⟨j.1, hj⟩).2
      exact ⟨happ _ (ht1₁ ⟨j.1, hj⟩).1, hnot_rem⟩
    · have hjr : j.1 = r := by omega
      refine ⟨?_, fun h => hneq_c (h.symm.trans hf_rem_sf.symm)⟩
      simpa only [hjr] using htri1_app
  · intro j
    dsimp only [t2_c]
    split_ifs with hj
    · obtain ⟨hnot_rem, _, _, _, happ⟩ := hlift_unt (t2₁ ⟨j.1, hj⟩) (ht2₁ ⟨j.1, hj⟩).2
      exact ⟨happ _ (ht2₁ ⟨j.1, hj⟩).1, hnot_rem⟩
    · have hjr : j.1 = r - 1 := by omega
      have hr_sub : r - 1 + 1 = r := by omega
      refine ⟨?_, fun h => hx2_unt_c.2.1 (hf_rem_sf.trans h)⟩
      have h2 := hx2_unt_c.2.2.2 _ htri2_app
      simpa only [hjr, hr_sub] using h2
  · intro a b hab
    dsimp only [t1_c]
    by_cases ha : a.1 < r <;> by_cases hb : b.1 < r
    · simp only [ha, hb, ↓reduceDIte]
      rw [(hlift_unt _ (ht1₁ ⟨a.1, ha⟩).2).2.2.2.1]
      exact ht1₁_dist ⟨a.1, ha⟩ ⟨b.1, hb⟩ (fun h => hab (Fin.ext (Fin.mk.inj h)))
    · simp only [ha, hb, ↓reduceDIte]
      exact fun h => (hlift_unt _ (ht1₁ ⟨a.1, ha⟩).2).2.1 h.symm
    · simp only [ha, hb, ↓reduceDIte]
      exact (hlift_unt _ (ht1₁ ⟨b.1, hb⟩).2).2.1
    · exact absurd (Fin.ext (by omega)) hab
  · intro a b hab
    dsimp only [t2_c]
    by_cases ha : a.1 < r - 1 <;> by_cases hb : b.1 < r - 1
    · simp only [ha, hb, ↓reduceDIte]
      rw [(hlift_unt _ (ht2₁ ⟨a.1, ha⟩).2).2.2.2.1]
      exact ht2₁_dist ⟨a.1, ha⟩ ⟨b.1, hb⟩ (fun h => hab (Fin.ext (Fin.mk.inj h)))
    · simp only [ha, hb, ↓reduceDIte]
      exact fun h => (hlift_unt _ (ht2₁ ⟨a.1, ha⟩).2).2.2.1 h.symm
    · simp only [ha, hb, ↓reduceDIte]
      exact (hlift_unt _ (ht2₁ ⟨b.1, hb⟩).2).2.2.1
    · exact absurd (Fin.ext (by omega)) hab
  · intro a b
    dsimp only [t1_c, t2_c]
    by_cases ha : a.1 < r <;> by_cases hb : b.1 < r - 1
    · simp only [ha, hb, ↓reduceDIte]
      rw [(hlift_unt _ (ht1₁ ⟨a.1, ha⟩).2).2.2.2.1]
      exact ht12₁_dist ⟨a.1, ha⟩ ⟨b.1, hb⟩
    · simp only [ha, hb, ↓reduceDIte]
      exact fun h => (hlift_unt _ (ht1₁ ⟨a.1, ha⟩).2).2.2.1 h.symm
    · simp only [ha, hb, ↓reduceDIte]
      exact (hlift_unt _ (ht2₁ ⟨b.1, hb⟩).2).2.1
    · simp only [ha, hb, ↓reduceDIte]
      exact hx2_unt_c.1
  · intro f₀ hf₀
    obtain ⟨hnot_f₁, hnot_t1₁, hnot_t2₁, hsf₁, happ₁⟩ := hunt₁ f₀ hf₀
    obtain ⟨hnot_rem, hnot_x1, hnot_x2, hsf_c, happ_c⟩ := hlift_unt (emb₁ f₀) hnot_f₁
    refine ⟨hnot_rem, fun j => ?_, fun j => ?_, fun f₁ => (hsf_c _).trans (hsf₁ f₁),
      fun ω' hω' => happ_c ω' (happ₁ ω' hω')⟩
    · dsimp only [t1_c]; split_ifs with hj
      · intro h; exact hnot_t1₁ ⟨j.1, hj⟩ ((hsf_c _).mp h.symm).symm
      · exact hnot_x1
    · dsimp only [t2_c]; split_ifs with hj
      · intro h; exact hnot_t2₁ ⟨j.1, hj⟩ ((hsf_c _).mp h.symm).symm
      · exact hnot_x2

private theorem addCapInFace_ind {M : NodeMap} (hM : M.IsValid) {f_C : Fin M.F} {C C' : List ℕ}
    (h4 : 4 ≤ C.length) (hC'_len : C'.length = C.length) (hC'_nd : C'.Nodup)
    (hC'_fresh : ∀ v ∈ C', ¬ M.IsNode v)
    (hlen : M.faceLength f_C = C.length)
    (hlab : ∀ i : Fin C.length, M.lab (M.faceStep^[i.1] f_C) = some C[i]) :
    ∀ r (_hr1 : 1 ≤ r) (hrm : r ≤ C.length), CapIndInv M f_C C C' h4 hC'_len r hrm := by
  intro r hr1 hrm
  induction r with
  | zero => omega
  | succ r ih =>
    by_cases hr0 : r = 0
    · subst hr0; exact addCapInFace_base hM h4 hC'_len hC'_fresh hlen hlab
    · exact addCapInFace_step h4 hC'_len hC'_nd hC'_fresh (by omega) (by omega) (ih (by omega) (by omega))

/-- **Drawing the cap inside the `m`-gon face `C` (Lemma 8.7):**
given a simple face `f_C` of exact length `m ≥ 4` carrying `C = [c_0, …, c_{m-1}]` (`C.Nodup`) and
fresh vertex labels `C' = [c'_0, …, c'_{m-1}]` (`C'.length = m`, `C'.Nodup`, disjoint from
`M.IsNode`), draws the cap vertices `C'` and triangles inside `f_C`, producing `2m` pairwise
distinct triangular faces:
* `tri1 r` carrying `[C'[r], C[r], C[(r+1)%m]]`,
* `tri2 r` carrying `[C'[r], C[(r+1)%m], C'[(r+1)%m]]`,
while preserving `IsValid`, `eulerChar`, all untouched faces, and adding precisely `C'` as nodes. -/
theorem NodeMap.addCapInFace {M : NodeMap} (hM : M.IsValid) {f_C : Fin M.F} {C C' : List ℕ}
    (h4 : 4 ≤ C.length) (_hC_nd : C.Nodup) (hC'_len : C'.length = C.length) (hC'_nd : C'.Nodup)
    (hC'_fresh : ∀ v ∈ C', ¬ M.IsNode v)
    (hlen : M.faceLength f_C = C.length)
    (hlab : ∀ i : Fin C.length, M.lab (M.faceStep^[i.1] f_C) = some C[i]) :
    ∃ (M' : NodeMap) (emb : Fin M.F ↪ Fin M'.F)
      (tri1 tri2 : Fin C.length → Fin M'.F),
      M'.IsValid ∧ M'.eulerChar = M.eulerChar ∧
      (∀ v, M'.IsNode v ↔ M.IsNode v ∨ v ∈ C') ∧
      (∀ r : Fin C.length,
        M'.AppearsAround (tri1 r)
          [C'[r.1]'(by omega), C[r], C[(r.1 + 1) % C.length]'(Nat.mod_lt _ (by omega))]) ∧
      (∀ r : Fin C.length,
        M'.AppearsAround (tri2 r)
          [C'[r.1]'(by omega), C[(r.1 + 1) % C.length]'(Nat.mod_lt _ (by omega)),
           C'[(r.1 + 1) % C.length]'(by have := Nat.mod_lt (r.1 + 1) (show 0 < C.length by omega); omega)]) ∧
      (∀ r₁ r₂ : Fin C.length, r₁ ≠ r₂ → ¬ M'.SameFace (tri1 r₁) (tri1 r₂)) ∧
      (∀ r₁ r₂ : Fin C.length, r₁ ≠ r₂ → ¬ M'.SameFace (tri2 r₁) (tri2 r₂)) ∧
      (∀ r₁ r₂ : Fin C.length, ¬ M'.SameFace (tri1 r₁) (tri2 r₂)) ∧
      (∀ f₀ : Fin M.F, ¬ M.SameFace f_C f₀ →
        (∀ r : Fin C.length, ¬ M'.SameFace (tri1 r) (emb f₀)) ∧
        (∀ r : Fin C.length, ¬ M'.SameFace (tri2 r) (emb f₀)) ∧
        (∀ f₁ : Fin M.F, M'.SameFace (emb f₀) (emb f₁) ↔ M.SameFace f₀ f₁) ∧
        (∀ ω', M.AppearsAround f₀ ω' → M'.AppearsAround (emb f₀) ω')) := by
  let m := C.length
  have hm4 : 4 ≤ m := h4
  obtain ⟨M₁, emb₁, f_rem, t1₁, t2₁, hM₁v, hM₁χ, hM₁N, hfl₁, hlab₁, ht1₁, ht2₁,
    ht1₁_dist, ht2₁_dist, ht12₁_dist, hunt₁⟩ :=
    addCapInFace_ind hM h4 hC'_len hC'_nd hC'_fresh hlen hlab m (by omega) (le_refl m)
  let x_last : Fin M₁.F := M₁.faceStep^[m - 1] f_rem
  have hxl_sf : M₁.SameFace f_rem x_last := M₁.sameFace_faceStep_iterate f_rem (m - 1)
  have hxl_fl : M₁.faceLength x_last = m + 1 :=
    (hM₁v.1.faceLength_eq_of_sameFace hxl_sf).trans hfl₁
  have hxl_step : ∀ j, M₁.faceStep^[j] x_last = M₁.faceStep^[(m - 1 + j) % (m + 1)] f_rem := by
    intro j; dsimp only [x_last]; rw [← Function.iterate_add_apply, faceStep_iterate_mod', hfl₁]; congr 2; omega
  have hxl_0 : M₁.lab x_last = some (C'[m - 1]'(by omega)) := by
    simpa [x_last, show m - 1 < m by omega] using hlab₁ ⟨m - 1, by omega⟩
  have hxl_1 : M₁.lab (M₁.faceStep x_last) = some (C[0]'(by omega)) := by
    have : M₁.faceStep x_last = M₁.faceStep^[1] x_last := rfl
    rw [this, hxl_step 1, show (m - 1 + 1) % (m + 1) = m by rw [show m - 1 + 1 = m by omega, Nat.mod_eq_of_lt (by omega)]]
    simpa [m, lt_irrefl] using hlab₁ ⟨m, by omega⟩
  have hxl_2 : M₁.lab (M₁.faceStep^[2] x_last) = some (C'[0]'(by omega)) := by
    rw [hxl_step 2, show (m - 1 + 2) % (m + 1) = 0 by rw [show m - 1 + 2 = m + 1 by omega, Nat.mod_self]]
    simpa [show 0 < m by omega] using hlab₁ ⟨0, by omega⟩
  obtain ⟨M', emb_last, f_tri_last, _, hM'v, hM'χ, hM'N, htri_last, _, _, _, _, hunt_last⟩ :=
    addEdge_triangle_step hM₁v (by omega : 4 ≤ M₁.faceLength x_last) hxl_0 hxl_1 hxl_2
  let emb' : Fin M.F ↪ Fin M'.F := emb₁.trans emb_last
  let tri1 : Fin m → Fin M'.F := fun r => emb_last (t1₁ r)
  let tri2 : Fin m → Fin M'.F := fun r =>
    if hr : r.1 < m - 1 then emb_last (t2₁ ⟨r.1, hr⟩) else f_tri_last
  refine ⟨M', emb', tri1, tri2, hM'v, hM'χ.trans hM₁χ, fun v => ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hM'N v, hM₁N v]
    constructor
    · rintro (h | ⟨j, hj, rfl⟩)
      · exact Or.inl h
      · exact Or.inr (List.getElem_mem _)
    · rintro (h | hv)
      · exact Or.inl h
      · obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hv
        exact Or.inr ⟨j, by omega, rfl⟩
  · intro r
    have hnot : ¬ M₁.SameFace x_last (t1₁ r) := fun h => (ht1₁ r).2 (hxl_sf.trans h)
    exact (hunt_last (t1₁ r) hnot).2.2.2 _ (ht1₁ r).1
  · intro r
    dsimp only [tri2]
    split_ifs with hr
    · have hnot : ¬ M₁.SameFace x_last (t2₁ ⟨r.1, hr⟩) := fun h => (ht2₁ ⟨r.1, hr⟩).2 (hxl_sf.trans h)
      have hmod : (r.1 + 1) % C.length = r.1 + 1 := Nat.mod_eq_of_lt (by omega)
      have h := (hunt_last (t2₁ ⟨r.1, hr⟩) hnot).2.2.2 _ (ht2₁ ⟨r.1, hr⟩).1
      simpa only [hmod] using h
    · have hrm : r.1 = C.length - 1 := by omega
      have hmod : (C.length - 1 + 1) % C.length = 0 := by
        rw [show C.length - 1 + 1 = C.length by omega, Nat.mod_self]
      simpa only [hrm, hmod] using htri_last
  · intro r₁ r₂ hne
    have hnot : ¬ M₁.SameFace x_last (t1₁ r₁) := fun h => (ht1₁ r₁).2 (hxl_sf.trans h)
    rw [(hunt_last (t1₁ r₁) hnot).2.2.1]
    exact ht1₁_dist r₁ r₂ hne
  · intro r₁ r₂ hne
    dsimp only [tri2]
    by_cases h1 : r₁.1 < m - 1 <;> by_cases h2 : r₂.1 < m - 1
    · simp only [h1, h2, ↓reduceDIte]
      have hnot : ¬ M₁.SameFace x_last (t2₁ ⟨r₁.1, h1⟩) := fun h => (ht2₁ ⟨r₁.1, h1⟩).2 (hxl_sf.trans h)
      rw [(hunt_last _ hnot).2.2.1]
      exact ht2₁_dist ⟨r₁.1, h1⟩ ⟨r₂.1, h2⟩ (fun h => hne (Fin.ext (Fin.mk.inj h)))
    · simp only [h1, h2, ↓reduceDIte]
      have hnot : ¬ M₁.SameFace x_last (t2₁ ⟨r₁.1, h1⟩) := fun h => (ht2₁ ⟨r₁.1, h1⟩).2 (hxl_sf.trans h)
      exact fun h => (hunt_last _ hnot).1 h.symm
    · simp only [h1, h2, ↓reduceDIte]
      have hnot : ¬ M₁.SameFace x_last (t2₁ ⟨r₂.1, h2⟩) := fun h => (ht2₁ ⟨r₂.1, h2⟩).2 (hxl_sf.trans h)
      exact (hunt_last _ hnot).1
    · exact absurd (Fin.ext (by omega)) hne
  · intro r₁ r₂
    dsimp only [tri1, tri2]
    split_ifs with h2
    · have hnot : ¬ M₁.SameFace x_last (t1₁ r₁) := fun h => (ht1₁ r₁).2 (hxl_sf.trans h)
      rw [(hunt_last _ hnot).2.2.1]
      exact ht12₁_dist r₁ ⟨r₂.1, h2⟩
    · have hnot : ¬ M₁.SameFace x_last (t1₁ r₁) := fun h => (ht1₁ r₁).2 (hxl_sf.trans h)
      exact fun h => (hunt_last _ hnot).1 h.symm
  · intro f₀ hf₀
    obtain ⟨hnot_rem, hnot_t1, hnot_t2, hsf₁, happ₁⟩ := hunt₁ f₀ hf₀
    have hnot_xl : ¬ M₁.SameFace x_last (emb₁ f₀) := fun h => hnot_rem (hxl_sf.trans h)
    obtain ⟨hnot_last, _, hsf_last, happ_last⟩ := hunt_last (emb₁ f₀) hnot_xl
    refine ⟨fun r => ?_, fun r => ?_, fun f₁ => (hsf_last _).trans (hsf₁ f₁),
      fun ω' hω' => happ_last ω' (happ₁ ω' hω')⟩
    · intro h; exact hnot_t1 r ((hsf_last (t1₁ r)).mp h.symm).symm
    · dsimp only [tri2]; split_ifs with hr
      · intro h; exact hnot_t2 ⟨r.1, hr⟩ ((hsf_last (t2₁ ⟨r.1, hr⟩)).mp h.symm).symm
      · exact hnot_last

end

/-! ## Section 4: Peeling `C'` from the capped torso drawing (`peel_cap_to_inner_face`) -/

/-- Helper on a triangular face `f_T` (`faceLength = 3`) whose corners carry three distinct labels
`{a, b, c}`: for any ordered pair `(a, b)`, there is a unique flag `z` in the face of `f_T` with
`M.lab z = some a` and `M.lab (M.t0 z) = some b`, and `M.lab (M.t0 (M.t1 z)) = some c`. -/
private theorem triangle_flag_of_ends {M : NodeMap} (hM : M.IsValid) {f_T : Fin M.F}
    (hfl : M.faceLength f_T = 3) {a b c : ℕ}
    (hab : a ≠ b) (hbc : b ≠ c) (hca : c ≠ a)
    (_hlabs : ∀ w : Fin M.F, M.SameFace f_T w →
      M.lab w = some a ∨ M.lab w = some b ∨ M.lab w = some c)
    (happ : M.AppearsAround f_T [a, b, c] ∨ M.AppearsAround f_T [a, c, b]) :
    (∃ z : Fin M.F, M.SameFace f_T z ∧ M.lab z = some a ∧ M.lab (M.t0 z) = some b ∧
      M.lab (M.t0 (M.t1 z)) = some c) ∧
    (∀ z₁ z₂ : Fin M.F, M.SameFace f_T z₁ → M.SameFace f_T z₂ →
      M.lab z₁ = some a → M.lab (M.t0 z₁) = some b →
      M.lab z₂ = some a → M.lab (M.t0 z₂) = some b → z₁ = z₂) := by
  -- Extract a flag `r` in the face of `f_T` with `M.lab r = some a`, `M.lab (faceStep r) = some b`,
  -- `M.lab (faceStep^[2] r) = some c` (or the reverse, in which case `M.t1 r` goes `a → b → c`!).
  have hcyc : ∃ r : Fin M.F, M.SameFace f_T r ∧
      M.lab r = some a ∧ M.lab (M.t0 r) = some b ∧ M.lab (M.t0 (M.t1 r)) = some c := by
    -- Helper: from `M.AppearsAround f_T [x, y, z]` on a 3-face, get `r` with `r ↦ x`, `faceStep r ↦ y`, `faceStep^[2] r ↦ z`.
    have htri_ord : ∀ x y z : ℕ, M.AppearsAround f_T [x, y, z] →
        ∃ r : Fin M.F, M.SameFace f_T r ∧
          M.lab r = some x ∧ M.lab (M.t0 r) = some y ∧ M.lab (M.t0 (M.t1 r)) = some z := by
      intro x y z ⟨r, hfr, pos, hsm, hlt, hlp⟩
      have hfl_r : M.faceLength r = 3 := (hM.1.faceLength_eq_of_sameFace hfr).trans hfl
      have hp0 : pos ⟨0, by simp⟩ = 0 := by
        have h01 := hsm (show (⟨0, by simp⟩ : Fin 3) < ⟨1, by simp⟩ by decide)
        have h12 := hsm (show (⟨1, by simp⟩ : Fin 3) < ⟨2, by simp⟩ by decide)
        have h2 := hlt ⟨2, by simp⟩; rw [hfl_r] at h2; omega
      have hp1 : pos ⟨1, by simp⟩ = 1 := by
        have h01 := hsm (show (⟨0, by simp⟩ : Fin 3) < ⟨1, by simp⟩ by decide)
        have h12 := hsm (show (⟨1, by simp⟩ : Fin 3) < ⟨2, by simp⟩ by decide)
        have h2 := hlt ⟨2, by simp⟩; rw [hfl_r] at h2; omega
      have hp2 : pos ⟨2, by simp⟩ = 2 := by
        have h01 := hsm (show (⟨0, by simp⟩ : Fin 3) < ⟨1, by simp⟩ by decide)
        have h12 := hsm (show (⟨1, by simp⟩ : Fin 3) < ⟨2, by simp⟩ by decide)
        have h2 := hlt ⟨2, by simp⟩; rw [hfl_r] at h2; omega
      have hr0 : M.lab r = some x := by have h := hlp ⟨0, by simp⟩; rw [hp0] at h; exact h
      have hr1 : M.lab (M.faceStep r) = some y := by have h := hlp ⟨1, by simp⟩; rw [hp1] at h; exact h
      have hr2 : M.lab (M.faceStep^[2] r) = some z := by have h := hlp ⟨2, by simp⟩; rw [hp2] at h; exact h
      have ht0_r : M.lab (M.t0 r) = some y := by
        have := (hM.2.1 (M.t0 r)).1; exact this.symm.trans hr1
      have ht0_t1r : M.lab (M.t0 (M.t1 r)) = some z := by
        have hper : M.faceStep (M.faceStep^[2] r) = r := by
          have := M.faceStep_iterate_faceLength r; rw [hfl_r] at this; exact this
        have ht0_f2 : M.t0 (M.faceStep^[2] r) = M.t1 r :=
          hM.1.t1_injective (by rw [hM.1.t1_t1]; exact hper)
        have hEq : M.t0 (M.t1 r) = M.faceStep^[2] r := by rw [← ht0_f2, hM.1.t0_t0]
        rw [hEq]; exact hr2
      exact ⟨r, hfr, hr0, ht0_r, ht0_t1r⟩
    rcases happ with h1 | h2
    · exact htri_ord a b c h1
    · obtain ⟨r, hfr, hr0, hr1, hr2⟩ := htri_ord a c b h2
      refine ⟨M.t1 r, hfr.trans (M.sameFace_t1 r), (hM.2.1 r).1.trans hr0, hr2, ?_⟩
      rw [hM.1.t1_t1]; exact hr1
  obtain ⟨r, hfr, hr_a, hr_b, hr_c⟩ := hcyc
  refine ⟨⟨r, hfr, hr_a, hr_b, hr_c⟩, ?_⟩
  have hfl_r : M.faceLength r = 3 := (hM.1.faceLength_eq_of_sameFace hfr).trans hfl
  have huniq_from_r : ∀ z : Fin M.F, M.SameFace r z →
      M.lab z = some a → M.lab (M.t0 z) = some b → z = r := by
    intro z hrz hza hzb
    -- Every flag in `r`'s face is `faceStep^[k] r` or `t0 (faceStep^[k] r)` for `k ∈ {0, 1, 2}`.
    have hlab_f0 : M.lab r = some a := hr_a
    have hlab_f1 : M.lab (M.faceStep r) = some b := (hM.2.1 (M.t0 r)).1.trans hr_b
    have hlab_f2 : M.lab (M.faceStep^[2] r) = some c := by
      have hper : M.faceStep (M.faceStep^[2] r) = r := by
        have := M.faceStep_iterate_faceLength r; rw [hfl_r] at this; exact this
      have ht0_f2 : M.t0 (M.faceStep^[2] r) = M.t1 r :=
        hM.1.t1_injective (by rw [hM.1.t1_t1]; exact hper)
      rw [show M.faceStep^[2] r = M.t0 (M.t1 r) by rw [← ht0_f2, hM.1.t0_t0]]
      exact hr_c
    rcases hM.1.sameFace_iff_orbits.mp hrz with ⟨n, hn⟩ | ⟨n, hn⟩
    · rw [faceStep_iterate_mod', hfl_r] at hn
      have hlt : n % 3 < 3 := Nat.mod_lt n (by decide)
      interval_cases h : n % 3
      · simp only [Function.iterate_zero_apply] at hn; exact hn.symm
      · simp only [Function.iterate_one] at hn; subst hn
        exact absurd (Option.some.inj (hza.symm.trans hlab_f1)) hab
      · subst hn; exact absurd (Option.some.inj (hza.symm.trans hlab_f2)) hca.symm
    · obtain ⟨k, hk, hkn⟩ := faceStep_iterate_t0 hM.1 r n
      rw [hfl_r] at hk
      have hz_eq : z = M.t0 (M.faceStep^[k] r) := hn.symm.trans hkn
      interval_cases k
      · simp only [Function.iterate_zero_apply] at hz_eq; subst hz_eq
        exact absurd (Option.some.inj (hza.symm.trans hr_b)) hab
      · simp only [Function.iterate_one] at hz_eq; subst hz_eq
        have ht0_f1 : M.lab (M.t0 (M.faceStep r)) = some c :=
          (hM.2.1 (M.t0 (M.faceStep r))).1.symm.trans hlab_f2
        exact absurd (Option.some.inj (hza.symm.trans ht0_f1)) hca.symm
      · subst hz_eq
        have hper : M.faceStep (M.faceStep^[2] r) = r := by
          have := M.faceStep_iterate_faceLength r; rw [hfl_r] at this; exact this
        have ht0_f2 : M.t0 (M.faceStep^[2] r) = M.t1 r :=
          hM.1.t1_injective (by rw [hM.1.t1_t1]; exact hper)
        rw [ht0_f2] at hzb
        exact absurd (Option.some.inj (hzb.symm.trans hr_c)) hbc
  intro z₁ z₂ h1 h2 ha1 hb1 ha2 hb2
  exact (huniq_from_r z₁ (hfr.symm.trans h1) ha1 hb1).trans
    (huniq_from_r z₂ (hfr.symm.trans h2) ha2 hb2).symm

/-- Helper: if `e` is a non-boundary cycle edge of `D_cap` appearing in two distinct triangular
faces `T₁ ≠ T₂` and `z` lies in `T₁` on edge `e`, then `D_cap.map.t2 z` lies in `T₂`. -/
private theorem t2_mem_other_triangle {H : SimpleGraph ℕ} {V_J : Finset ℕ} {Ω : List ℕ}
    {V_ext : Finset ℕ} {E_ext : SimpleGraph ℕ}
    (D : ExteriorDiskDrawing H V_J Ω V_ext E_ext none)
    {T₁ T₂ z w : Fin D.map.F}
    (hT_ne : ¬ D.map.SameFace T₁ T₂)
    (hz : D.map.SameFace T₁ z) (hw : D.map.SameFace T₂ w)
    (hse : D.map.SameEdge z w) :
    D.map.SameFace T₂ (D.map.t2 z) := by
  rcases (D.map.sameEdge_iff D.isValid.1).mp hse with rfl | rfl | rfl | rfl
  · exact absurd (hz.trans hw.symm) hT_ne
  · exact absurd (hz.trans ((D.map.sameFace_t0 z).trans hw.symm)) hT_ne
  · exact hw
  · exact hw.trans (D.map.sameFace_t0 (D.map.t2 z)).symm

/-- Cyclic rotation of `AppearsAround f [x, y, z]` on a triangular face (`faceLength f = 3`). -/
private theorem triangle_appearsAround_rot {M : NodeMap} (hM : M.IsValid) {f : Fin M.F}
    (hfl3 : M.faceLength f = 3) {x y z : ℕ} (h : M.AppearsAround f [x, y, z]) :
    M.AppearsAround f [y, z, x] := by
  obtain ⟨r', hfr', pos, hsm, hlt, hlp⟩ := h
  have hfl_r' : M.faceLength r' = 3 := (hM.1.faceLength_eq_of_sameFace hfr').trans hfl3
  have h01 := hsm (show (⟨0, by simp⟩ : Fin 3) < ⟨1, by simp⟩ by decide)
  have h12 := hsm (show (⟨1, by simp⟩ : Fin 3) < ⟨2, by simp⟩ by decide)
  have h2lt := hlt ⟨2, by simp⟩; rw [hfl_r'] at h2lt
  have hp0 : pos ⟨0, by simp⟩ = 0 := by omega
  have hp1 : pos ⟨1, by simp⟩ = 1 := by omega
  have hp2 : pos ⟨2, by simp⟩ = 2 := by omega
  have hfl_step : M.faceLength (M.faceStep r') = 3 := by
    have hsf1 : M.SameFace r' (M.faceStep r') := M.sameFace_faceStep_iterate r' 1
    exact (hM.1.faceLength_eq_of_sameFace hsf1).trans hfl_r'
  refine ⟨M.faceStep r', hfr'.trans (M.sameFace_faceStep_iterate r' 1),
    fun i => i.1, fun _ _ h => h, fun i => by rw [hfl_step]; exact i.2,
    fun ⟨i, hi⟩ => ?_⟩
  simp only [List.length_cons, List.length_nil] at hi
  interval_cases i
  · have h1 := hlp ⟨1, by simp⟩; rw [hp1] at h1; exact h1
  · have h2 := hlp ⟨2, by simp⟩; rw [hp2] at h2; exact h2
  · have hper : M.faceStep^[2] (M.faceStep r') = r' := by
      have h3 := M.faceStep_iterate_faceLength r'; rw [hfl_r'] at h3
      rw [← Function.iterate_succ_apply M.faceStep 2 r']; exact h3
    rw [hper]; have h0 := hlp ⟨0, by simp⟩; rw [hp0] at h0; exact h0

/-- Connectedness of the kept edges (edges not incident to `C'`) in `D_cap.map`. -/
public theorem peel_cap_keep_conn {T_cap : SimpleGraph ℕ} {B_cap : Finset ℕ} {Ω C C' : List ℕ}
    (D_cap : ExteriorDiskDrawing T_cap B_cap Ω B_cap T_cap none)
    (hC_len : 4 ≤ C.length) (hC'_len : C'.length = C.length)
    (hCC'_nd : (C ++ C').Nodup)
    (hC_sub : ∀ v ∈ C, v ∈ B_cap) (hC'_disj_Ω : ∀ v ∈ C', v ∉ Ω)
    (hC_adj : ∀ r : Fin C.length,
      T_cap.Adj C[r] (C[(r.1 + 1) % C.length]'(Nat.mod_lt _ (by omega))))
    (hC'_nbrs : ∀ r : Fin C.length, ∀ v ∈ B_cap,
      T_cap.Adj (C'[r.1]'(by omega)) v ↔
        v = C[r] ∨
        v = C[(r.1 + 1) % C.length]'(Nat.mod_lt _ (by omega)) ∨
        v = C'[(r.1 + C.length - 1) % C.length]'(by have := Nat.mod_lt (r.1 + C.length - 1) (show 0 < C.length by omega); omega) ∨
        v = C'[(r.1 + 1) % C.length]'(by have := Nat.mod_lt (r.1 + 1) (show 0 < C.length by omega); omega)) :
    let keep : Fin D_cap.map.F → Prop := fun z =>
      (∀ v ∈ C', D_cap.map.lab z ≠ some v) ∧ (∀ v ∈ C', D_cap.map.lab (D_cap.map.t0 z) ≠ some v)
    (∀ a b, D_cap.map.SameEdge a b → (keep a ↔ keep b)) ∧
    (∀ w : Fin D_cap.map.F, D_cap.map.SameFace D_cap.f_out w → keep w) ∧
    (∀ a b : Fin D_cap.map.F, keep a → keep b →
      ∃ w : D_cap.map.toMap.graph.Walk (Quot.mk D_cap.map.vStep a) (Quot.mk D_cap.map.vStep b),
        ∀ u v, s(u, v) ∈ w.edges → ∃ z : Fin D_cap.map.F, keep z ∧
          ((Quot.mk D_cap.map.vStep z = u ∧ Quot.mk D_cap.map.vStep (D_cap.map.t0 z) = v) ∨
           (Quot.mk D_cap.map.vStep z = v ∧ Quot.mk D_cap.map.vStep (D_cap.map.t0 z) = u))) := by
  classical
  intro keep
  let m := C.length
  have hm4 : 4 ≤ m := hC_len
  have hCC'_disj : ∀ x ∈ C, ∀ y ∈ C', x ≠ y := (List.nodup_append.mp hCC'_nd).2.2
  have hkeep_se : ∀ a b, D_cap.map.SameEdge a b → (keep a ↔ keep b) := by
    intro a b hse
    rcases (D_cap.map.sameEdge_iff D_cap.isValid.1).mp hse with rfl | rfl | rfl | rfl
    · exact Iff.rfl
    · simp only [keep, D_cap.isValid.1.t0_t0]; exact and_comm
    · simp only [keep, (D_cap.isValid.2.1 a).2, D_cap.isValid.1.t0_t2, (D_cap.isValid.2.1 (D_cap.map.t0 a)).2]
    · simp only [keep, D_cap.isValid.1.t0_t2, (D_cap.isValid.2.1 (D_cap.map.t0 a)).2,
        D_cap.isValid.1.t0_t0, (D_cap.isValid.2.1 a).2]; exact and_comm
  have hfout_keep : ∀ w : Fin D_cap.map.F, D_cap.map.SameFace D_cap.f_out w → keep w := by
    intro w hw
    have hlab_in_Ω : ∀ u : Fin D_cap.map.F, D_cap.map.SameFace D_cap.f_out u →
        ∃ ω ∈ Ω, D_cap.map.lab u = some ω := by
      intro u hu
      rcases D_cap.isValid.1.sameFace_iff_orbits.mp hu with ⟨n, hn⟩ | ⟨n, hn⟩
      · rw [faceStep_iterate_mod', D_cap.f_out_len] at hn
        refine ⟨Ω[n % Ω.length]'(Nat.mod_lt _ (by have := D_cap.hΩ_len; omega)), List.getElem_mem _, ?_⟩
        rw [← hn]; exact D_cap.f_out_lab ⟨n % Ω.length, Nat.mod_lt _ (by have := D_cap.hΩ_len; omega)⟩
      · have ht0_orb : ∀ k, ∃ j < Ω.length,
            D_cap.map.faceStep^[k] (D_cap.map.t0 D_cap.f_out) =
              D_cap.map.t0 (D_cap.map.faceStep^[j] D_cap.f_out) := by
          intro k; induction k with
          | zero => exact ⟨0, by have := D_cap.hΩ_len; omega, rfl⟩
          | succ k ih =>
            obtain ⟨j, hj, hjk⟩ := ih
            let j' := (j + Ω.length - 1) % Ω.length
            have hj' : j' < Ω.length := Nat.mod_lt _ (by have := D_cap.hΩ_len; omega)
            refine ⟨j', hj', ?_⟩
            rw [Function.iterate_succ_apply', hjk]
            change D_cap.map.t1 (D_cap.map.t0 (D_cap.map.t0 (D_cap.map.faceStep^[j] D_cap.f_out))) = _
            rw [D_cap.isValid.1.t0_t0]
            have hstep : D_cap.map.faceStep (D_cap.map.faceStep^[j'] D_cap.f_out) =
                D_cap.map.faceStep^[j] D_cap.f_out := by
              rw [← Function.iterate_succ_apply' D_cap.map.faceStep j' D_cap.f_out, faceStep_iterate_mod', D_cap.f_out_len]
              congr 2; dsimp only [j']
              rw [Nat.succ_eq_add_one, Nat.add_mod, Nat.mod_mod, ← Nat.add_mod,
                show j + Ω.length - 1 + 1 = j + Ω.length by have := D_cap.hΩ_len; omega,
                Nat.add_mod_right, Nat.mod_eq_of_lt hj]
            exact D_cap.isValid.1.t1_injective (by rw [D_cap.isValid.1.t1_t1]; exact hstep.symm)
        obtain ⟨j, hj, hjk⟩ := ht0_orb n
        rw [hjk] at hn
        have h1 : D_cap.map.lab u = D_cap.map.lab (D_cap.map.faceStep^[(j + 1) % Ω.length] D_cap.f_out) := by
          rw [← hn, ← (D_cap.isValid.2.1 _).1]
          change D_cap.map.lab (D_cap.map.faceStep (D_cap.map.faceStep^[j] D_cap.f_out)) = _
          rw [← Function.iterate_succ_apply' D_cap.map.faceStep j D_cap.f_out, faceStep_iterate_mod', D_cap.f_out_len]
        refine ⟨Ω[(j + 1) % Ω.length]'(Nat.mod_lt _ (by have := D_cap.hΩ_len; omega)), List.getElem_mem _, ?_⟩
        rw [h1]; exact D_cap.f_out_lab ⟨(j + 1) % Ω.length, Nat.mod_lt _ (by have := D_cap.hΩ_len; omega)⟩
    obtain ⟨ω₁, hω₁, hl₁⟩ := hlab_in_Ω w hw
    obtain ⟨ω₂, hω₂, hl₂⟩ := hlab_in_Ω (D_cap.map.t0 w) (hw.trans (D_cap.map.sameFace_t0 w))
    exact ⟨fun v hv h => hC'_disj_Ω v hv (Option.some.inj (hl₁.symm.trans h) ▸ hω₁),
      fun v hv h => hC'_disj_Ω v hv (Option.some.inj (hl₂.symm.trans h) ▸ hω₂)⟩
  let qC : Fin m → Quot D_cap.map.vStep := fun i =>
    Quot.mk D_cap.map.vStep (D_cap.isNode_iff _ |>.mpr (hC_sub _ (List.getElem_mem i.2))).choose
  have hC_kept_walk : ∀ i j : Fin m,
      ∃ w : D_cap.map.toMap.graph.Walk (qC i) (qC j),
        ∀ u v, s(u, v) ∈ w.edges → ∃ z : Fin D_cap.map.F, keep z ∧
          ((Quot.mk D_cap.map.vStep z = u ∧ Quot.mk D_cap.map.vStep (D_cap.map.t0 z) = v) ∨
           (Quot.mk D_cap.map.vStep z = v ∧ Quot.mk D_cap.map.vStep (D_cap.map.t0 z) = u)) := by
    have hstep : ∀ r : Fin m,
        let r1 : Fin m := ⟨(r.1 + 1) % m, Nat.mod_lt _ (by omega)⟩
        ∃ z : Fin D_cap.map.F, keep z ∧
          Quot.mk D_cap.map.vStep z = qC r ∧
          Quot.mk D_cap.map.vStep (D_cap.map.t0 z) = qC r1 ∧
          D_cap.map.toMap.graph.Adj (qC r) (qC r1) := by
      intro r
      let r1 : Fin m := ⟨(r.1 + 1) % m, Nat.mod_lt _ (by omega)⟩
      obtain ⟨z, hz1, hz2, _, _⟩ := D_cap.extEdge _ _ (hC_adj r)
      have hk : keep z := ⟨fun v hv h => hCC'_disj _ (List.getElem_mem _) v hv (Option.some.inj (hz1.symm.trans h)),
        fun v hv h => hCC'_disj _ (List.getElem_mem _) v hv (Option.some.inj (hz2.symm.trans h))⟩
      have hu_sv : Quot.mk D_cap.map.vStep z = qC r :=
        D_cap.isValid.2.2 z _ _ hz1 (D_cap.isNode_iff _ |>.mpr (hC_sub _ (List.getElem_mem r.2))).choose_spec
      have hv_sv : Quot.mk D_cap.map.vStep (D_cap.map.t0 z) = qC r1 :=
        D_cap.isValid.2.2 (D_cap.map.t0 z) _ _ hz2 (D_cap.isNode_iff _ |>.mpr (hC_sub _ (List.getElem_mem r1.2))).choose_spec
      have hne_uv : qC r ≠ qC r1 := by
        intro h
        have hsv : D_cap.map.SameVertex z (D_cap.map.t0 z) := hu_sv.trans (h.trans hv_sv.symm)
        have hlab_v : ∀ a b, D_cap.map.SameVertex a b → D_cap.map.lab a = D_cap.map.lab b := by
          intro a b hab
          have heqv := Map.sameVertex_iff_eqvGen.mp hab
          clear hab
          induction heqv with
          | refl _ => rfl
          | symm _ _ _ ih => exact ih.symm
          | trans _ _ _ _ _ ih1 ih2 => exact ih1.trans ih2
          | rel x y hxy => rcases hxy with rfl | rfl; exact (D_cap.isValid.2.1 x).1.symm; exact (D_cap.isValid.2.1 x).2.symm
        exact (hC_adj r).ne (Option.some.inj (hz1.symm.trans ((hlab_v _ _ hsv).trans hz2)))
      exact ⟨z, hk, hu_sv, hv_sv, ⟨hne_uv, z, Or.inl ⟨hu_sv, hv_sv⟩⟩⟩
    have hwalk_len : ∀ d (i : Fin m),
        ∃ w : D_cap.map.toMap.graph.Walk (qC i) (qC ⟨(i.1 + d) % m, Nat.mod_lt _ (by omega)⟩),
          ∀ u v, s(u, v) ∈ w.edges → ∃ z : Fin D_cap.map.F, keep z ∧
            ((Quot.mk D_cap.map.vStep z = u ∧ Quot.mk D_cap.map.vStep (D_cap.map.t0 z) = v) ∨
             (Quot.mk D_cap.map.vStep z = v ∧ Quot.mk D_cap.map.vStep (D_cap.map.t0 z) = u)) := by
      intro d
      induction d with
      | zero =>
        intro i
        have hEq : qC i = qC ⟨(i.1 + 0) % m, Nat.mod_lt _ (by omega)⟩ :=
          congrArg qC (Fin.ext (by simp [Nat.mod_eq_of_lt i.2]))
        exact ⟨SimpleGraph.Walk.nil.copy rfl hEq, fun u v h => by rw [SimpleGraph.Walk.edges_copy] at h; simp at h⟩
      | succ d ih =>
        intro i
        obtain ⟨z, hk, hu, hv, hadj⟩ := hstep i
        let i1 : Fin m := ⟨(i.1 + 1) % m, Nat.mod_lt _ (by omega)⟩
        obtain ⟨w, hw⟩ := ih i1
        have hEq : qC ⟨(i1.1 + d) % m, Nat.mod_lt _ (by omega)⟩ = qC ⟨(i.1 + (d + 1)) % m, Nat.mod_lt _ (by omega)⟩ :=
          congrArg qC (Fin.ext (by dsimp only [i1]; rw [Nat.mod_add_mod]; congr 1; omega))
        refine ⟨SimpleGraph.Walk.cons hadj (w.copy rfl hEq), fun u v huv => ?_⟩
        rw [SimpleGraph.Walk.edges_cons, List.mem_cons] at huv
        rcases huv with heq | huv'
        · rw [Sym2.eq_iff] at heq
          rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact ⟨z, hk, Or.inl ⟨hu, hv⟩⟩
          · exact ⟨z, hk, Or.inr ⟨hu, hv⟩⟩
        · rw [SimpleGraph.Walk.edges_copy] at huv'
          exact hw u v huv'
    intro i j
    let d := (j.1 + m - i.1) % m
    have hEq : qC ⟨(i.1 + d) % m, Nat.mod_lt _ (by omega)⟩ = qC j := by
      apply congrArg qC; apply Fin.ext; dsimp only [d]; have hi := i.2; have hj := j.2
      rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
      rw [show i.1 + (j.1 + m - i.1) = j.1 + m by omega, Nat.add_mod_right, Nat.mod_eq_of_lt hj]
    obtain ⟨w, hw⟩ := hwalk_len d i
    exact ⟨w.copy rfl hEq, fun u v huv => by rw [SimpleGraph.Walk.edges_copy] at huv; exact hw u v huv⟩
  refine ⟨hkeep_se, hfout_keep, ?_⟩
  let qLab : Quot D_cap.map.vStep → ℕ := Quot.lift
    (fun z => (D_cap.all_labeled z).choose)
    (fun x y h => by
      have h1 := (D_cap.all_labeled x).choose_spec.2
      have h2 := (D_cap.all_labeled y).choose_spec.2
      rcases h with rfl | rfl
      · exact Option.some.inj (h1.symm.trans ((D_cap.isValid.2.1 x).1.symm.trans h2))
      · exact Option.some.inj (h1.symm.trans ((D_cap.isValid.2.1 x).2.symm.trans h2)))
  have hqLab : ∀ z : Fin D_cap.map.F, D_cap.map.lab z = some (qLab (Quot.mk D_cap.map.vStep z)) :=
    fun z => (D_cap.all_labeled z).choose_spec.2
  have hqLab_mem : ∀ q : Quot D_cap.map.vStep, qLab q ∈ B_cap := by
    intro q; induction q using Quot.ind with | _ z => exact (D_cap.all_labeled z).choose_spec.1
  have hq_adj_T : ∀ p q : Quot D_cap.map.vStep, D_cap.map.toMap.graph.Adj p q →
      qLab p ∈ C' → qLab q ∈ C' ∨ qLab q ∈ C := by
    intro p q ⟨_, e, he⟩ hpC'
    have hlab_e : (D_cap.map.lab e = some (qLab p) ∧ D_cap.map.lab (D_cap.map.t0 e) = some (qLab q)) ∨
        (D_cap.map.lab e = some (qLab q) ∧ D_cap.map.lab (D_cap.map.t0 e) = some (qLab p)) := by
      rcases he with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact Or.inl ⟨(hqLab e).trans (by rw [h1]), (hqLab (D_cap.map.t0 e)).trans (by rw [h2])⟩
      · exact Or.inr ⟨(hqLab e).trans (by rw [h1]), (hqLab (D_cap.map.t0 e)).trans (by rw [h2])⟩
    have hnot_out : ∀ i : Fin Ω.length, ¬ D_cap.map.SameEdge e (D_cap.map.faceStep^[i.1] D_cap.f_out) := by
      intro i hse
      have hke : keep e := (hkeep_se _ _ hse).mpr (hfout_keep _ (D_cap.map.sameFace_faceStep_iterate _ _))
      rcases hlab_e with ⟨h1, _⟩ | ⟨_, h2⟩
      · exact hke.1 _ hpC' h1
      · exact hke.2 _ hpC' h2
    obtain ⟨u, v, hu, hv, hadj⟩ := D_cap.nonRim_simple e hnot_out (fun _ _ h => by cases h)
    have hadj_pq : T_cap.Adj (qLab p) (qLab q) := by
      rcases hlab_e with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rw [Option.some.inj (h1.symm.trans hu), Option.some.inj (h2.symm.trans hv)]; exact hadj
      · rw [Option.some.inj (h1.symm.trans hu), Option.some.inj (h2.symm.trans hv)]; exact hadj.symm
    obtain ⟨r, hr, hreq⟩ := List.mem_iff_getElem.mp hpC'
    have hnbr := (hC'_nbrs ⟨r, by omega⟩ (qLab q) (hqLab_mem q)).mp (hreq ▸ hadj_pq)
    rcases hnbr with h | h | h | h
    · exact Or.inr (h ▸ List.getElem_mem _)
    · exact Or.inr (h ▸ List.getElem_mem _)
    · exact Or.inl (h ▸ List.getElem_mem _)
    · exact Or.inl (h ▸ List.getElem_mem _)
  have hshortcut : ∀ (len : ℕ) (p q : Quot D_cap.map.vStep)
      (w : D_cap.map.toMap.graph.Walk p q), w.length ≤ len →
      qLab p ∉ C' → qLab q ∉ C' →
      ∃ w' : D_cap.map.toMap.graph.Walk p q,
        ∀ u v, s(u, v) ∈ w'.edges → ∃ z : Fin D_cap.map.F, keep z ∧
          ((Quot.mk D_cap.map.vStep z = u ∧ Quot.mk D_cap.map.vStep (D_cap.map.t0 z) = v) ∨
           (Quot.mk D_cap.map.vStep z = v ∧ Quot.mk D_cap.map.vStep (D_cap.map.t0 z) = u)) := by
    intro len
    induction len with
    | zero =>
      intro p q w hlen _ _
      cases w with
      | nil => exact ⟨SimpleGraph.Walk.nil, fun _ _ h => by simp at h⟩
      | cons _ _ => simp at hlen
    | succ len ih =>
      intro p q w hlen hp hq
      cases w with
      | nil => exact ⟨SimpleGraph.Walk.nil, fun _ _ h => by simp at h⟩
      | @cons p r q hpr rest =>
        by_cases hr : qLab r ∉ C'
        · obtain ⟨w', hw'⟩ := ih r q rest (by simp at hlen; omega) hr hq
          have ⟨_, z, hz⟩ := hpr
          have hkz : keep z := by
            rcases hz with ⟨h1, h2⟩ | ⟨h1, h2⟩
            · exact ⟨fun v hv h => hp (by
                  have heq : qLab p = v := Option.some.inj ((h1 ▸ hqLab z).symm.trans h)
                  exact heq ▸ hv),
                fun v hv h => hr (by
                  have heq : qLab r = v := Option.some.inj ((h2 ▸ hqLab (D_cap.map.t0 z)).symm.trans h)
                  exact heq ▸ hv)⟩
            · exact ⟨fun v hv h => hr (by
                  have heq : qLab r = v := Option.some.inj ((h1 ▸ hqLab z).symm.trans h)
                  exact heq ▸ hv),
                fun v hv h => hp (by
                  have heq : qLab p = v := Option.some.inj ((h2 ▸ hqLab (D_cap.map.t0 z)).symm.trans h)
                  exact heq ▸ hv)⟩
          refine ⟨SimpleGraph.Walk.cons hpr w', fun u v huv => ?_⟩
          rw [SimpleGraph.Walk.edges_cons, List.mem_cons] at huv
          rcases huv with heq | huv'
          · rw [Sym2.eq_iff] at heq
            rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact ⟨z, hkz, hz⟩
            · exact ⟨z, hkz, hz.symm⟩
          · exact hw' u v huv'
        · push Not at hr
          have hpC : qLab p ∈ C := (hq_adj_T r p hpr.symm hr).resolve_left hp
          have hexit : ∀ {u q : Quot D_cap.map.vStep} (path : D_cap.map.toMap.graph.Walk u q),
              qLab u ∈ C' → qLab q ∉ C' →
              ∃ (s : Quot D_cap.map.vStep) (suf : D_cap.map.toMap.graph.Walk s q),
                qLab s ∈ C ∧ qLab s ∉ C' ∧ suf.length < path.length := by
            intro u q path
            induction path with
            | nil => intro hu hq'; exact absurd hu hq'
            | @cons u v q huv tail ih_t =>
              intro hu hq'
              by_cases hv : qLab v ∈ C'
              · obtain ⟨s, suf, hsC, hsC', hlt⟩ := ih_t hv hq'
                exact ⟨s, suf, hsC, hsC', by simp; omega⟩
              · exact ⟨v, tail, (hq_adj_T u v huv hu).resolve_left hv, hv, by simp⟩
          obtain ⟨s, suf, hsC, hsC', hlt_suf⟩ := hexit rest hr hq
          obtain ⟨w_sq, hw_sq⟩ := ih s q suf (by simp at hlen; omega) hsC' hq
          obtain ⟨ip, hip, hipeq⟩ := List.mem_iff_getElem.mp hpC
          obtain ⟨is, his, hiseq⟩ := List.mem_iff_getElem.mp hsC
          obtain ⟨w_ps, hw_ps⟩ := hC_kept_walk ⟨ip, hip⟩ ⟨is, his⟩
          have hp_eq : qC ⟨ip, hip⟩ = p := by
            induction p using Quot.ind with
            | _ p0 =>
              exact D_cap.isValid.2.2 _ p0 (qLab (Quot.mk D_cap.map.vStep p0))
                (hipeq ▸ (D_cap.isNode_iff _ |>.mpr (hC_sub _ (List.getElem_mem hip))).choose_spec) (hqLab p0)
          have hs_eq : qC ⟨is, his⟩ = s := by
            induction s using Quot.ind with
            | _ s0 =>
              exact D_cap.isValid.2.2 _ s0 (qLab (Quot.mk D_cap.map.vStep s0))
                (hiseq ▸ (D_cap.isNode_iff _ |>.mpr (hC_sub _ (List.getElem_mem his))).choose_spec) (hqLab s0)
          refine ⟨(w_ps.copy hp_eq hs_eq).append w_sq, fun u v huv => ?_⟩
          rw [SimpleGraph.Walk.edges_append, List.mem_append] at huv
          rcases huv with h1 | h2
          · rw [SimpleGraph.Walk.edges_copy] at h1; exact hw_ps u v h1
          · exact hw_sq u v h2
  intro a b ha hb
  have hex_walk : ∃ w : D_cap.map.toMap.graph.Walk (Quot.mk D_cap.map.vStep a) (Quot.mk D_cap.map.vStep b), True := by
    have hconn := D_cap.isValid.1.2.2.2.2 a b
    suffices h : ∀ x y : Fin D_cap.map.F, Relation.EqvGen D_cap.map.step x y →
        Nonempty (D_cap.map.toMap.graph.Walk (Quot.mk D_cap.map.vStep x) (Quot.mk D_cap.map.vStep y)) by
      obtain ⟨w⟩ := h a b hconn; exact ⟨w, trivial⟩
    intro x y hxy
    induction hxy with
    | refl _ => exact ⟨SimpleGraph.Walk.nil⟩
    | symm _ _ _ ih => obtain ⟨w⟩ := ih; exact ⟨w.reverse⟩
    | trans _ _ _ _ _ ih1 ih2 => obtain ⟨w1⟩ := ih1; obtain ⟨w2⟩ := ih2; exact ⟨w1.append w2⟩
    | rel u v huv =>
      rcases huv with rfl | rfl | rfl
      · by_cases hsv : D_cap.map.SameVertex u (D_cap.map.t0 u)
        · rw [hsv]; exact ⟨SimpleGraph.Walk.nil⟩
        · exact ⟨SimpleGraph.Walk.cons ⟨hsv, u, Or.inl ⟨rfl, rfl⟩⟩ SimpleGraph.Walk.nil⟩
      · rw [D_cap.map.sameVertex_t1 u]; exact ⟨SimpleGraph.Walk.nil⟩
      · rw [D_cap.map.sameVertex_t2 u]; exact ⟨SimpleGraph.Walk.nil⟩
  obtain ⟨w, _⟩ := hex_walk
  have ha' : qLab (Quot.mk D_cap.map.vStep a) ∉ C' := fun h => ha.1 _ h (hqLab a)
  have hb' : qLab (Quot.mk D_cap.map.vStep b) ∉ C' := fun h => hb.1 _ h (hqLab b)
  exact hshortcut w.length _ _ w (le_refl _) ha' hb'

/-- After peeling `C'` from `D_cap.map` via `peelToConnectedSubgraph_rot`, the `2m` cap triangles
`T₁(r)` and `T₂(r)` merge into a single simple `m`-gon face `f_C1` off `f_out1` carrying `C`. -/
public theorem peel_cap_face_C {T_cap : SimpleGraph ℕ} {B_cap : Finset ℕ} {Ω C C' : List ℕ}
    (D_cap : ExteriorDiskDrawing T_cap B_cap Ω B_cap T_cap none)
    (h4 : ∀ U : Finset ℕ, U.Nonempty → U ⊆ B_cap → Disjoint U Ω.toFinset →
      4 ≤ (simpleNbrs T_cap B_cap U).card)
    (hC_len : 4 ≤ C.length) (hC'_len : C'.length = C.length)
    (hCC'_nd : (C ++ C').Nodup)
    (hC_sub : ∀ v ∈ C, v ∈ B_cap) (hC'_sub : ∀ v ∈ C', v ∈ B_cap)
    (hC_adj : ∀ r : Fin C.length,
      T_cap.Adj C[r] (C[(r.1 + 1) % C.length]'(Nat.mod_lt _ (by omega))))
    (hC'_nbrs : ∀ r : Fin C.length, ∀ v ∈ B_cap,
      T_cap.Adj (C'[r.1]'(by omega)) v ↔
        v = C[r] ∨
        v = C[(r.1 + 1) % C.length]'(Nat.mod_lt _ (by omega)) ∨
        v = C'[(r.1 + C.length - 1) % C.length]'(by have := Nat.mod_lt (r.1 + C.length - 1) (show 0 < C.length by omega); omega) ∨
        v = C'[(r.1 + 1) % C.length]'(by have := Nat.mod_lt (r.1 + 1) (show 0 < C.length by omega); omega))
    {keep : Fin D_cap.map.F → Prop}
    (hkeep_def : ∀ z, keep z ↔
      (∀ v ∈ C', D_cap.map.lab z ≠ some v) ∧ (∀ v ∈ C', D_cap.map.lab (D_cap.map.t0 z) ≠ some v))
    (hkeep_se : ∀ a b, D_cap.map.SameEdge a b → (keep a ↔ keep b))
    (hfout_keep : ∀ w : Fin D_cap.map.F, D_cap.map.SameFace D_cap.f_out w → keep w)
    {M₁ : NodeMap} (e₁ : {z : Fin D_cap.map.F // keep z} ≃ Fin M₁.F)
    (hM₁v : M₁.IsValid)
    (hlab₁ : ∀ z, M₁.lab (e₁ z) = D_cap.map.lab z.1)
    (ht0₁ : ∀ z, (e₁.symm (M₁.t0 (e₁ z))).1 = D_cap.map.t0 z.1)
    (hfout1_sf : ∀ w : {z : Fin D_cap.map.F // keep z},
      M₁.SameFace (e₁ ⟨D_cap.f_out, hfout_keep D_cap.f_out (D_cap.map.sameFace_refl _)⟩) (e₁ w) ↔
        D_cap.map.SameFace D_cap.f_out w.1)
    (hrot₁ : ∀ (z : {z : Fin D_cap.map.F // keep z}) (k : ℕ),
      (∀ i < k, ¬ keep ((D_cap.map.t1 ∘ D_cap.map.t2)^[i] (D_cap.map.t1 z.1))) →
      keep ((D_cap.map.t1 ∘ D_cap.map.t2)^[k] (D_cap.map.t1 z.1)) →
      (e₁.symm (M₁.t1 (e₁ z))).1 = (D_cap.map.t1 ∘ D_cap.map.t2)^[k] (D_cap.map.t1 z.1)) :
    ∃ f_C1 : Fin M₁.F,
      ¬ M₁.SameFace (e₁ ⟨D_cap.f_out, hfout_keep D_cap.f_out (D_cap.map.sameFace_refl _)⟩) f_C1 ∧
      M₁.faceLength f_C1 = C.length ∧
      ∀ i : Fin C.length, M₁.lab (M₁.faceStep^[i.1] f_C1) = some C[i] := by
  classical
  let m := C.length
  have hm4 : 4 ≤ m := hC_len
  have hC_nd : C.Nodup := (List.nodup_append.mp hCC'_nd).1
  have hC'_nd : C'.Nodup := (List.nodup_append.mp hCC'_nd).2.1
  have hCC'_disj : ∀ x ∈ C, ∀ y ∈ C', x ≠ y := (List.nodup_append.mp hCC'_nd).2.2
  have hT₁_ex : ∀ r : Fin m,
      let a := C[r]
      let b := C[(r.1 + 1) % m]'(Nat.mod_lt _ (by omega))
      let p := C'[r.1]'(by omega)
      ∃ f_T : Fin D_cap.map.F,
        D_cap.map.faceLength f_T = 3 ∧
        ¬ D_cap.map.SameFace D_cap.f_out f_T ∧
        (∀ w, D_cap.map.SameFace f_T w → D_cap.map.lab w = some a ∨ D_cap.map.lab w = some b ∨ D_cap.map.lab w = some p) ∧
        (D_cap.map.AppearsAround f_T [a, b, p] ∨ D_cap.map.AppearsAround f_T [a, p, b]) := by
    intro r
    have ha : C[r] ∈ B_cap := hC_sub _ (List.getElem_mem _)
    have hb : C[(r.1 + 1) % m]'(Nat.mod_lt _ (by omega)) ∈ B_cap := hC_sub _ (List.getElem_mem _)
    have hp : C'[r.1]'(by omega) ∈ B_cap := hC'_sub _ (List.getElem_mem _)
    have hab : T_cap.Adj C[r] (C[(r.1 + 1) % m]'(Nat.mod_lt _ (by omega))) := hC_adj r
    have hbp : T_cap.Adj (C[(r.1 + 1) % m]'(Nat.mod_lt _ (by omega))) (C'[r.1]'(by omega)) :=
      ((hC'_nbrs r _ hb).mpr (Or.inr (Or.inl rfl))).symm
    have hpa : T_cap.Adj (C'[r.1]'(by omega)) C[r] := (hC'_nbrs r _ ha).mpr (Or.inl rfl)
    obtain ⟨f_T, hfl, hout, _, hlabs, happ⟩ := claim_8_A_triple_faces D_cap h4 ha hb hp hab hbp hpa
    exact ⟨f_T, hfl, hout, hlabs, happ⟩
  have hT₂_ex : ∀ r : Fin m,
      let p := C'[r.1]'(by omega)
      let b := C[(r.1 + 1) % m]'(Nat.mod_lt _ (by omega))
      let q := C'[(r.1 + 1) % m]'(by have := Nat.mod_lt (r.1 + 1) (show 0 < m by omega); omega)
      ∃ f_T : Fin D_cap.map.F,
        D_cap.map.faceLength f_T = 3 ∧
        ¬ D_cap.map.SameFace D_cap.f_out f_T ∧
        (∀ w, D_cap.map.SameFace f_T w → D_cap.map.lab w = some p ∨ D_cap.map.lab w = some b ∨ D_cap.map.lab w = some q) ∧
        (D_cap.map.AppearsAround f_T [p, b, q] ∨ D_cap.map.AppearsAround f_T [p, q, b]) := by
    intro r
    have hp : C'[r.1]'(by omega) ∈ B_cap := hC'_sub _ (List.getElem_mem _)
    have hb : C[(r.1 + 1) % m]'(Nat.mod_lt _ (by omega)) ∈ B_cap := hC_sub _ (List.getElem_mem _)
    have hq : C'[(r.1 + 1) % m]'(by have := Nat.mod_lt (r.1 + 1) (show 0 < m by omega); omega) ∈ B_cap :=
      hC'_sub _ (List.getElem_mem _)
    have hpb : T_cap.Adj (C'[r.1]'(by omega)) (C[(r.1 + 1) % m]'(Nat.mod_lt _ (by omega))) :=
      (hC'_nbrs r _ hb).mpr (Or.inr (Or.inl rfl))
    have hbq : T_cap.Adj (C[(r.1 + 1) % m]'(Nat.mod_lt _ (by omega)))
        (C'[(r.1 + 1) % m]'(by have := Nat.mod_lt (r.1 + 1) (show 0 < m by omega); omega)) :=
      ((hC'_nbrs ⟨(r.1 + 1) % m, Nat.mod_lt _ (by omega)⟩ _ hb).mpr (Or.inl rfl)).symm
    have hqp : T_cap.Adj (C'[(r.1 + 1) % m]'(by have := Nat.mod_lt (r.1 + 1) (show 0 < m by omega); omega))
        (C'[r.1]'(by omega)) := ((hC'_nbrs r _ hq).mpr (Or.inr (Or.inr (Or.inr rfl)))).symm
    obtain ⟨f_T, hfl, hout, _, hlabs, happ⟩ := claim_8_A_triple_faces D_cap h4 hp hb hq hpb hbq hqp
    exact ⟨f_T, hfl, hout, hlabs, happ⟩
  choose T₁ hT₁_fl hT₁_out hT₁_labs hT₁_app using hT₁_ex
  choose T₂ hT₂_fl hT₂_out hT₂_labs hT₂_app using hT₂_ex
  have hzC_ex : ∀ r : Fin m,
      ∃ z : Fin D_cap.map.F, D_cap.map.SameFace (T₁ r) z ∧
        D_cap.map.lab z = some C[r] ∧
        D_cap.map.lab (D_cap.map.t0 z) = some (C[(r.1 + 1) % m]'(Nat.mod_lt _ (by omega))) ∧
        D_cap.map.lab (D_cap.map.t0 (D_cap.map.t1 z)) = some (C'[r.1]'(by omega)) := by
    intro r
    have hab : C[r] ≠ C[(r.1 + 1) % m]'(Nat.mod_lt _ (by omega)) := (hC_adj r).ne
    have hbp : C[(r.1 + 1) % m]'(Nat.mod_lt _ (by omega)) ≠ C'[r.1]'(by omega) :=
      hCC'_disj _ (List.getElem_mem _) _ (List.getElem_mem _)
    have hpa : C'[r.1]'(by omega) ≠ C[r] :=
      (hCC'_disj _ (List.getElem_mem _) _ (List.getElem_mem _)).symm
    exact (triangle_flag_of_ends D_cap.isValid (hT₁_fl r) hab hbp hpa (hT₁_labs r) (hT₁_app r)).1
  choose zC hzC_sf hzC_a hzC_b hzC_c using hzC_ex
  have hzC_keep : ∀ r : Fin m, keep (zC r) := fun r =>
    (hkeep_def _).mpr ⟨fun v hv h => hCC'_disj _ (List.getElem_mem _) v hv (Option.some.inj ((hzC_a r).symm.trans h)),
      fun v hv h => hCC'_disj _ (List.getElem_mem _) v hv (Option.some.inj ((hzC_b r).symm.trans h))⟩
  have hM₁_faceStep_zC : ∀ r : Fin m,
      M₁.faceStep (e₁ ⟨zC r, hzC_keep r⟩) =
        e₁ ⟨zC ⟨(r.1 + 1) % m, Nat.mod_lt _ (by omega)⟩, hzC_keep _⟩ := by
    intro r
    let r1 : Fin m := ⟨(r.1 + 1) % m, Nat.mod_lt _ (by omega)⟩
    let r2 : Fin m := ⟨(r1.1 + 1) % m, Nat.mod_lt _ (by omega)⟩
    let u := D_cap.map.t0 (zC r)
    have hu_keep : keep u := (hkeep_se (zC r) u (D_cap.map.sameEdge_t0 (zC r))).mp (hzC_keep r)
    let y₀ := D_cap.map.t1 u
    have hy₀_sf : D_cap.map.SameFace (T₁ r) y₀ :=
      (hzC_sf r).trans ((D_cap.map.sameFace_t0 _).trans (D_cap.map.sameFace_t1 _))
    have hy₀_lab : D_cap.map.lab y₀ = some C[r1] := (D_cap.isValid.2.1 u).1.trans (hzC_b r)
    have hy₀_t0 : D_cap.map.lab (D_cap.map.t0 y₀) = some (C'[r.1]'(by omega)) := by
      have hfl3 : D_cap.map.faceLength (zC r) = 3 :=
        (D_cap.isValid.1.faceLength_eq_of_sameFace (hzC_sf r)).trans (hT₁_fl r)
      have hper : D_cap.map.faceStep^[3] (zC r) = zC r := hfl3 ▸ D_cap.map.faceStep_iterate_faceLength (zC r)
      have hstep2 : D_cap.map.t0 (D_cap.map.faceStep^[2] (zC r)) = D_cap.map.t1 (zC r) :=
        D_cap.isValid.1.t1_injective (by rw [D_cap.isValid.1.t1_t1]; exact hper)
      have hf2 : D_cap.map.faceStep^[2] (zC r) = D_cap.map.t0 (D_cap.map.t1 (zC r)) := by
        rw [← hstep2, D_cap.isValid.1.t0_t0]
      have h1 : D_cap.map.lab (D_cap.map.faceStep y₀) = some (C'[r.1]'(by omega)) := by
        change D_cap.map.lab (D_cap.map.faceStep^[2] (zC r)) = _; rw [hf2]; exact hzC_c r
      exact (D_cap.isValid.2.1 (D_cap.map.t0 y₀)).1.symm.trans h1
    have hy₀_nk : ¬ keep y₀ := fun h => ((hkeep_def _).mp h).2 _ (List.getElem_mem _) hy₀_t0
    have hT12_ne : ¬ D_cap.map.SameFace (T₁ r) (T₂ r) := by
      intro h
      have hq_mem : ∃ w, D_cap.map.SameFace (T₂ r) w ∧ D_cap.map.lab w = some (C'[r1.1]'(by omega)) := by
        rcases hT₂_app r with ⟨w, hw, pos, _, _, hlp⟩ | ⟨w, hw, pos, _, _, hlp⟩
        · exact ⟨_, hw.trans (D_cap.map.sameFace_faceStep_iterate w _), hlp ⟨2, by simp⟩⟩
        · exact ⟨_, hw.trans (D_cap.map.sameFace_faceStep_iterate w _), hlp ⟨1, by simp⟩⟩
      obtain ⟨w, hw, hlw⟩ := hq_mem
      rcases hT₁_labs r w (h.trans hw) with h1 | h2 | h3
      · exact hCC'_disj _ (List.getElem_mem _) _ (List.getElem_mem _) (Option.some.inj (h1.symm.trans hlw))
      · exact hCC'_disj _ (List.getElem_mem _) _ (List.getElem_mem _) (Option.some.inj (h2.symm.trans hlw))
      · have hmod := (List.Nodup.getElem_inj_iff hC'_nd).mp (Option.some.inj (h3.symm.trans hlw))
        dsimp only [r1] at hmod
        by_cases hrm : r.1 + 1 < m
        · rw [Nat.mod_eq_of_lt hrm] at hmod; omega
        · have heq : r.1 + 1 = m := by omega
          rw [heq, Nat.mod_self] at hmod; omega
    have hnot_out_C' : ∀ x : Fin D_cap.map.F, ¬ keep x →
        ∀ i : Fin Ω.length, ¬ D_cap.map.SameEdge x (D_cap.map.faceStep^[i.1] D_cap.f_out) :=
      fun x hnk i hse => hnk ((hkeep_se _ _ hse).mpr (hfout_keep _ (D_cap.map.sameFace_faceStep_iterate _ _)))
    have hba : C[r1] ≠ C'[r.1]'(by omega) := hCC'_disj _ (List.getElem_mem _) _ (List.getElem_mem _)
    have haq : C'[r.1]'(by omega) ≠ C'[r1.1]'(by omega) := fun h => by
      have hmod := (List.Nodup.getElem_inj_iff hC'_nd).mp h; dsimp only [r1] at hmod
      by_cases hrm : r.1 + 1 < m
      · rw [Nat.mod_eq_of_lt hrm] at hmod; omega
      · have heq : r.1 + 1 = m := by omega
        rw [heq, Nat.mod_self] at hmod; omega
    have hqb : C'[r1.1]'(by omega) ≠ C[r1] := (hCC'_disj _ (List.getElem_mem _) _ (List.getElem_mem _)).symm
    have hT2_labs' : ∀ w, D_cap.map.SameFace (T₂ r) w →
        D_cap.map.lab w = some C[r1] ∨ D_cap.map.lab w = some (C'[r.1]'(by omega)) ∨
        D_cap.map.lab w = some (C'[r1.1]'(by omega)) := fun w hw => by
      rcases hT₂_labs r w hw with h | h | h
      · exact Or.inr (Or.inl h)
      · exact Or.inl h
      · exact Or.inr (Or.inr h)
    have hT2_app' : D_cap.map.AppearsAround (T₂ r) [C[r1], C'[r.1]'(by omega), C'[r1.1]'(by omega)] ∨
        D_cap.map.AppearsAround (T₂ r) [C[r1], C'[r1.1]'(by omega), C'[r.1]'(by omega)] := by
      rcases hT₂_app r with h1 | h2
      · exact Or.inr (triangle_appearsAround_rot D_cap.isValid (hT₂_fl r) h1)
      · exact Or.inl (triangle_appearsAround_rot D_cap.isValid (hT₂_fl r)
          (triangle_appearsAround_rot D_cap.isValid (hT₂_fl r) h2))
    obtain ⟨⟨w₂, hw₂_sf, hw₂_a, hw₂_b, hw₂_c⟩, hT2_uniq⟩ :=
      triangle_flag_of_ends D_cap.isValid (hT₂_fl r) hba haq hqb hT2_labs' hT2_app'
    have hw₂_nk : ¬ keep w₂ := fun h => ((hkeep_def _).mp h).2 _ (List.getElem_mem _) hw₂_b
    have hse_y0_w2 : D_cap.map.SameEdge y₀ w₂ :=
      D_cap.nonRim_unique y₀ w₂ (hnot_out_C' y₀ hy₀_nk) (fun _ _ h => by cases h)
        (hnot_out_C' w₂ hw₂_nk) (fun _ _ h => by cases h) _ _ hy₀_lab hy₀_t0 (Or.inl ⟨hw₂_a, hw₂_b⟩)
    have ht2y₀_sf : D_cap.map.SameFace (T₂ r) (D_cap.map.t2 y₀) :=
      t2_mem_other_triangle D_cap hT12_ne hy₀_sf hw₂_sf hse_y0_w2
    have ht2y₀_a : D_cap.map.lab (D_cap.map.t2 y₀) = some C[r1] := (D_cap.isValid.2.1 y₀).2.trans hy₀_lab
    have ht2y₀_b : D_cap.map.lab (D_cap.map.t0 (D_cap.map.t2 y₀)) = some (C'[r.1]'(by omega)) := by
      rw [D_cap.isValid.1.t0_t2]; exact (D_cap.isValid.2.1 (D_cap.map.t0 y₀)).2.trans hy₀_t0
    have ht2y₀_eq : D_cap.map.t2 y₀ = w₂ := hT2_uniq _ _ ht2y₀_sf hw₂_sf ht2y₀_a ht2y₀_b hw₂_a hw₂_b
    let y₁ := D_cap.map.t1 (D_cap.map.t2 y₀)
    have hy₁_eq : y₁ = D_cap.map.t1 w₂ := congrArg D_cap.map.t1 ht2y₀_eq
    have hy₁_sf : D_cap.map.SameFace (T₂ r) y₁ := hy₁_eq ▸ hw₂_sf.trans (D_cap.map.sameFace_t1 w₂)
    have hy₁_a : D_cap.map.lab y₁ = some C[r1] := hy₁_eq ▸ (D_cap.isValid.2.1 w₂).1.trans hw₂_a
    have hy₁_b : D_cap.map.lab (D_cap.map.t0 y₁) = some (C'[r1.1]'(by omega)) := hy₁_eq ▸ hw₂_c
    have hy₁_nk : ¬ keep y₁ := fun h => ((hkeep_def _).mp h).2 _ (List.getElem_mem _) hy₁_b
    have hT21_ne : ¬ D_cap.map.SameFace (T₂ r) (T₁ r1) := by
      intro h
      have hq_mem : ∃ w, D_cap.map.SameFace (T₁ r1) w ∧ D_cap.map.lab w = some C[r2] := by
        rcases hT₁_app r1 with ⟨w, hw, pos, _, _, hlp⟩ | ⟨w, hw, pos, _, _, hlp⟩
        · exact ⟨_, hw.trans (D_cap.map.sameFace_faceStep_iterate w _), hlp ⟨1, by simp⟩⟩
        · exact ⟨_, hw.trans (D_cap.map.sameFace_faceStep_iterate w _), hlp ⟨2, by simp⟩⟩
      obtain ⟨w, hw, hlw⟩ := hq_mem
      rcases hT₂_labs r w (h.trans hw) with h1 | h2 | h3
      · exact hCC'_disj _ (List.getElem_mem _) _ (List.getElem_mem _) (Option.some.inj (hlw.symm.trans h1))
      · exact (hC_adj r1).ne (Option.some.inj (h2.symm.trans hlw))
      · exact hCC'_disj _ (List.getElem_mem _) _ (List.getElem_mem _) (Option.some.inj (hlw.symm.trans h3))
    have ht1z_sf : D_cap.map.SameFace (T₁ r1) (D_cap.map.t1 (zC r1)) :=
      (hzC_sf r1).trans (D_cap.map.sameFace_t1 (zC r1))
    have ht1z_a : D_cap.map.lab (D_cap.map.t1 (zC r1)) = some C[r1] :=
      (D_cap.isValid.2.1 (zC r1)).1.trans (hzC_a r1)
    have ht1z_b : D_cap.map.lab (D_cap.map.t0 (D_cap.map.t1 (zC r1))) = some (C'[r1.1]'(by omega)) :=
      hzC_c r1
    have ht1z_nk : ¬ keep (D_cap.map.t1 (zC r1)) := fun h => ((hkeep_def _).mp h).2 _ (List.getElem_mem _) ht1z_b
    have hse_y1_t1z : D_cap.map.SameEdge y₁ (D_cap.map.t1 (zC r1)) :=
      D_cap.nonRim_unique y₁ _ (hnot_out_C' y₁ hy₁_nk) (fun _ _ h => by cases h)
        (hnot_out_C' _ ht1z_nk) (fun _ _ h => by cases h) _ _ hy₁_a hy₁_b (Or.inl ⟨ht1z_a, ht1z_b⟩)
    have ht2y₁_sf : D_cap.map.SameFace (T₁ r1) (D_cap.map.t2 y₁) :=
      t2_mem_other_triangle D_cap hT21_ne hy₁_sf ht1z_sf hse_y1_t1z
    have ht2y₁_a : D_cap.map.lab (D_cap.map.t2 y₁) = some C[r1] := (D_cap.isValid.2.1 y₁).2.trans hy₁_a
    have ht2y₁_b : D_cap.map.lab (D_cap.map.t0 (D_cap.map.t2 y₁)) = some (C'[r1.1]'(by omega)) := by
      rw [D_cap.isValid.1.t0_t2]; exact (D_cap.isValid.2.1 (D_cap.map.t0 y₁)).2.trans hy₁_b
    have ht2y₁_eq : D_cap.map.t2 y₁ = D_cap.map.t1 (zC r1) := by
      have h1a : C[r1] ≠ C'[r1.1]'(by omega) := hCC'_disj _ (List.getElem_mem _) _ (List.getElem_mem _)
      have h1b : C'[r1.1]'(by omega) ≠ C[r2] := (hCC'_disj _ (List.getElem_mem _) _ (List.getElem_mem _)).symm
      have h1c : C[r2] ≠ C[r1] := (hC_adj r1).ne.symm
      have hT1_labs' : ∀ w, D_cap.map.SameFace (T₁ r1) w →
          D_cap.map.lab w = some C[r1] ∨ D_cap.map.lab w = some (C'[r1.1]'(by omega)) ∨
          D_cap.map.lab w = some C[r2] := fun w hw => by
        rcases hT₁_labs r1 w hw with h | h | h
        · exact Or.inl h
        · exact Or.inr (Or.inr h)
        · exact Or.inr (Or.inl h)
      exact (triangle_flag_of_ends D_cap.isValid (hT₁_fl r1) h1a h1b h1c hT1_labs' (hT₁_app r1).symm).2
        _ _ ht2y₁_sf ht1z_sf ht2y₁_a ht2y₁_b ht1z_a ht1z_b
    have hy₂_eq : D_cap.map.t1 (D_cap.map.t2 y₁) = zC r1 := by
      rw [ht2y₁_eq, D_cap.isValid.1.t1_t1]
    have hrot_u := hrot₁ ⟨u, hu_keep⟩ 2 (fun i hi => by
      interval_cases i
      · exact hy₀_nk
      · exact hy₁_nk) (by simpa [Function.iterate_succ_apply', y₁, y₀] using hy₂_eq.symm ▸ hzC_keep r1)
    have ht0_eq : M₁.t0 (e₁ ⟨zC r, hzC_keep r⟩) = e₁ ⟨u, hu_keep⟩ := by
      apply e₁.symm.injective; apply Subtype.ext; rw [ht0₁]; simp [u]
    change M₁.t1 (M₁.t0 (e₁ ⟨zC r, hzC_keep r⟩)) = e₁ ⟨zC r1, hzC_keep r1⟩
    rw [ht0_eq]
    apply e₁.symm.injective; apply Subtype.ext
    rw [hrot_u]
    simpa [Function.iterate_succ_apply', y₁, y₀] using hy₂_eq
  let f_C1 : Fin M₁.F := e₁ ⟨zC ⟨0, by omega⟩, hzC_keep _⟩
  have hf_C1_iter : ∀ j : ℕ, M₁.faceStep^[j] f_C1 =
      e₁ ⟨zC ⟨j % m, Nat.mod_lt _ (by omega)⟩, hzC_keep _⟩ := by
    intro j; induction j with
    | zero => simp [f_C1]
    | succ j ih =>
      rw [Function.iterate_succ_apply', ih, hM₁_faceStep_zC]
      apply congrArg e₁; apply Subtype.ext; apply congrArg zC; apply Fin.ext
      exact Nat.mod_add_mod j m 1
  have hf_C1_fl : M₁.faceLength f_C1 = m := by
    have hper : M₁.faceStep^[m] f_C1 = f_C1 := by
      rw [hf_C1_iter m]; simp [f_C1]
    have hle : M₁.faceLength f_C1 ≤ m := Function.IsPeriodicPt.minimalPeriod_le (by omega) hper
    by_contra hne
    have hlt : M₁.faceLength f_C1 < m := by omega
    have hpos : 0 < M₁.faceLength f_C1 := hM₁v.1.faceLength_pos f_C1
    have h1 := M₁.faceStep_iterate_faceLength f_C1
    rw [hf_C1_iter] at h1
    have hlab_eq := congrArg M₁.lab h1
    dsimp only [f_C1] at hlab_eq
    rw [hlab₁, hlab₁, hzC_a, hzC_a] at hlab_eq
    have := (List.Nodup.getElem_inj_iff hC_nd).mp (Option.some.inj hlab_eq)
    change M₁.faceLength f_C1 % m = 0 at this
    rw [Nat.mod_eq_of_lt hlt] at this
    omega
  have hf_C1_lab : ∀ i : Fin m, M₁.lab (M₁.faceStep^[i.1] f_C1) = some C[i] := by
    intro i; rw [hf_C1_iter i.1, hlab₁, hzC_a]; congr 2; exact Fin.ext (Nat.mod_eq_of_lt i.2)
  refine ⟨f_C1, ?_, hf_C1_fl, hf_C1_lab⟩
  rw [hfout1_sf]
  exact fun h => hT₁_out ⟨0, by omega⟩ (h.trans (hzC_sf ⟨0, by omega⟩).symm)

public section

/-- **Peeling the cap `C'` from the capped torso drawing (Lemma 8.7):**
given an `ExteriorDiskDrawing` `D_cap` of the 4-neighbour capped torso `T_cap` on `B_cap` with
cap cycles `C` and `C'` (`4 ≤ m`, `(C ++ C').Nodup`, `C ∪ C' ⊆ B_cap`, `C' ∩ Ω = ∅`, and each
`C'[r]` having exact `T_cap`-neighbours `{C[r], C[(r+1)%m], C'[(r-1)%m], C'[(r+1)%m]}`), peeling
all edges incident to `C'` via `NodeMap.peelToConnectedSubgraph_rot` and carving an inner boundary
cycle on `C` via `NodeMap.addRimBigons` yields an `ExteriorDiskDrawing` on `V_ext = B_cap \ C'` with
exterior graph `E_ext = T_cap|_V_ext` and dedicated inner vortex boundary `some C`. -/
theorem peel_cap_to_inner_face {T_cap : SimpleGraph ℕ} {B_cap : Finset ℕ} {Ω C C' : List ℕ}
    (D_cap : ExteriorDiskDrawing T_cap B_cap Ω B_cap T_cap none)
    (h4 : ∀ U : Finset ℕ, U.Nonempty → U ⊆ B_cap → Disjoint U Ω.toFinset →
      4 ≤ (simpleNbrs T_cap B_cap U).card)
    (hC_len : 4 ≤ C.length) (hC'_len : C'.length = C.length)
    (hCC'_nd : (C ++ C').Nodup)
    (hC_sub : ∀ v ∈ C, v ∈ B_cap) (hC'_sub : ∀ v ∈ C', v ∈ B_cap)
    (hC'_disj_Ω : ∀ v ∈ C', v ∉ Ω)
    (hC_adj : ∀ r : Fin C.length,
      T_cap.Adj C[r] (C[(r.1 + 1) % C.length]'(Nat.mod_lt _ (by omega))))
    (hC'_nbrs : ∀ r : Fin C.length, ∀ v ∈ B_cap,
      T_cap.Adj (C'[r.1]'(by omega)) v ↔
        v = C[r] ∨
        v = C[(r.1 + 1) % C.length]'(Nat.mod_lt _ (by omega)) ∨
        v = C'[(r.1 + C.length - 1) % C.length]'(by have := Nat.mod_lt (r.1 + C.length - 1) (show 0 < C.length by omega); omega) ∨
        v = C'[(r.1 + 1) % C.length]'(by have := Nat.mod_lt (r.1 + 1) (show 0 < C.length by omega); omega)) :
    let V_ext := B_cap \ C'.toFinset
    let E_ext : SimpleGraph ℕ :=
      { Adj := fun u v => u ∈ V_ext ∧ v ∈ V_ext ∧ T_cap.Adj u v
        symm := ⟨fun _ _ ⟨hu, hv, h⟩ => ⟨hv, hu, h.symm⟩⟩
        loopless := ⟨fun _ ⟨_, _, h⟩ => T_cap.loopless.irrefl _ h⟩ }
    Nonempty (ExteriorDiskDrawing T_cap B_cap Ω V_ext E_ext (some C)) := by
  classical
  intro V_ext E_ext
  let m := C.length
  have hm4 : 4 ≤ m := hC_len
  have hC_nd : C.Nodup := (List.nodup_append.mp hCC'_nd).1
  have hCC'_disj : ∀ x ∈ C, ∀ y ∈ C', x ≠ y := (List.nodup_append.mp hCC'_nd).2.2
  have hC_mem_Vext : ∀ v ∈ C, v ∈ V_ext := fun v hv =>
    Finset.mem_sdiff.mpr ⟨hC_sub v hv, fun h => hCC'_disj v hv v (List.mem_toFinset.mp h) rfl⟩
  have hΩ_mem_Vext : ∀ v ∈ Ω, v ∈ V_ext := fun v hv =>
    Finset.mem_sdiff.mpr ⟨D_cap.hΩ_sub v hv, fun h => hC'_disj_Ω v (List.mem_toFinset.mp h) hv⟩
  let keep : Fin D_cap.map.F → Prop := fun z =>
    (∀ v ∈ C', D_cap.map.lab z ≠ some v) ∧ (∀ v ∈ C', D_cap.map.lab (D_cap.map.t0 z) ≠ some v)
  obtain ⟨hkeep_se, hfout_keep, hkeep_conn⟩ :=
    peel_cap_keep_conn D_cap hC_len hC'_len hCC'_nd hC_sub hC'_disj_Ω hC_adj hC'_nbrs
  have hkeep_ne : ∃ z, keep z := ⟨D_cap.f_out, hfout_keep D_cap.f_out (D_cap.map.sameFace_refl _)⟩
  obtain ⟨M₁, e₁, hM₁v, hM₁χ, hlab₁, ht0₁, _, _, hse₁, hface₁, hrot₁⟩ :=
    D_cap.map.peelToConnectedSubgraph_rot D_cap.isValid D_cap.eulerChar hkeep_se hkeep_ne hkeep_conn
  let f_out1 : Fin M₁.F := e₁ ⟨D_cap.f_out, hfout_keep D_cap.f_out (D_cap.map.sameFace_refl _)⟩
  obtain ⟨hfout1_iter, hfout1_fl, hfout1_sf, _⟩ :=
    hface₁ ⟨D_cap.f_out, hfout_keep D_cap.f_out (D_cap.map.sameFace_refl _)⟩ hfout_keep
  obtain ⟨f_C1, hne_out_C1, hf_C1_fl, hf_C1_lab⟩ :=
    peel_cap_face_C D_cap h4 hC_len hC'_len hCC'_nd hC_sub hC'_sub hC_adj hC'_nbrs
      (fun _ => Iff.rfl) hkeep_se hfout_keep e₁ hM₁v hlab₁ ht0₁ hfout1_sf hrot₁
  -- Now carve a dedicated inner boundary cycle on `C` inside `f_C1` via `NodeMap.addRimBigons`!
  obtain ⟨M₂, emb₂, fi, _, hM₂v, hM₂χ, hM₂N, hlab₂, ht0₂, hse₂, hall₂,
    hfi_fl, hfi_lab, _, hfi_fresh, hfi_cov, _, _, hunt₂⟩ :=
    M₁.addRimBigons hM₁v (by omega : 3 ≤ C.length) hC_nd hf_C1_fl hf_C1_lab
  -- Check `f_out2 := emb₂ f_out1`!
  let f_out2 : Fin M₂.F := emb₂ f_out1
  obtain ⟨hfout2_ne_fi, _, _, hfout2_iter, hfout2_fl', _⟩ := hunt₂ f_out1 (fun h => hne_out_C1 h.symm)
  have hfout2_fl : M₂.faceLength f_out2 = Ω.length :=
    hfout2_fl'.trans (hfout1_fl.trans D_cap.f_out_len)
  have hfout2_lab : ∀ i : Fin Ω.length, M₂.lab (M₂.faceStep^[i.1] f_out2) = some Ω[i] := by
    intro i
    rw [hfout2_iter i.1, hlab₂]
    have h1 := hfout1_iter i.1
    have h2 : M₁.lab (M₁.faceStep^[i.1] f_out1) = D_cap.map.lab (D_cap.map.faceStep^[i.1] D_cap.f_out) := by
      have := hlab₁ (e₁.symm (M₁.faceStep^[i.1] f_out1))
      rw [Equiv.apply_symm_apply, h1] at this; exact this
    exact h2.trans (D_cap.f_out_lab i)
  -- `M₂.IsNode v ↔ v ∈ V_ext` and `all_labeled`:
  have hM₁_all : ∀ z : Fin M₁.F, ∃ v ∈ V_ext, M₁.lab z = some v := by
    intro z
    let u := e₁.symm z
    have hzu : z = e₁ u := (e₁.apply_symm_apply z).symm
    obtain ⟨v, hvB, hlv⟩ := D_cap.all_labeled u.1
    have hv_not_C' : v ∉ C' := fun hvC' => u.2.1 v hvC' hlv
    exact ⟨v, Finset.mem_sdiff.mpr ⟨hvB, fun h => hv_not_C' (List.mem_toFinset.mp h)⟩,
      hzu ▸ (hlab₁ u).trans hlv⟩
  have hM₂_isNode : ∀ v, M₂.IsNode v ↔ v ∈ V_ext := by
    intro v
    rw [hM₂N v]
    constructor
    · rintro ⟨z, hz⟩
      obtain ⟨w, hw, hlw⟩ := hM₁_all z
      exact Option.some.inj (hz.symm.trans hlw) ▸ hw
    · intro hv
      have hvB : v ∈ B_cap := (Finset.mem_sdiff.mp hv).1
      have hv_not_C' : v ∉ C' := fun h => (Finset.mem_sdiff.mp hv).2 (List.mem_toFinset.mpr h)
      by_cases hvΩ : v ∈ Ω
      · obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hvΩ
        exact ⟨M₁.faceStep^[i] f_out1, by
          have := hfout2_lab ⟨i, hi⟩
          rw [hfout2_iter i, hlab₂] at this; exact this⟩
      · by_cases hvC : v ∈ C
        · obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hvC
          exact ⟨M₁.faceStep^[i] f_C1, hf_C1_lab ⟨i, hi⟩⟩
        · have hnbr4 := h4 {v} (Finset.singleton_nonempty v) (Finset.singleton_subset_iff.mpr hvB)
            (Finset.disjoint_singleton_left.mpr (by simpa using hvΩ))
          have hne_nbr : (simpleNbrs T_cap B_cap {v}).Nonempty := Finset.card_pos.mp (by omega)
          obtain ⟨w, hw⟩ := hne_nbr
          simp only [simpleNbrs, Finset.mem_filter, Finset.mem_singleton] at hw
          obtain ⟨hwB, _, u, rfl, hadj⟩ := hw
          have hw_not_C' : w ∉ C' := by
            intro hwC'
            obtain ⟨r, hr, rfl⟩ := List.mem_iff_getElem.mp hwC'
            rcases (hC'_nbrs ⟨r, by omega⟩ u hvB).mp hadj.symm with h | h | h | h
            · exact hvC (h ▸ List.getElem_mem _)
            · exact hvC (h ▸ List.getElem_mem _)
            · exact hv_not_C' (h ▸ List.getElem_mem _)
            · exact hv_not_C' (h ▸ List.getElem_mem _)
          obtain ⟨z, hz1, hz2, _, _⟩ := D_cap.extEdge u w hadj
          have hkz : keep z := ⟨fun c hc h => hv_not_C' (Option.some.inj (hz1.symm.trans h) ▸ hc),
            fun c hc h => hw_not_C' (Option.some.inj (hz2.symm.trans h) ▸ hc)⟩
          exact ⟨e₁ ⟨z, hkz⟩, (hlab₁ ⟨z, hkz⟩).trans hz1⟩
  have hM₂_all : ∀ z : Fin M₂.F, ∃ v ∈ V_ext, M₂.lab z = some v := by
    intro z
    obtain ⟨v, hv⟩ := hall₂ (fun w => let ⟨u, _, hlu⟩ := hM₁_all w; ⟨u, hlu⟩) z
    exact ⟨v, (hM₂_isNode v).mp ⟨z, hv⟩, hv⟩
  -- Helper: map any flag `z` of `M₂` off `f_out2` and `fi` back to an old non-boundary cycle flag
  -- of `D_cap`!
  have hnonRim_back : ∀ z : Fin M₂.F,
      (∀ i : Fin Ω.length, ¬ M₂.SameEdge z (M₂.faceStep^[i.1] f_out2)) →
      (∀ j : Fin m, ¬ M₂.SameEdge z (M₂.faceStep^[j.1] fi)) →
      ∃ x : {x : Fin D_cap.map.F // keep x},
        M₂.SameEdge z (emb₂ (e₁ x)) ∧
        (∀ i : Fin Ω.length, ¬ D_cap.map.SameEdge x.1 (D_cap.map.faceStep^[i.1] D_cap.f_out)) := by
    intro z hz_no hz_ni
    obtain ⟨w, hzw⟩ := hfi_cov z hz_ni
    let x := e₁.symm w
    have hwx : w = e₁ x := (e₁.apply_symm_apply w).symm
    refine ⟨x, hwx ▸ hzw, fun i hse => ?_⟩
    have hse_M₁ : M₁.SameEdge w (M₁.faceStep^[i.1] f_out1) := by
      have h1 := hfout1_iter i.1
      have h2 := (hse₁ x (e₁.symm (M₁.faceStep^[i.1] f_out1))).mpr (by rw [h1]; exact hse)
      rwa [← hwx, Equiv.apply_symm_apply] at h2
    have hse_M₂ : M₂.SameEdge z (M₂.faceStep^[i.1] f_out2) := by
      rw [hfout2_iter i.1]; exact hzw.trans ((hse₂ _ _).mpr hse_M₁)
    exact hz_no i hse_M₂
  have hse_ends : ∀ (z w : Fin M₂.F) (u v : ℕ),
      M₂.SameEdge z w → M₂.lab w = some u → M₂.lab (M₂.t0 w) = some v →
      (M₂.lab z = some u ∧ M₂.lab (M₂.t0 z) = some v) ∨
      (M₂.lab z = some v ∧ M₂.lab (M₂.t0 z) = some u) := by
    intro z w u v hse hu hv
    rcases (M₂.sameEdge_iff hM₂v.1).mp hse.symm with rfl | rfl | rfl | rfl
    · exact Or.inl ⟨hu, hv⟩
    · exact Or.inr ⟨hv, by rw [hM₂v.1.t0_t0]; exact hu⟩
    · exact Or.inl ⟨(hM₂v.2.1 w).2.trans hu, by rw [hM₂v.1.t0_t2]; exact (hM₂v.2.1 _).2.trans hv⟩
    · exact Or.inr ⟨by rw [hM₂v.1.t0_t2]; exact (hM₂v.2.1 _).2.trans hv,
        by rw [hM₂v.1.t0_t0]; exact (hM₂v.2.1 w).2.trans hu⟩
  refine ⟨{
    map := M₂
    isValid := hM₂v
    eulerChar := hM₂χ.trans hM₁χ
    all_labeled := hM₂_all
    isNode_iff := hM₂_isNode
    f_out := f_out2
    hΩ_len := D_cap.hΩ_len
    hΩ_nd := D_cap.hΩ_nd
    hΩ_sub := hΩ_mem_Vext
    f_out_len := hfout2_fl
    f_out_lab := hfout2_lab
    f_in := some fi
    f_in_none := fun h => by cases h
    f_in_some := fun cList hC => by
      have hc : cList = C := Option.some.inj hC.symm
      subst hc
      exact ⟨fi, rfl, hC_len, hC_nd, hC_mem_Vext, fun h => hfout2_ne_fi h.symm, hfi_fl, hfi_lab,
        fun i j hse => hfi_fresh j (M₁.faceStep^[i.1] f_out1) (hfout2_iter i.1 ▸ hse.symm)⟩
    extEdge := fun u v ⟨hu, hv, hadj⟩ => by
      obtain ⟨z, hz1, hz2, hz_no, _⟩ := D_cap.extEdge u v hadj
      have hu' : u ∉ C' := fun h => (Finset.mem_sdiff.mp hu).2 (List.mem_toFinset.mpr h)
      have hv' : v ∉ C' := fun h => (Finset.mem_sdiff.mp hv).2 (List.mem_toFinset.mpr h)
      have hkz : keep z := ⟨fun c hc h => hu' (Option.some.inj (hz1.symm.trans h) ▸ hc),
        fun c hc h => hv' (Option.some.inj (hz2.symm.trans h) ▸ hc)⟩
      let w := emb₂ (e₁ ⟨z, hkz⟩)
      refine ⟨w, (hlab₂ _).trans ((hlab₁ _).trans hz1), ?_, ?_, ?_⟩
      · rw [ht0₂, hlab₂]
        have ht0_e := ht0₁ ⟨z, hkz⟩
        have h1 := hlab₁ (e₁.symm (M₁.t0 (e₁ ⟨z, hkz⟩)))
        rw [Equiv.apply_symm_apply, ht0_e] at h1
        exact h1.trans hz2
      · intro i hse
        rw [hfout2_iter i.1] at hse
        have hse_M₁ := (hse₂ _ _).mp hse
        have h1 := hfout1_iter i.1
        have hse_D := (hse₁ ⟨z, hkz⟩ (e₁.symm (M₁.faceStep^[i.1] f_out1))).mp (by rwa [Equiv.apply_symm_apply])
        rw [h1] at hse_D
        exact hz_no i hse_D
      · intro cList fi' hC hfi' j hse
        have hc : cList = C := Option.some.inj hC.symm; subst hc
        have hfeq : fi' = fi := Option.some.inj hfi'.symm; subst hfeq
        exact hfi_fresh j (e₁ ⟨z, hkz⟩) hse.symm
    nonRim_simple := fun z hz_no hz_ni => by
      obtain ⟨x, hzx, hx_no⟩ := hnonRim_back z hz_no (fun j => hz_ni C fi rfl rfl j)
      obtain ⟨u, v, hu, hv, hadj⟩ := D_cap.nonRim_simple x.1 hx_no (fun _ _ h => by cases h)
      have huV : u ∈ V_ext := by
        obtain ⟨u', hu'B, hlu'⟩ := D_cap.all_labeled x.1
        have heq := Option.some.inj (hu.symm.trans hlu')
        exact Finset.mem_sdiff.mpr ⟨heq ▸ hu'B, fun h => x.2.1 u (List.mem_toFinset.mp h) hu⟩
      have hvV : v ∈ V_ext := by
        obtain ⟨v', hv'B, hlv'⟩ := D_cap.all_labeled (D_cap.map.t0 x.1)
        have heq := Option.some.inj (hv.symm.trans hlv')
        exact Finset.mem_sdiff.mpr ⟨heq ▸ hv'B, fun h => x.2.2 v (List.mem_toFinset.mp h) hv⟩
      have hw_u : M₂.lab (emb₂ (e₁ x)) = some u := (hlab₂ _).trans ((hlab₁ x).trans hu)
      have hw_v : M₂.lab (M₂.t0 (emb₂ (e₁ x))) = some v := by
        rw [ht0₂, hlab₂]
        have h1 := hlab₁ (e₁.symm (M₁.t0 (e₁ x)))
        rw [Equiv.apply_symm_apply, ht0₁ x] at h1
        exact h1.trans hv
      rcases hse_ends z (emb₂ (e₁ x)) u v hzx hw_u hw_v with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact ⟨u, v, h1, h2, huV, hvV, hadj⟩
      · exact ⟨v, u, h1, h2, hvV, huV, hadj.symm⟩
    nonRim_unique := fun z₁ z₂ hz1_no hz1_ni hz2_no hz2_ni u v h1u h1v h2uv => by
      obtain ⟨x₁, hzx₁, hx1_no⟩ := hnonRim_back z₁ hz1_no (fun j => hz1_ni C fi rfl rfl j)
      obtain ⟨x₂, hzx₂, hx2_no⟩ := hnonRim_back z₂ hz2_no (fun j => hz2_ni C fi rfl rfl j)
      have hlab_x : ∀ (x : {x : Fin D_cap.map.F // keep x}) (z : Fin M₂.F) (a b : ℕ),
          M₂.SameEdge z (emb₂ (e₁ x)) → M₂.lab z = some a → M₂.lab (M₂.t0 z) = some b →
          (D_cap.map.lab x.1 = some a ∧ D_cap.map.lab (D_cap.map.t0 x.1) = some b) ∨
          (D_cap.map.lab x.1 = some b ∧ D_cap.map.lab (D_cap.map.t0 x.1) = some a) := by
        intro x z a b hse ha hb
        rcases hse_ends (emb₂ (e₁ x)) z a b hse.symm ha hb with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · have hx1 : D_cap.map.lab x.1 = some a := ((hlab₂ _).trans (hlab₁ x)).symm.trans h1
          have hx2 : D_cap.map.lab (D_cap.map.t0 x.1) = some b := by
            rw [ht0₂, hlab₂] at h2
            have h := hlab₁ (e₁.symm (M₁.t0 (e₁ x)))
            rw [Equiv.apply_symm_apply, ht0₁ x] at h
            exact h.symm.trans h2
          exact Or.inl ⟨hx1, hx2⟩
        · have hx1 : D_cap.map.lab x.1 = some b := ((hlab₂ _).trans (hlab₁ x)).symm.trans h1
          have hx2 : D_cap.map.lab (D_cap.map.t0 x.1) = some a := by
            rw [ht0₂, hlab₂] at h2
            have h := hlab₁ (e₁.symm (M₁.t0 (e₁ x)))
            rw [Equiv.apply_symm_apply, ht0₁ x] at h
            exact h.symm.trans h2
          exact Or.inr ⟨hx1, hx2⟩
      have hx1_uv := hlab_x x₁ z₁ u v hzx₁ h1u h1v
      have hx2_uv : (D_cap.map.lab x₂.1 = some u ∧ D_cap.map.lab (D_cap.map.t0 x₂.1) = some v) ∨
          (D_cap.map.lab x₂.1 = some v ∧ D_cap.map.lab (D_cap.map.t0 x₂.1) = some u) := by
        rcases h2uv with ⟨h2u, h2v⟩ | ⟨h2v, h2u⟩
        · exact hlab_x x₂ z₂ u v hzx₂ h2u h2v
        · exact (hlab_x x₂ z₂ v u hzx₂ h2v h2u).symm
      have hse_D : D_cap.map.SameEdge x₁.1 x₂.1 := by
        rcases hx1_uv with ⟨h1a, h1b⟩ | ⟨h1a, h1b⟩
        · exact D_cap.nonRim_unique x₁.1 x₂.1 hx1_no (fun _ _ h => by cases h)
            hx2_no (fun _ _ h => by cases h) u v h1a h1b hx2_uv
        · exact D_cap.nonRim_unique x₁.1 x₂.1 hx1_no (fun _ _ h => by cases h)
            hx2_no (fun _ _ h => by cases h) v u h1a h1b hx2_uv.symm
      exact hzx₁.trans (((hse₂ _ _).mpr ((hse₁ x₁ x₂).mpr hse_D)).trans hzx₂.symm)
    hV_sub := Finset.sdiff_subset
    hH_ext := fun u hu v hv hadj => Or.inl ⟨hu, hv, hadj⟩
    hH_vortex_sep := fun u hu v hvB hv_not hadj => by
      have hvC' : v ∈ C' := List.mem_toFinset.mp (by
        by_contra h; exact hv_not (Finset.mem_sdiff.mpr ⟨hvB, h⟩))
      obtain ⟨r, hr, rfl⟩ := List.mem_iff_getElem.mp hvC'
      have huB : u ∈ B_cap := (Finset.mem_sdiff.mp hu).1
      have hu_not_C' : u ∉ C' := fun h => (Finset.mem_sdiff.mp hu).2 (List.mem_toFinset.mpr h)
      rcases (hC'_nbrs ⟨r, by omega⟩ u huB).mp hadj.symm with h | h | h | h
      · exact ⟨C, rfl, h ▸ List.getElem_mem _⟩
      · exact ⟨C, rfl, h ▸ List.getElem_mem _⟩
      · exact absurd (h ▸ List.getElem_mem _) hu_not_C'
      · exact absurd (h ▸ List.getElem_mem _) hu_not_C'
  }⟩

end

end MinorDecomp
