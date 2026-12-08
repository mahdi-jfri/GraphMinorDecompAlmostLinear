module

public import MinorDecomp.Drivers.SmallSocietyChecker
import MinorDecomp.Maps.Basic
import Mathlib.Data.Finset.Max
import WordRAM.Sep.Tactic
import MinorDecomp.Wram.FastArithHook

/-!
# Testing two-table flag orbits

Two involutions generate the orbits used for vertices, edges and faces.
Alternating the two steps from each of two starting flags visits the
entire orbit within the flag count.
-/

@[expose] public section

namespace MinorDecomp

open WordRAM WordRAM.Sep

/-- Scan the two alternating walks that cover the orbit of `start`. -/
wram_def checkedFlagOrbit (a, b, n, start, target) {
  x := start
  y := mem[a + start]
  for k in 0 .. n {
    if x == target { return 1 }
    if y == target { return 1 }
    x := mem[a + x]
    x := mem[b + x]
    y := mem[a + y]
    y := mem[b + y]
  }
  return 0
}

/-- The involutions are supplied as flag arrays. Their orbit is the equivalence
closure of the two allowed steps, as in Section 4. -/
def checkedFlagOrbitSpec (w : ℕ) :
    Spec (Σ n : ℕ, (Fin n → Fin n) × (Fin n → Fin n) × Fin n × Fin n) where
  pre := fun ⟨n, A, B, s, t⟩ args => ⨆ (a : ℕ) (b : ℕ),
    ⌜args = [a, b, n, s.val, t.val] ∧ a + n < 2 ^ w ∧ b + n < 2 ^ w ∧
      1 < 2 ^ w ∧ Function.Involutive A ∧ Function.Involutive B⌝ *
    Assn.list a (List.ofFn fun i => (A i).val) *
    Assn.list b (List.ofFn fun i => (B i).val) * $ ((95 * n + 40 : ℕ) : ℤ)
  post := fun ⟨n, A, B, s, t⟩ args r => ⨆ (a : ℕ) (b : ℕ),
    ⌜args = [a, b, n, s.val, t.val] ∧ r ≤ 1 ∧
      (r = 1 ↔ Relation.EqvGen (fun x y => y = A x ∨ y = B x) s t)⌝ *
    Assn.list a (List.ofFn fun i => (A i).val) * Assn.list b (List.ofFn fun i => (B i).val)

private theorem exists_iterate_lt_iff {n : ℕ} {A B : Fin n → Fin n}
    (hA : Function.Involutive A) (hB : Function.Involutive B) (s t : Fin n) :
    (∃ k, (B ∘ A)^[k] s = t) ↔ ∃ k < n, (B ∘ A)^[k] s = t := by
  constructor
  · rintro ⟨k, hk⟩
    let period := Function.minimalPeriod (B ∘ A) s
    have hper : 0 < period := DihedralPair.minimalPeriod_pos hA hB s
    have hn : period ≤ n := by
      have h := Nat.card_le_card_of_injective
        (Subtype.val : {y : Fin n // ∃ k, (B ∘ A)^[k] s = y} → Fin n)
        Subtype.val_injective
      rwa [DihedralPair.card_orbit_eq_minimalPeriod hA hB, Nat.card_fin] at h
    exact ⟨k % period, lt_of_lt_of_le (Nat.mod_lt _ hper) hn,
      Function.iterate_mod_minimalPeriod_eq.trans hk⟩
  · rintro ⟨k, _, hk⟩
    exact ⟨k, hk⟩

/-- The scan tests the two-table flag orbit while preserving both arrays. -/
theorem checkedFlagOrbit_meets {w : ℕ} {p : Program} {f : ℕ}
    (hp : p.procs[f]? = some checkedFlagOrbit) :
    Meets w p f (checkedFlagOrbitSpec w) := by
  sep_enter ⟨n, A, B, s, t⟩ with ha hb hw hA hB
  let as := List.ofFn fun i => (A i).val
  let bs := List.ofFn fun i => (B i).val
  let next := B ∘ A
  have hla : (List.ofFn fun i => (A i).val).length = n := List.length_ofFn
  have hlb : (List.ofFn fun i => (B i).val).length = n := List.length_ofFn
  have hass : as.length = n := hla
  have hbss : bs.length = n := hlb
  have getA (i : Fin n) : as[i.val]'(by rw [hla]; exact i.isLt) = (A i).val := by simp [as]
  have getB (i : Fin n) : bs[i.val]'(by rw [hlb]; exact i.isLt) = (B i).val := by simp [bs]
  have hs := s.isLt
  sep_step
  sep_step
  sep_for (fun k =>
    ⟨[a, b, n, s.val, t.val, (next^[k] s).val, (next^[k] (A s)).val, k],
      k ≤ n ∧ (∀ j < k, next^[j] s ≠ t ∧ next^[j] (A s) ≠ t),
      75 * (n - k) + 5, [Assn.list a as, Assn.list b bs]⟩)
  · sep_step
    · sep_run
      exact ⟨fun _ => (DihedralPair.eqvGen_iff_orbits hA hB _ _).mpr
        (Or.inl ⟨k, Fin.ext hcond⟩), fun _ => rfl⟩
    · sep_step
      sep_step
      · sep_run
        exact ⟨fun _ => (DihedralPair.eqvGen_iff_orbits hA hB _ _).mpr
          (Or.inr ⟨k, Fin.ext hcond_1⟩), fun _ => rfl⟩
      · sep_step
        have hx := (next^[k] s).isLt
        have hy := (next^[k] (A s)).isLt
        have hax := (A (next^[k] s)).isLt
        have hay := (A (next^[k] (A s))).isLt
        sep_step
        simp only [getA] at hx_1
        subst hx_1
        sep_step
        simp only [getB] at hx_1
        subst hx_1
        sep_step
        simp only [getA] at hy_1
        subst y_1
        sep_run
        · simp only [Function.iterate_succ_apply', next, Function.comp_apply]
        · rw [getB (A (next^[k] (A s)))]
          simp only [Function.iterate_succ_apply', next, Function.comp_apply]
        · intro j hj
          rcases Nat.lt_or_eq_of_le (show j ≤ k by wr_omega) with hlt | rfl
          · exact hinv_1 j hlt
          · exact ⟨fun h => hcond (congrArg Fin.val h),
              fun h => hcond_1 (congrArg Fin.val h)⟩
  · sep_run
    refine ⟨fun he => by wr_omega, fun he => False.elim ?_⟩
    rw [DihedralPair.eqvGen_iff_orbits hA hB, exists_iterate_lt_iff hA hB,
      exists_iterate_lt_iff hA hB] at he
    rcases he with ⟨k, hk, he⟩ | ⟨k, hk, he⟩
    · exact (hinv_1 k (by wr_omega)).1 he
    · exact (hinv_1 k (by wr_omega)).2 he

/-- The canonical representative of a flag orbit is its least flag. -/
def IsLeastOrbitFlag {n : ℕ} (A B : Fin n → Fin n) (s t : Fin n) : Prop :=
  Relation.EqvGen (fun x y => y = A x ∨ y = B x) s t ∧
    ∀ j : Fin n, j < t → ¬ Relation.EqvGen (fun x y => y = A x ∨ y = B x) s j

/-- Find the first flag smaller than `s` in its orbit, or return `s`. -/
wram_def checkedLeastOrbitFlag (orbit : ℕ) (a, b, n, s) {
  for j in 0 .. s {
    hit := orbit(a, b, n, s, j)
    if hit == 1 { return j }
  }
  return s
}

/-- The orbit representative routine returns exactly the smallest equivalent flag. -/
def checkedLeastOrbitFlagSpec (w : ℕ) :
    Spec (Σ n : ℕ, (Fin n → Fin n) × (Fin n → Fin n) × Fin n) where
  pre := fun ⟨n, A, B, s⟩ args => ⨆ (a : ℕ) (b : ℕ),
    ⌜args = [a, b, n, s.val] ∧ a + n < 2 ^ w ∧ b + n < 2 ^ w ∧
      1 < 2 ^ w ∧ Function.Involutive A ∧ Function.Involutive B⌝ *
    Assn.list a (List.ofFn fun i => (A i).val) *
    Assn.list b (List.ofFn fun i => (B i).val) * $ (((95 * n + 130) * s.val + 35 : ℕ) : ℤ)
  post := fun ⟨n, A, B, s⟩ args r => ⨆ (a : ℕ) (b : ℕ),
    ⌜args = [a, b, n, s.val] ∧ ∃ t : Fin n, r = t.val ∧ IsLeastOrbitFlag A B s t⌝ *
    Assn.list a (List.ofFn fun i => (A i).val) * Assn.list b (List.ofFn fun i => (B i).val)

/-- The ordered scan returns a member and excludes all smaller flags. -/
theorem checkedLeastOrbitFlag_meets {w : ℕ} {p : Program} {f orbit : ℕ}
    (hp : p.procs[f]? = some (checkedLeastOrbitFlag orbit))
    (hOrbit : Meets w p orbit (checkedFlagOrbitSpec w)) :
    Meets w p f (checkedLeastOrbitFlagSpec w) := by
  sep_enter ⟨n, A, B, s⟩ with ha hb hw hA hB
  let as := List.ofFn fun i => (A i).val
  let bs := List.ofFn fun i => (B i).val
  have hs := s.isLt
  sep_for (fun j (oldHit : ℕ) =>
    ⟨[a, b, n, s.val, j, oldHit], j ≤ s.val ∧
      (∀ t : Fin n, t.val < j → ¬ Relation.EqvGen (fun x y => y = A x ∨ y = B x) s t),
      (95 * n + 110) * (s.val - j) + 5, [Assn.list a as, Assn.list b bs]⟩) with oldHit
  · let t : Fin n := ⟨j, by wr_omega⟩
    sep_step from (⟨n, A, B, s, t⟩ : Σ m : ℕ,
      (Fin m → Fin m) × (Fin m → Fin m) × Fin m × Fin m) with hbit hsame
    sep_step
    · sep_run
      · have hd : (1 : ℤ) ≤ (s.val : ℤ) - j := by wr_omega
        have hm := mul_le_mul_of_nonneg_left hd (show (0 : ℤ) ≤ 95 * n + 110 by positivity)
        push_cast
        wr_linarith only [hm]
      exact ⟨t, rfl, hsame.mp hcond, fun u hu => hinv_1 u hu⟩
    · sep_run
      intro u hu huEq
      rcases Nat.lt_or_eq_of_le (show u.val ≤ j by wr_omega) with hlt | hEq
      · exact hinv_1 u hlt huEq
      · have he : u = t := Fin.ext hEq
        exact hcond (hsame.mpr (he ▸ huEq))
  · sep_run
    exact ⟨s, rfl, Relation.EqvGen.refl _, fun u hu => hinv_1 u (by exact hu)⟩

private theorem leastOrbitFlag_eq_self_iff {n : ℕ} {A B : Fin n → Fin n}
    {s t : Fin n} (h : IsLeastOrbitFlag A B s t) : t = s ↔ IsLeastOrbitFlag A B s s := by
  constructor
  · rintro rfl
    exact h
  · intro hs
    rcases lt_trichotomy t s with hlt | he | hgt
    · exact False.elim (hs.2 t hlt h.1)
    · exact he
    · exact False.elim (h.2 s hgt (Relation.EqvGen.refl _))

private noncomputable def orbitRepsBefore {n : ℕ} (A B : Fin n → Fin n) (i : ℕ) :
    Finset (Fin n) := by
  classical
  exact Finset.univ.filter fun t => t.val < i ∧ IsLeastOrbitFlag A B t t

private theorem orbitRepsBefore_card_succ {n : ℕ} (A B : Fin n → Fin n) (i : Fin n) :
    (orbitRepsBefore A B (i.val + 1)).card = (orbitRepsBefore A B i.val).card +
      (@ite ℕ (IsLeastOrbitFlag A B i i) (Classical.propDecidable _) 1 0) := by
  classical
  have hnot : i ∉ orbitRepsBefore A B i.val := by simp [orbitRepsBefore]
  by_cases hi : IsLeastOrbitFlag A B i i
  · have h : orbitRepsBefore A B (i.val + 1) = insert i (orbitRepsBefore A B i.val) := by
      ext j
      simp only [orbitRepsBefore, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_insert]
      constructor
      · intro hj
        rcases Nat.lt_or_eq_of_le (show j.val ≤ i.val by wr_omega) with hlt | he
        · exact Or.inr ⟨hlt, hj.2⟩
        · exact Or.inl (Fin.ext he)
      · rintro (rfl | ⟨hj, h⟩)
        · exact ⟨Nat.lt_succ_self _, hi⟩
        · exact ⟨by wr_omega, h⟩
    simp [hi, h, Finset.card_insert_of_notMem hnot]
  · have h : orbitRepsBefore A B (i.val + 1) = orbitRepsBefore A B i.val := by
      ext j
      simp only [orbitRepsBefore, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · intro hj
        rcases Nat.lt_or_eq_of_le (show j.val ≤ i.val by wr_omega) with hlt | he
        · exact ⟨hlt, hj.2⟩
        · have he' : j = i := Fin.ext he
          exact False.elim (hi (he' ▸ hj.2))
      · exact fun ⟨hj, h⟩ => ⟨by wr_omega, h⟩
    simp [hi, h]

private theorem card_orbitRepsBefore_eq_quot {n : ℕ} (A B : Fin n → Fin n) :
    (orbitRepsBefore A B n).card = Nat.card (Quot (fun x y : Fin n => y = A x ∨ y = B x)) := by
  classical
  let R := fun x y : Fin n => y = A x ∨ y = B x
  let f : orbitRepsBefore A B n → Quot R := fun x => Quot.mk R x.val
  have hinj : Function.Injective f := by
    intro x y he
    obtain hx := (Finset.mem_filter.mp x.property).2.2
    obtain hy := (Finset.mem_filter.mp y.property).2.2
    have hrs : Relation.EqvGen R x.val y.val := Quot.eqvGen_exact he
    apply Subtype.ext
    rcases lt_trichotomy x.val y.val with hlt | heq | hgt
    · exact False.elim (hy.2 _ hlt (Relation.EqvGen.symm _ _ hrs))
    · exact heq
    · exact False.elim (hx.2 _ hgt hrs)
  have hsurj : Function.Surjective f := by
    intro q
    obtain ⟨x, rfl⟩ := Quot.exists_rep q
    let members := Finset.univ.filter fun y : Fin n => Quot.mk R y = Quot.mk R x
    have hx : x ∈ members := by simp [members]
    let z := members.min' ⟨x, hx⟩
    have hz : z ∈ members := Finset.min'_mem _ _
    have he := (Finset.mem_filter.mp hz).2
    have hzLeast : IsLeastOrbitFlag A B z z := by
      refine ⟨Relation.EqvGen.refl _, fun y hlt hy => ?_⟩
      have hym : y ∈ members := Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, (Quot.eqvGen_sound (Relation.EqvGen.symm _ _ hy)).trans he⟩
      exact (not_le_of_gt hlt) (Finset.min'_le _ _ hym)
    exact ⟨⟨z, Finset.mem_filter.mpr ⟨Finset.mem_univ _, z.isLt, hzLeast⟩⟩, he⟩
  exact (Nat.card_eq_fintype_card.trans (Fintype.card_coe _)).symm.trans
    (Nat.card_congr (Equiv.ofBijective f ⟨hinj, hsurj⟩))

/-- Count least orbit representatives to count the vertices, edges or faces. -/
wram_def checkedFlagOrbitCount (least : ℕ) (a, b, n) {
  total := 0
  for i in 0 .. n {
    rep := least(a, b, n, i)
    if rep == i { total := total + 1 }
  }
  return total
}

/-- The count equals the number of equivalence classes of the two flag steps. -/
def checkedFlagOrbitCountSpec (w : ℕ) :
    Spec (Σ n : ℕ, (Fin n → Fin n) × (Fin n → Fin n)) where
  pre := fun ⟨n, A, B⟩ args => ⨆ (a : ℕ) (b : ℕ),
    ⌜args = [a, b, n] ∧ a + n < 2 ^ w ∧ b + n < 2 ^ w ∧ 1 < 2 ^ w ∧
      Function.Involutive A ∧ Function.Involutive B⌝ *
    Assn.list a (List.ofFn fun i => (A i).val) * Assn.list b (List.ofFn fun i => (B i).val) *
    $ ((((95 * n + 130) * n + 180) * n + 40 : ℕ) : ℤ)
  post := fun ⟨n, A, B⟩ args r => ⨆ (a : ℕ) (b : ℕ),
    ⌜args = [a, b, n] ∧ r = Nat.card (Quot (fun x y : Fin n => y = A x ∨ y = B x))⌝ *
    Assn.list a (List.ofFn fun i => (A i).val) * Assn.list b (List.ofFn fun i => (B i).val)

/-- The loop counts each class once using its least element. -/
theorem checkedFlagOrbitCount_meets {w : ℕ} {p : Program} {f least : ℕ}
    (hp : p.procs[f]? = some (checkedFlagOrbitCount least))
    (hLeast : Meets w p least (checkedLeastOrbitFlagSpec w)) :
    Meets w p f (checkedFlagOrbitCountSpec w) := by
  sep_enter ⟨n, A, B⟩ with ha hb hw hA hB
  let as := List.ofFn fun i => (A i).val
  let bs := List.ofFn fun i => (B i).val
  sep_step
  sep_for (fun i (r : ℕ × ℕ) =>
    ⟨[a, b, n, r.1, i, r.2], i ≤ n ∧ r.1 = (orbitRepsBefore A B i).card ∧ r.1 ≤ i,
      ((95 * n + 130) * n + 160) * (n - i) + 5,
      [Assn.list a as, Assn.list b bs]⟩) with ⟨total, oldRep⟩
  · let s : Fin n := ⟨i, hhi⟩
    have hCost : (95 * (n : ℤ) + 130) * i ≤ (95 * (n : ℤ) + 130) * n :=
      mul_le_mul_of_nonneg_left (by wr_omega) (by positivity)
    sep_step from (⟨n, A, B, s⟩ : Σ m : ℕ,
      (Fin m → Fin m) × (Fin m → Fin m) × Fin m) with hRep
    · obtain ⟨t, ht, hmin⟩ := hRep
      have hcard := orbitRepsBefore_card_succ A B s
      sep_step
      · have he : t = s := Fin.ext (ht.symm.trans hcond)
        have hSelf := (leastOrbitFlag_eq_self_iff hmin).mp he
        simp only [hSelf, ↓reduceIte] at hcard
        change (orbitRepsBefore A B (i + 1)).card = (orbitRepsBefore A B i).card + 1 at hcard
        sep_run
        all_goals first | wr_omega | (push_cast; dsimp only [s]; wr_nlinarith only [hCost])
      · have he : t ≠ s := fun he => hcond (ht.trans (congrArg Fin.val he))
        have hSelf : ¬ IsLeastOrbitFlag A B s s :=
          fun h => he ((leastOrbitFlag_eq_self_iff hmin).mpr h)
        simp only [hSelf, ↓reduceIte, Nat.add_zero] at hcard
        change (orbitRepsBefore A B (i + 1)).card = (orbitRepsBefore A B i).card at hcard
        sep_run
        all_goals first | wr_omega | (push_cast; dsimp only [s]; wr_nlinarith only [hCost])
  · sep_run
    rw [← card_orbitRepsBefore_eq_quot]
    wr_omega
  · simp [orbitRepsBefore]

/-- Count vertices, edges and faces and test whether the Euler characteristic is two. -/
wram_def checkedSphereEuler (count : ℕ) (t0, t1, t2, n) {
  verts := count(t1, t2, n)
  edges := count(t0, t2, n)
  faces := count(t0, t1, n)
  if verts + faces == edges + 2 { return 1 } else { return 0 }
}

/-- The Euler test is the characteristic condition in the definition of a rendition. -/
def checkedSphereEulerSpec (w : ℕ) : Spec Map where
  pre := fun M args => ⨆ (a : ℕ) (b : ℕ) (c : ℕ),
    ⌜args = [a, b, c, M.F] ∧ a + M.F < 2 ^ w ∧ b + M.F < 2 ^ w ∧ c + M.F < 2 ^ w ∧
      M.F + M.F + 2 < 2 ^ w ∧ Function.Involutive M.t0 ∧ Function.Involutive M.t1 ∧
      Function.Involutive M.t2⌝ *
    Assn.list a (List.ofFn fun i => (M.t0 i).val) *
    Assn.list b (List.ofFn fun i => (M.t1 i).val) *
    Assn.list c (List.ofFn fun i => (M.t2 i).val) *
    $ ((3 * (((95 * M.F + 130) * M.F + 180) * M.F + 40) + 100 : ℕ) : ℤ)
  post := fun M args r => ⨆ (a : ℕ) (b : ℕ) (c : ℕ),
    ⌜args = [a, b, c, M.F] ∧ r ≤ 1 ∧ (r = 1 ↔ M.eulerChar = 2)⌝ *
    Assn.list a (List.ofFn fun i => (M.t0 i).val) *
    Assn.list b (List.ofFn fun i => (M.t1 i).val) *
    Assn.list c (List.ofFn fun i => (M.t2 i).val)

private theorem card_flagQuot_le {n : ℕ} (r : Fin n → Fin n → Prop) :
    Nat.card (Quot r) ≤ n := by
  simpa only [Nat.card_fin] using
    Nat.card_le_card_of_surjective (Quot.mk r) Quot.exists_rep

/-- Testing the three computed class counts decides the Euler condition. -/
theorem checkedSphereEuler_meets {w : ℕ} {p : Program} {f count : ℕ}
    (hp : p.procs[f]? = some (checkedSphereEuler count))
    (hCount : Meets w p count (checkedFlagOrbitCountSpec w)) :
    Meets w p f (checkedSphereEulerSpec w) := by
  sep_enter M with ha hb hc hfit h0 h1 h2
  sep_step from (⟨M.F, M.t1, M.t2⟩ : Σ n : ℕ, (Fin n → Fin n) × (Fin n → Fin n)) with hv
  sep_step from (⟨M.F, M.t0, M.t2⟩ : Σ n : ℕ, (Fin n → Fin n) × (Fin n → Fin n)) with he
  sep_step from (⟨M.F, M.t0, M.t1⟩ : Σ n : ℕ, (Fin n → Fin n) × (Fin n → Fin n)) with hf
  change verts = Nat.card (Quot M.vStep) at hv
  change edges = Nat.card (Quot M.eStep) at he
  change faces = Nat.card (Quot M.fStep) at hf
  have hverts := card_flagQuot_le M.vStep
  have hedges := card_flagQuot_le M.eStep
  have hfaces := card_flagQuot_le M.fStep
  have heuler : M.eulerChar = 2 ↔ verts + faces = edges + 2 := by
    unfold Map.eulerChar
    wr_omega
  sep_run

end MinorDecomp
