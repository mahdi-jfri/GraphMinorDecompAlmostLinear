module

public import MinorDecomp.Crooked.GridArms
public import MinorDecomp.Crooked.Crop
import MinorDecomp.Wram.FastArithHook

/-!
# Crooked-Split Checker, Cap/Visit Restricting, and Lemma 12.1

This file proves the mathematical facts behind **Lemma 12.1 (Select paths in the original society)**
(`lem:r5s-selector`, Section 12) of M. Hajiaghayi and M. JafariRaviz, *Graph
Minor Decomposition in Almost-Linear Time* (version of November 27, 2026), and provides the exact
pure-functional specifications that the Word-RAM modules `CheckAlgo`, `SegAlgo`, `CropLoopAlgo`,
and `MainAlgo` implement:

* `insertionSort`, `isCrookedSplitAt`, `findCrookedSplitIdx`: the `O(u^2)` endpoint-order
  crookedness test (`findCrookedSplitIdx idxPairs < idxPairs.length ↔ IsCrookedPairing Ω pairs`).
* `isCrookedPairing_crop_same_gap`: two fresh society vertex positions in the same gap among the
  current ends give equivalent single-restriction crookedness tests.
* `isCrookedPairing_four_extremes`: keeping all pairs touching the four block extremes and padding
  to `q` preserves crookedness.
* `betweenPos`, `crossesPos`, `isCrookedPairing_crossing_half`: when a single remaining internal
  visit fails both single restrictions at `u = 2 * q - 2`, one half is crossed by at least `q - 1`
  other chords, yielding a crooked pairing of order `q`.
* Flat-segment slice state machine (`flattenChains`, `capAtPos`, `cropCapAt`, `cropCapsAll`,
  `cropVisitsStep`, `cropVisitsAll`, `finalizeSlices`) proving exact equivalence with the Word-RAM
  flat-slice loop.
-/

namespace MinorDecomp

/-! ## Section 1: Insertion sort and the `O(u^2)` crooked-split checker -/

/-- Insert `x` into a sorted list `l` of natural numbers. -/
@[expose] public def insertSorted (x : ℕ) : List ℕ → List ℕ
  | [] => [x]
  | a :: as => if x ≤ a then x :: a :: as else a :: insertSorted x as

/-- Insertion sort on `List ℕ`, matching the `O(u^2)` in-place sort in Word-RAM. -/
@[expose] public def insertionSort : List ℕ → List ℕ
  | [] => []
  | a :: as => insertSorted a (insertionSort as)

public theorem insertSorted_perm (x : ℕ) (l : List ℕ) :
    (insertSorted x l).Perm (x :: l) := by
  induction l with
  | nil => simp [insertSorted]
  | cons a as ih =>
    simp only [insertSorted]
    split_ifs
    · exact List.Perm.refl _
    · exact (ih.cons a).trans (List.Perm.swap x a as)

public theorem insertionSort_perm (l : List ℕ) : (insertionSort l).Perm l := by
  induction l with
  | nil => exact List.Perm.refl _
  | cons a as ih =>
    exact (insertSorted_perm a (insertionSort as)).trans (ih.cons a)

public theorem insertSorted_sorted (x : ℕ) {l : List ℕ} (hl : l.Pairwise (· ≤ ·)) :
    (insertSorted x l).Pairwise (· ≤ ·) := by
  induction l with
  | nil => simp [insertSorted]
  | cons a as ih =>
    simp only [insertSorted]
    split_ifs with hle
    · rw [List.pairwise_cons] at hl ⊢
      refine ⟨fun y hy => ?_, List.pairwise_cons.mpr hl⟩
      rcases List.mem_cons.mp hy with rfl | hy'
      · exact hle
      · exact le_trans hle (hl.1 y hy')
    · rw [List.pairwise_cons] at hl ⊢
      refine ⟨fun y hy => ?_, ih hl.2⟩
      have hy' := (insertSorted_perm x as).subset hy
      rcases List.mem_cons.mp hy' with rfl | hy''
      · wr_omega
      · exact hl.1 y hy''

public theorem insertionSort_sorted (l : List ℕ) : (insertionSort l).Pairwise (· ≤ ·) := by
  induction l with
  | nil => simp [insertionSort]
  | cons a as ih => exact insertSorted_sorted a ih

private theorem pairwise_lt_of_le_nodup {l : List ℕ}
    (hle : l.Pairwise (· ≤ ·)) (hnd : l.Nodup) : l.Pairwise (· < ·) := by
  rw [List.pairwise_iff_getElem]
  intro i j hi hj hij
  have h1 := List.pairwise_iff_getElem.mp hle i j hi hj hij
  have h2 : l[i]'hi ≠ l[j]'hj := fun heq =>
    Nat.ne_of_lt hij ((List.Nodup.getElem_inj_iff hnd).mp heq)
  wr_omega

public theorem insertionSort_nodup_lt {l : List ℕ} (hnd : l.Nodup) :
    (insertionSort l).Pairwise (· < ·) :=
  pairwise_lt_of_le_nodup (insertionSort_sorted l) ((insertionSort_perm l).nodup_iff.mpr hnd)

/-- Check whether rotation split `s < u` on sorted endpoints `E` (of length `2 * u`) certifies
crookedness of `idxPairs`. Boundary A is `{E[s], …, E[s + u - 1]}` (i.e., `[e0, e1]`) and Boundary B
is the complement (with extremes `e2 = E[s + u]` and `e3 = E[(s + 2*u - 1) % (2*u)]`). -/
@[expose] public def isCrookedSplitAt (u : ℕ) (E : List ℕ) (idxPairs : List (ℕ × ℕ)) (s : ℕ) : Bool :=
  let e0 := E.getD s 0
  let e1 := E.getD (s + u - 1) 0
  let e2 := E.getD (s + u) 0
  let e3 := E.getD (if s = 0 then 2 * u - 1 else s - 1) 0
  idxPairs.all fun p =>
    let inA1 := decide (e0 ≤ p.1 ∧ p.1 ≤ e1)
    let inA2 := decide (e0 ≤ p.2 ∧ p.2 ≤ e1)
    (inA1 != inA2) &&
    !((p.1 == e0 && p.2 == e3) || (p.1 == e3 && p.2 == e0)) &&
    !((p.1 == e1 && p.2 == e2) || (p.1 == e2 && p.2 == e1))

@[expose] public def findCrookedSplitIdxGo (u : ℕ) (E : List ℕ) (idxPairs : List (ℕ × ℕ)) (s : ℕ) : ℕ :=
  if s < u then
    if isCrookedSplitAt u E idxPairs s then s else findCrookedSplitIdxGo u E idxPairs (s + 1)
  else u
termination_by u - s

/-- Find the smallest split index `s < idxPairs.length` satisfying `isCrookedSplitAt`, or return
`idxPairs.length` if no split succeeds. -/
@[expose] public def findCrookedSplitIdx (idxPairs : List (ℕ × ℕ)) : ℕ :=
  findCrookedSplitIdxGo idxPairs.length (insertionSort (pairEnds idxPairs)) idxPairs 0

private theorem findCrookedSplitIdx_go_spec (u : ℕ) (E : List ℕ) (idxPairs : List (ℕ × ℕ)) (s : ℕ) :
    (findCrookedSplitIdxGo u E idxPairs s < u ∧
      isCrookedSplitAt u E idxPairs (findCrookedSplitIdxGo u E idxPairs s) = true) ∨
    (findCrookedSplitIdxGo u E idxPairs s = u ∧
      ∀ t, s ≤ t → t < u → isCrookedSplitAt u E idxPairs t = false) := by
  unfold findCrookedSplitIdxGo
  split_ifs with hsu hok
  · exact Or.inl ⟨hsu, hok⟩
  · rcases findCrookedSplitIdx_go_spec u E idxPairs (s + 1) with ⟨hlt, htrue⟩ | ⟨heq, hnone⟩
    · exact Or.inl ⟨hlt, htrue⟩
    · refine Or.inr ⟨heq, fun t ht1 ht2 => ?_⟩
      rcases eq_or_lt_of_le ht1 with rfl | hlt
      · cases h : isCrookedSplitAt u E idxPairs s
        · rfl
        · exact absurd h hok
      · exact hnone t (by wr_omega) ht2
  · exact Or.inr ⟨rfl, fun t ht1 ht2 => by wr_omega⟩
termination_by u - s

public theorem findCrookedSplitIdx_le (idxPairs : List (ℕ × ℕ)) :
    findCrookedSplitIdx idxPairs ≤ idxPairs.length := by
  unfold findCrookedSplitIdx
  rcases findCrookedSplitIdx_go_spec idxPairs.length (insertionSort (pairEnds idxPairs)) idxPairs 0
    with ⟨hlt, _⟩ | ⟨heq, _⟩ <;> wr_omega

public theorem findCrookedSplitIdx_lt_iff_exists (idxPairs : List (ℕ × ℕ)) :
    findCrookedSplitIdx idxPairs < idxPairs.length ↔
      ∃ s < idxPairs.length,
        isCrookedSplitAt idxPairs.length (insertionSort (pairEnds idxPairs)) idxPairs s = true := by
  unfold findCrookedSplitIdx
  rcases findCrookedSplitIdx_go_spec idxPairs.length (insertionSort (pairEnds idxPairs)) idxPairs 0
    with ⟨hlt, hok⟩ | ⟨heq, hnone⟩
  · exact ⟨fun _ => ⟨_, hlt, hok⟩, fun _ => hlt⟩
  · refine ⟨fun h => by wr_omega, fun ⟨s, hs, hok⟩ => ?_⟩
    have := hnone s (Nat.zero_le _) hs
    rw [hok] at this; exact absurd this (by decide)

public theorem findCrookedSplitIdx_valid {idxPairs : List (ℕ × ℕ)}
    (hlt : findCrookedSplitIdx idxPairs < idxPairs.length) :
    isCrookedSplitAt idxPairs.length (insertionSort (pairEnds idxPairs)) idxPairs
      (findCrookedSplitIdx idxPairs) = true := by
  unfold findCrookedSplitIdx at hlt ⊢
  rcases findCrookedSplitIdx_go_spec idxPairs.length (insertionSort (pairEnds idxPairs)) idxPairs 0
    with ⟨_, hok⟩ | ⟨heq, _⟩
  · exact hok
  · wr_omega

/-- Helper: a strictly increasing list of natural numbers `< N` is a sublist of `List.range N`. -/
public theorem sublist_range_of_pairwise_lt {l : List ℕ} {N : ℕ}
    (hpw : l.Pairwise (· < ·)) (hlt : ∀ x ∈ l, x < N) :
    l.Sublist (List.range N) := by
  induction N generalizing l with
  | zero =>
    cases l with
    | nil => exact List.Sublist.slnil
    | cons x _ => exact absurd (hlt x List.mem_cons_self) (Nat.not_lt_zero _)
  | succ N ih =>
    rw [List.range_succ]
    by_cases hmem : N ∈ l
    · obtain ⟨l1, l2, rfl⟩ := List.append_of_mem hmem
      have hl2_nil : l2 = [] := by
        cases l2 with
        | nil => rfl
        | cons y ys =>
          have h1 := (List.pairwise_cons.mp (List.pairwise_append.mp hpw).2.1).1 y List.mem_cons_self
          have h2 := hlt y (by simp)
          wr_omega
      subst hl2_nil
      have hl1_lt : ∀ x ∈ l1, x < N := fun x hx =>
        (List.pairwise_append.mp hpw).2.2 x hx N (by simp)
      have hl1_pw : l1.Pairwise (· < ·) := (List.pairwise_append.mp hpw).1
      exact (ih hl1_pw hl1_lt).append (List.Sublist.refl [N])
    · have hlt' : ∀ x ∈ l, x < N := fun x hx => by
        have := hlt x hx; have : x ≠ N := fun h => hmem (h ▸ hx); wr_omega
      exact (ih hpw hlt').trans (List.sublist_append_left _ _)

/-- Helper: in a strictly increasing list `E`, `E[j]` lies in `[E[s], E[s + u - 1]]` iff
`s ≤ j ≤ s + u - 1`. -/
private theorem mem_range_iff_getElem_between {E : List ℕ} (hE : E.Pairwise (· < ·))
    {s u j : ℕ} (hu : 1 ≤ u) (hsu : s + u ≤ E.length) (hj : j < E.length) :
    (E.getD s 0 ≤ E[j]'hj ∧ E[j]'hj ≤ E.getD (s + u - 1) 0) ↔ (s ≤ j ∧ j < s + u) := by
  rw [List.getD_eq_getElem _ _ (by wr_omega), List.getD_eq_getElem _ _ (by wr_omega)]
  have hmono : ∀ a b, (ha : a < E.length) → (hb : b < E.length) → (E[a]'ha ≤ E[b]'hb ↔ a ≤ b) := by
    intro a b ha hb
    constructor
    · intro hle; by_contra hgt
      have := List.pairwise_iff_getElem.mp hE b a hb ha (by wr_omega)
      wr_omega
    · intro hle
      rcases eq_or_lt_of_le hle with rfl | hlt
      · exact le_rfl
      · exact le_of_lt (List.pairwise_iff_getElem.mp hE a b ha hb hlt)
  rw [hmono s j (by wr_omega) hj, hmono j (s + u - 1) hj (by wr_omega)]
  wr_omega

/-- Helper: mapping society vertex indices `idxPairs` into `Ω` via `Ω.getD · 0`. -/
@[expose] public def mapSitePairs (Ω : List ℕ) (idxPairs : List (ℕ × ℕ)) : List (ℕ × ℕ) :=
  idxPairs.map fun p => (Ω.getD p.1 0, Ω.getD p.2 0)

public theorem pairEnds_mapSitePairs (Ω : List ℕ) (idxPairs : List (ℕ × ℕ)) :
    pairEnds (mapSitePairs Ω idxPairs) = (pairEnds idxPairs).map (fun c => Ω.getD c 0) := by
  induction idxPairs with
  | nil => simp [mapSitePairs, pairEnds]
  | cons p ps ih =>
    simp only [mapSitePairs, pairEnds, List.map_cons, List.flatMap_cons, List.cons_append,
      List.nil_append]
    exact congrArg (Ω.getD p.1 0 :: Ω.getD p.2 0 :: ·) ih

public theorem pairEnds_mapSitePairs_nodup {Ω : List ℕ} (hΩ : Ω.Nodup)
    {idxPairs : List (ℕ × ℕ)} (hnd : (pairEnds idxPairs).Nodup)
    (hlt : ∀ v ∈ pairEnds idxPairs, v < Ω.length) :
    (pairEnds (mapSitePairs Ω idxPairs)).Nodup := by
  rw [pairEnds_mapSitePairs]
  exact List.Nodup.map_on (fun a ha b hb heq => by
    have ha' := hlt a ha; have hb' := hlt b hb
    rw [List.getD_eq_getElem _ _ ha', List.getD_eq_getElem _ _ hb'] at heq
    exact (List.Nodup.getElem_inj_iff hΩ).mp heq) hnd

/-- **Forward direction of the crooked-split characterization:** if `isCrookedSplitAt u E idxPairs s`
holds for `s < u`, then `mapSitePairs Ω idxPairs` is a crooked pairing on `Ω`. -/
public theorem isCrookedPairing_of_isCrookedSplitAt {Ω : List ℕ} (hΩ : Ω.Nodup)
    {idxPairs : List (ℕ × ℕ)} (hu : 2 ≤ idxPairs.length)
    (hnd : (pairEnds idxPairs).Nodup) (hlt : ∀ v ∈ pairEnds idxPairs, v < Ω.length)
    {s : ℕ} (hs : s < idxPairs.length)
    (hok : isCrookedSplitAt idxPairs.length (insertionSort (pairEnds idxPairs)) idxPairs s = true) :
    IsCrookedPairing Ω (mapSitePairs Ω idxPairs) := by
  classical
  wr_set u := idxPairs.length
  wr_set E := insertionSort (pairEnds idxPairs)
  have hE_perm : E.Perm (pairEnds idxPairs) := insertionSort_perm _
  have hE_len : E.length = 2 * u := by rw [hE_perm.length_eq, length_pairEnds]
  have hE_lt : E.Pairwise (· < ·) := insertionSort_nodup_lt hnd
  have hE_nd : E.Nodup := hE_perm.nodup_iff.mpr hnd
  have hE_bnd : ∀ x ∈ E, x < Ω.length := fun x hx => hlt x (hE_perm.subset hx)
  -- Define consecutive ordered boundaries `a, b : Fin u → ℕ` from `E.rotate s`.
  let aIdx : Fin u → ℕ := fun i => E[(s + i.1) % (2 * u)]'(by rw [hE_len]; exact Nat.mod_lt _ (by wr_omega))
  let bIdx : Fin u → ℕ := fun j => E[(s + u + j.1) % (2 * u)]'(by rw [hE_len]; exact Nat.mod_lt _ (by wr_omega))
  let a : Fin u → ℕ := fun i => Ω.getD (aIdx i) 0
  let b : Fin u → ℕ := fun j => Ω.getD (bIdx j) 0
  have hord : CyclicSublist (List.ofFn a ++ List.ofFn b) Ω := by
    have hE_sub : E.Sublist (List.range Ω.length) := sublist_range_of_pairwise_lt hE_lt hE_bnd
    have hrange : (List.range Ω.length).map (fun c => Ω.getD c 0) = Ω := by
      apply List.ext_getElem (by simp)
      intro i hi _; have hi' : i < Ω.length := by simpa using hi
      simp only [List.getElem_map, List.getElem_range]; exact List.getD_eq_getElem _ _ hi'
    have hmapE_sub : (E.map (fun c => Ω.getD c 0)).Sublist Ω := by
      conv_rhs => rw [← hrange]
      exact hE_sub.map _
    have hrot_eq : List.ofFn a ++ List.ofFn b = (E.map (fun c => Ω.getD c 0)).rotate s := by
      apply List.ext_getElem (by simp [hE_len]; wr_omega)
      intro k hk _
      rw [List.getElem_rotate, List.getElem_map]
      simp only [List.length_map, hE_len]
      by_cases hku : k < u
      · rw [List.getElem_append_left (by simp [hku]), List.getElem_ofFn]
        dsimp only [a, aIdx]; congr 2; rw [Nat.add_comm]
      · rw [List.getElem_append_right (by simp; wr_omega), List.getElem_ofFn]
        simp only [List.length_ofFn, b, bIdx]; congr 2; congr 1; wr_omega
    rw [hrot_eq]
    exact (CyclicSublist.of_sublist hmapE_sub).rotate s
  -- Unpack `hok` for every pair in `idxPairs`.
  simp only [isCrookedSplitAt, List.all_eq_true, Bool.and_eq_true, Bool.not_eq_true',
    Bool.or_eq_false_iff, Bool.and_eq_false_iff, bne_iff_ne, beq_eq_false_iff_ne] at hok
  have hE_inA : ∀ v ∈ pairEnds idxPairs,
      (E.getD s 0 ≤ v ∧ v ≤ E.getD (s + u - 1) 0) ↔ ∃ i : Fin u, aIdx i = v := by
    intro v hv
    have hvE : v ∈ E := hE_perm.symm.subset hv
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hvE
    rw [mem_range_iff_getElem_between hE_lt (by wr_omega) (by wr_omega) hj]
    constructor
    · rintro ⟨h1, h2⟩
      refine ⟨⟨j - s, by wr_omega⟩, ?_⟩
      simp only [aIdx, show s + (j - s) = j by wr_omega, Nat.mod_eq_of_lt (show j < 2 * u by wr_omega)]
    · rintro ⟨i, hi⟩
      have hidx : (s + i.1) % (2 * u) = j := (List.Nodup.getElem_inj_iff hE_nd).mp hi
      rw [Nat.mod_eq_of_lt (show s + i.1 < 2 * u by wr_omega)] at hidx
      wr_omega
  have hE_inB : ∀ v ∈ pairEnds idxPairs,
      ¬ (E.getD s 0 ≤ v ∧ v ≤ E.getD (s + u - 1) 0) ↔ ∃ j : Fin u, bIdx j = v := by
    intro v hv
    have hvE : v ∈ E := hE_perm.symm.subset hv
    obtain ⟨idx, hidx, rfl⟩ := List.mem_iff_getElem.mp hvE
    rw [mem_range_iff_getElem_between hE_lt (by wr_omega) (by wr_omega) hidx]
    constructor
    · intro hnot
      by_cases hge : s + u ≤ idx
      · refine ⟨⟨idx - (s + u), by wr_omega⟩, ?_⟩
        simp only [bIdx, show s + u + (idx - (s + u)) = idx by wr_omega,
          Nat.mod_eq_of_lt (show idx < 2 * u by wr_omega)]
      · refine ⟨⟨idx + 2 * u - (s + u), by wr_omega⟩, ?_⟩
        have hadd : s + u + (idx + 2 * u - (s + u)) = idx + 2 * u := by wr_omega
        simp only [bIdx, hadd, Nat.add_mod_right, Nat.mod_eq_of_lt (show idx < 2 * u by wr_omega)]
    · rintro ⟨j, hj⟩
      have hEq : (s + u + j.1) % (2 * u) = idx := (List.Nodup.getElem_inj_iff hE_nd).mp hj
      by_cases hlt' : s + u + j.1 < 2 * u
      · rw [Nat.mod_eq_of_lt hlt'] at hEq; wr_omega
      · have : (s + u + j.1) % (2 * u) = s + u + j.1 - 2 * u := by
          have h1 : s + u + j.1 = (s + u + j.1 - 2 * u) + 2 * u := by wr_omega
          conv_lhs => rw [h1]
          rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by wr_omega)]
        rw [this] at hEq; wr_omega
  -- Construct `IsTwoBankPairing Ω (mapSitePairs Ω idxPairs)` using `IsSegment` from `hord`!
  have htb : IsTwoBankPairing Ω (mapSitePairs Ω idxPairs) := by
    obtain ⟨A, B, hA, hB, hAB_disj, hsubA, hsubB⟩ :=
      CyclicSublist.exists_disjoint_segments hΩ hord
    refine ⟨pairEnds_mapSitePairs_nodup hΩ hnd hlt, A, B, hA, hB, hAB_disj, ?_⟩
    intro q hq
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hq
    have hp1 : p.1 ∈ pairEnds idxPairs := mem_pairEnds_iff.mpr ⟨p, hp, Or.inl rfl⟩
    have hp2 : p.2 ∈ pairEnds idxPairs := mem_pairEnds_iff.mpr ⟨p, hp, Or.inr rfl⟩
    have hsplit := (hok p hp).1.1
    by_cases h1 : E.getD s 0 ≤ p.1 ∧ p.1 ≤ E.getD (s + u - 1) 0
    · have h2 : ¬ (E.getD s 0 ≤ p.2 ∧ p.2 ≤ E.getD (s + u - 1) 0) := by
        intro h2; exact hsplit (by rw [decide_eq_true h1, decide_eq_true h2])
      obtain ⟨i, hi⟩ := (hE_inA p.1 hp1).mp h1
      obtain ⟨j, hj⟩ := (hE_inB p.2 hp2).mp h2
      left; exact ⟨hsubA _ (List.mem_ofFn.mpr ⟨i, by simp [a, hi]⟩),
        hsubB _ (List.mem_ofFn.mpr ⟨j, by simp [b, hj]⟩)⟩
    · have h2 : E.getD s 0 ≤ p.2 ∧ p.2 ≤ E.getD (s + u - 1) 0 := by
        by_contra h2; exact hsplit (by rw [decide_eq_false h1, decide_eq_false h2])
      obtain ⟨j, hj⟩ := (hE_inB p.1 hp1).mp h1
      obtain ⟨i, hi⟩ := (hE_inA p.2 hp2).mp h2
      right; exact ⟨hsubB _ (List.mem_ofFn.mpr ⟨j, by simp [b, hj]⟩),
        hsubA _ (List.mem_ofFn.mpr ⟨i, by simp [a, hi]⟩)⟩
  -- Now prove `IsCrookedPairs Ω (mapSitePairs Ω idxPairs)` via `crooked_bijection_iff`!
  -- Define `π : Fin u ≃ Fin u` directly from `idxPairs` matching each `a i` to `b (π i)`.
  have hex_pair : ∀ i : Fin u, ∃ j : Fin u,
      s(a i, b j) ∈ (mapSitePairs Ω idxPairs).map (fun p => s(p.1, p.2)) := by
    intro i
    have hai : aIdx i ∈ pairEnds idxPairs := hE_perm.subset (List.getElem_mem _)
    obtain ⟨p, hp, hpa | hpa⟩ := mem_pairEnds_iff.mp hai
    · have hp1A : E.getD s 0 ≤ p.1 ∧ p.1 ≤ E.getD (s + u - 1) 0 :=
        (hE_inA p.1 (mem_pairEnds_iff.mpr ⟨p, hp, Or.inl rfl⟩)).mpr ⟨i, hpa⟩
      have hp2B : ¬ (E.getD s 0 ≤ p.2 ∧ p.2 ≤ E.getD (s + u - 1) 0) := by
        intro h2; exact (hok p hp).1.1 (by rw [decide_eq_true hp1A, decide_eq_true h2])
      obtain ⟨j, hj⟩ := (hE_inB p.2 (mem_pairEnds_iff.mpr ⟨p, hp, Or.inr rfl⟩)).mp hp2B
      refine ⟨j, List.mem_map.mpr ⟨(Ω.getD p.1 0, Ω.getD p.2 0), List.mem_map.mpr ⟨p, hp, rfl⟩, ?_⟩⟩
      simp only [a, b, ← hpa, hj]
    · have hp2A : E.getD s 0 ≤ p.2 ∧ p.2 ≤ E.getD (s + u - 1) 0 :=
        (hE_inA p.2 (mem_pairEnds_iff.mpr ⟨p, hp, Or.inr rfl⟩)).mpr ⟨i, hpa⟩
      have hp1B : ¬ (E.getD s 0 ≤ p.1 ∧ p.1 ≤ E.getD (s + u - 1) 0) := by
        intro h1; exact (hok p hp).1.1 (by rw [decide_eq_true h1, decide_eq_true hp2A])
      obtain ⟨j, hj⟩ := (hE_inB p.1 (mem_pairEnds_iff.mpr ⟨p, hp, Or.inl rfl⟩)).mp hp1B
      refine ⟨j, List.mem_map.mpr ⟨(Ω.getD p.1 0, Ω.getD p.2 0), List.mem_map.mpr ⟨p, hp, rfl⟩, ?_⟩⟩
      simp only [a, b, ← hpa, hj, Sym2.eq_swap]
  choose πFun hπFun using hex_pair
  have hπ_inj : Function.Injective πFun := by
    intro i₁ i₂ heq
    by_contra hne
    have hnd_ab : (List.ofFn a ++ List.ofFn b).Nodup := hord.nodup hΩ
    have ha_ne : a i₁ ≠ a i₂ := fun h => hne (Fin.ext (by
      have h1 := (List.nodup_append.mp hnd_ab).1
      exact (List.Nodup.getElem_inj_iff h1 (hi := by simp) (hj := by simp)).mp (by
        rw [List.getElem_ofFn, List.getElem_ofFn]; exact h)))
    have hb_eq : b (πFun i₁) = b (πFun i₂) := congrArg b heq
    -- Both `(a i₁, b (πFun i₁))` and `(a i₂, b (πFun i₁))` appear in `mapSitePairs`, contradicting nodup!
    obtain ⟨q1, hq1, hs1⟩ := List.mem_map.mp (hπFun i₁)
    obtain ⟨q2, hq2, hs2⟩ := List.mem_map.mp (hπFun i₂)
    obtain ⟨k1, hk1, rfl⟩ := List.mem_iff_getElem.mp hq1
    obtain ⟨k2, hk2, rfl⟩ := List.mem_iff_getElem.mp hq2
    have hk_ne : k1 ≠ k2 := by
      intro heqk; subst heqk
      have hsym : s(a i₁, b (πFun i₁)) = s(a i₂, b (πFun i₂)) := hs1.symm.trans hs2
      rw [hb_eq, Sym2.eq_iff] at hsym
      rcases hsym with ⟨h1, _⟩ | ⟨h1, h2⟩
      · exact ha_ne h1
      · exact (List.nodup_append.mp hnd_ab).2.2 (a i₁) (List.mem_ofFn.mpr ⟨i₁, rfl⟩)
          (b (πFun i₂)) (List.mem_ofFn.mpr ⟨πFun i₂, rfl⟩) h1
    have hmem1 : b (πFun i₁) ∈ [(mapSitePairs Ω idxPairs)[k1].1, (mapSitePairs Ω idxPairs)[k1].2] := by
      have : b (πFun i₁) ∈ s((mapSitePairs Ω idxPairs)[k1].1, (mapSitePairs Ω idxPairs)[k1].2) := by
        rw [hs1]; exact Sym2.mem_mk_right _ _
      simpa [Sym2.mem_iff] using this
    have hmem2 : b (πFun i₁) ∈ [(mapSitePairs Ω idxPairs)[k2].1, (mapSitePairs Ω idxPairs)[k2].2] := by
      have : b (πFun i₁) ∈ s((mapSitePairs Ω idxPairs)[k2].1, (mapSitePairs Ω idxPairs)[k2].2) := by
        rw [hb_eq, hs2]; exact Sym2.mem_mk_right _ _
      simpa [Sym2.mem_iff] using this
    have hpw := List.pairwise_iff_getElem.mp (List.nodup_flatMap.mp htb.1).2
    rcases lt_or_gt_of_ne hk_ne with hlt' | hgt'
    · exact hpw k1 k2 hk1 hk2 hlt' hmem1 hmem2
    · exact hpw k2 k1 hk2 hk1 hgt' hmem2 hmem1
  let π : Equiv.Perm (Fin u) := Equiv.ofBijective πFun (Finite.injective_iff_bijective.mp hπ_inj)
  have hperm_sym2 : ((mapSitePairs Ω idxPairs).map (fun p => s(p.1, p.2))).Perm
      ((bijectionPairs a b π).map (fun p => s(p.1, p.2))) := by
    have hnd1 : ((mapSitePairs Ω idxPairs).map (fun p => s(p.1, p.2))).Nodup := by
      rw [List.nodup_iff_injective_getElem]
      intro k1 k2 heq
      by_contra hne
      simp only [List.getElem_map] at heq
      have h1 : (mapSitePairs Ω idxPairs)[k1.1].1 ∈
          [(mapSitePairs Ω idxPairs)[k1.1].1, (mapSitePairs Ω idxPairs)[k1.1].2] := by simp
      have h2 : (mapSitePairs Ω idxPairs)[k1.1].1 ∈
          [(mapSitePairs Ω idxPairs)[k2.1].1, (mapSitePairs Ω idxPairs)[k2.1].2] := by
        rw [Sym2.eq_iff] at heq
        rcases heq with ⟨ha, _⟩ | ⟨ha, _⟩ <;> simp [ha]
      have hpw := List.pairwise_iff_getElem.mp (List.nodup_flatMap.mp htb.1).2
      rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt' | hgt'
      · exact hpw k1.1 k2.1 (by simpa using k1.2) (by simpa using k2.2) hlt' h1 h2
      · exact hpw k2.1 k1.1 (by simpa using k2.2) (by simpa using k1.2) hgt' h2 h1
    have hnd2 : ((bijectionPairs a b π).map (fun p => s(p.1, p.2))).Nodup := by
      rw [List.nodup_iff_injective_getElem]
      intro k1 k2 heq
      simp only [List.getElem_map, bijectionPairs, List.getElem_ofFn, Sym2.eq_iff] at heq
      have hnd_ab := hord.nodup hΩ
      rcases heq with ⟨h1, _⟩ | ⟨h1, _⟩
      · exact Fin.ext ((List.Nodup.getElem_inj_iff (List.nodup_append.mp hnd_ab).1
          (hi := by simp; have := k1.2; simp [bijectionPairs] at this; exact this)
          (hj := by simp; have := k2.2; simp [bijectionPairs] at this; exact this)).mp (by
          rw [List.getElem_ofFn, List.getElem_ofFn]; exact h1))
      · exact ((List.nodup_append.mp hnd_ab).2.2 _ (List.mem_ofFn.mpr ⟨⟨k1.1, by simpa [bijectionPairs] using k1.2⟩, rfl⟩)
          _ (List.mem_ofFn.mpr ⟨π ⟨k2.1, by simpa [bijectionPairs] using k2.2⟩, rfl⟩) h1).elim
    have hsub : ∀ x ∈ (bijectionPairs a b π).map (fun p => s(p.1, p.2)),
        x ∈ (mapSitePairs Ω idxPairs).map (fun p => s(p.1, p.2)) := by
      intro x hx
      obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hx
      obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hp
      exact hπFun i
    have hlen : ((bijectionPairs a b π).map (fun p => s(p.1, p.2))).length =
        ((mapSitePairs Ω idxPairs).map (fun p => s(p.1, p.2))).length := by
      simp [bijectionPairs, mapSitePairs, u]
    have hfinset := Finset.eq_of_subset_of_card_le
      (fun x hx => List.mem_toFinset.mpr (hsub x (List.mem_toFinset.mp hx)))
      (by rw [List.toFinset_card_of_nodup hnd1, List.toFinset_card_of_nodup hnd2, hlen])
    exact ((List.perm_ext_iff_of_nodup hnd1 hnd2).mpr fun x => by
      simpa [List.mem_toFinset] using Finset.ext_iff.mp hfinset.symm x)
  rw [IsCrookedPairing.of_unordered_perm hperm_sym2, isCrookedPairing_bijection_iff hu hΩ a b hord π]
  -- Check `π 0 ≠ u - 1` and `π (u - 1) ≠ 0` from the two excluded gap pairs in `hok`!
  have ha0 : aIdx ⟨0, by wr_omega⟩ = E.getD s 0 := by
    simp only [aIdx, Nat.add_zero, Nat.mod_eq_of_lt (show s < 2 * u by wr_omega)]
    exact (List.getD_eq_getElem E 0 (by wr_omega)).symm
  have haL : aIdx ⟨u - 1, by wr_omega⟩ = E.getD (s + u - 1) 0 := by
    simp only [aIdx, show s + (u - 1) = s + u - 1 by wr_omega,
      Nat.mod_eq_of_lt (show s + u - 1 < 2 * u by wr_omega)]
    exact (List.getD_eq_getElem E 0 (by wr_omega)).symm
  have hb0 : bIdx ⟨0, by wr_omega⟩ = E.getD (s + u) 0 := by
    simp only [bIdx, Nat.add_zero, Nat.mod_eq_of_lt (show s + u < 2 * u by wr_omega)]
    exact (List.getD_eq_getElem E 0 (by wr_omega)).symm
  have hbL : bIdx ⟨u - 1, by wr_omega⟩ = E.getD (if s = 0 then 2 * u - 1 else s - 1) 0 := by
    have hidx : (s + u + (u - 1)) % (2 * u) = if s = 0 then 2 * u - 1 else s - 1 := by
      split_ifs with hs0
      · subst hs0; simp [show u + (u - 1) = 2 * u - 1 by wr_omega]
      · have h1 : s + u + (u - 1) = (s - 1) + 2 * u := by wr_omega
        rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt (by wr_omega)]
    simp only [bIdx, hidx]
    exact (List.getD_eq_getElem E 0 (by split_ifs <;> wr_omega)).symm
  have hΩ_inj : ∀ c₁ c₂, c₁ < Ω.length → c₂ < Ω.length → Ω.getD c₁ 0 = Ω.getD c₂ 0 → c₁ = c₂ := by
    intro c₁ c₂ h1 h2 heq
    rw [List.getD_eq_getElem _ _ h1, List.getD_eq_getElem _ _ h2] at heq
    exact (List.Nodup.getElem_inj_iff hΩ).mp heq
  constructor
  · intro h0
    have hmem := hπFun ⟨0, by wr_omega⟩
    have hπ0 : πFun ⟨0, by wr_omega⟩ = ⟨u - 1, by wr_omega⟩ := h0
    rw [hπ0] at hmem
    obtain ⟨_, hp_map, hsym⟩ := List.mem_map.mp hmem
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hp_map
    have hp1_lt := hlt p.1 (mem_pairEnds_iff.mpr ⟨p, hp, Or.inl rfl⟩)
    have hp2_lt := hlt p.2 (mem_pairEnds_iff.mpr ⟨p, hp, Or.inr rfl⟩)
    have ha0_lt : aIdx ⟨0, by wr_omega⟩ < Ω.length := hE_bnd _ (List.getElem_mem _)
    have hbL_lt : bIdx ⟨u - 1, by wr_omega⟩ < Ω.length := hE_bnd _ (List.getElem_mem _)
    rw [Sym2.eq_iff] at hsym
    rcases hsym with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · have hc1 := hΩ_inj _ _ hp1_lt ha0_lt h1
      have hc2 := hΩ_inj _ _ hp2_lt hbL_lt h2
      rw [ha0] at hc1; rw [hbL] at hc2
      exact (hok p hp).1.2.1.resolve_left (not_not.mpr hc1) hc2
    · have hc1 := hΩ_inj _ _ hp1_lt hbL_lt h1
      have hc2 := hΩ_inj _ _ hp2_lt ha0_lt h2
      rw [hbL] at hc1; rw [ha0] at hc2
      exact (hok p hp).1.2.2.resolve_left (not_not.mpr hc1) hc2
  · intro hL
    have hmem := hπFun ⟨u - 1, by wr_omega⟩
    have hπL : πFun ⟨u - 1, by wr_omega⟩ = ⟨0, by wr_omega⟩ := hL
    rw [hπL] at hmem
    obtain ⟨_, hp_map, hsym⟩ := List.mem_map.mp hmem
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hp_map
    have hp1_lt := hlt p.1 (mem_pairEnds_iff.mpr ⟨p, hp, Or.inl rfl⟩)
    have hp2_lt := hlt p.2 (mem_pairEnds_iff.mpr ⟨p, hp, Or.inr rfl⟩)
    have haL_lt : aIdx ⟨u - 1, by wr_omega⟩ < Ω.length := hE_bnd _ (List.getElem_mem _)
    have hb0_lt : bIdx ⟨0, by wr_omega⟩ < Ω.length := hE_bnd _ (List.getElem_mem _)
    rw [Sym2.eq_iff] at hsym
    rcases hsym with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · have hc1 := hΩ_inj _ _ hp1_lt haL_lt h1
      have hc2 := hΩ_inj _ _ hp2_lt hb0_lt h2
      rw [haL] at hc1; rw [hb0] at hc2
      exact (hok p hp).2.1.resolve_left (not_not.mpr hc1) hc2
    · have hc1 := hΩ_inj _ _ hp1_lt hb0_lt h1
      have hc2 := hΩ_inj _ _ hp2_lt haL_lt h2
      rw [hb0] at hc1; rw [haL] at hc2
      exact (hok p hp).2.2.resolve_left (not_not.mpr hc1) hc2

/-- **Converse direction of the crooked-split characterization:** if `mapSitePairs Ω idxPairs` is a
crooked pairing on `Ω`, then there exists `s < idxPairs.length` satisfying `isCrookedSplitAt`. -/
public theorem exists_isCrookedSplitAt_of_isCrookedPairing {Ω : List ℕ} (hΩ : Ω.Nodup)
    {idxPairs : List (ℕ × ℕ)} (hu : 2 ≤ idxPairs.length)
    (hnd : (pairEnds idxPairs).Nodup) (hlt : ∀ v ∈ pairEnds idxPairs, v < Ω.length)
    (hcr : IsCrookedPairing Ω (mapSitePairs Ω idxPairs)) :
    ∃ s < idxPairs.length,
      isCrookedSplitAt idxPairs.length (insertionSort (pairEnds idxPairs)) idxPairs s = true := by
  classical
  wr_set u := idxPairs.length
  wr_set E := insertionSort (pairEnds idxPairs)
  have hE_perm : E.Perm (pairEnds idxPairs) := insertionSort_perm _
  have hE_len : E.length = 2 * u := by rw [hE_perm.length_eq, length_pairEnds]
  have hE_lt : E.Pairwise (· < ·) := insertionSort_nodup_lt hnd
  have hE_nd : E.Nodup := hE_perm.nodup_iff.mpr hnd
  have hE_bnd : ∀ x ∈ E, x < Ω.length := fun x hx => hlt x (hE_perm.subset hx)
  -- Extract two consecutive boundaries `a, b : Fin u → ℕ` and permutation `π` for
  -- `mapSitePairs Ω idxPairs`.
  obtain ⟨a, b, π, e, hord, hmatch⟩ := hcr.1.exists_banks_perm hΩ
  have hlen_m : (mapSitePairs Ω idxPairs).length = u := by simp [mapSitePairs, u]
  let a' : Fin u → ℕ := fun i => a ⟨i.1, by wr_omega⟩
  let b' : Fin u → ℕ := fun j => b ⟨j.1, by wr_omega⟩
  have hord' : CyclicSublist (List.ofFn a' ++ List.ofFn b') Ω := by
    have h1 : List.ofFn a' = List.ofFn a := List.ext_getElem (by simp [hlen_m]) (fun i hi _ => by simp [a'])
    have h2 : List.ofFn b' = List.ofFn b := List.ext_getElem (by simp [hlen_m]) (fun i hi _ => by simp [b'])
    rwa [h1, h2]
  -- `List.ofFn a' ++ List.ofFn b'` has the exact same elements as `E.map (Ω.getD · 0)`.
  let abIdx : List ℕ := (List.ofFn a' ++ List.ofFn b').map Ω.idxOf
  have hab_mem_pe : ∀ v ∈ List.ofFn a' ++ List.ofFn b', v ∈ pairEnds (mapSitePairs Ω idxPairs) := by
    intro v hv
    rcases List.mem_append.mp hv with ha | hb
    · obtain ⟨i, rfl⟩ := List.mem_ofFn.mp ha
      let k := e.symm ⟨i.1, by wr_omega⟩
      have hmk := hmatch k
      have hek : e k = ⟨i.1, by wr_omega⟩ := Equiv.apply_symm_apply e _
      rw [hek] at hmk
      rcases hmk with ⟨h1, _⟩ | ⟨_, h2⟩
      · exact mem_pairEnds_iff.mpr ⟨_, List.getElem_mem k.2, Or.inl h1.symm⟩
      · exact mem_pairEnds_iff.mpr ⟨_, List.getElem_mem k.2, Or.inr h2.symm⟩
    · obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hb
      let k := e.symm (π.symm ⟨j.1, by wr_omega⟩)
      have hmk := hmatch k
      have hek : π (e k) = ⟨j.1, by wr_omega⟩ := by simp [k]
      rw [hek] at hmk
      rcases hmk with ⟨_, h2⟩ | ⟨h1, _⟩
      · exact mem_pairEnds_iff.mpr ⟨_, List.getElem_mem k.2, Or.inr h2.symm⟩
      · exact mem_pairEnds_iff.mpr ⟨_, List.getElem_mem k.2, Or.inl h1.symm⟩
  have hab_inΩ : ∀ v ∈ List.ofFn a' ++ List.ofFn b', v ∈ Ω := fun v hv => hord'.subset v hv
  have hab_perm_E : abIdx.Perm E := by
    have hnd_ab : (List.ofFn a' ++ List.ofFn b').Nodup := hord'.nodup hΩ
    have hnd_abIdx : abIdx.Nodup := List.Nodup.map_on (fun x hx y hy heq => by
      have hx' := List.idxOf_lt_length_of_mem (hab_inΩ x hx)
      have hy' := List.idxOf_lt_length_of_mem (hab_inΩ y hy)
      have := List.getElem_idxOf hx'; have := List.getElem_idxOf hy'; simp_all) hnd_ab
    have hsub : ∀ c ∈ abIdx, c ∈ E := by
      intro c hc
      obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hc
      have hvpe := hab_mem_pe v hv
      rw [pairEnds_mapSitePairs] at hvpe
      obtain ⟨c', hc', rfl⟩ := List.mem_map.mp hvpe
      have hc'lt := hlt c' hc'
      rw [List.getD_eq_getElem _ _ hc'lt, List.Nodup.idxOf_getElem hΩ _ hc'lt]
      exact hE_perm.symm.subset hc'
    have hlen : abIdx.length = E.length := by simp [abIdx, hE_len]; wr_omega
    have hfs := Finset.eq_of_subset_of_card_le
      (fun x hx => List.mem_toFinset.mpr (hsub x (List.mem_toFinset.mp hx)))
      (by rw [List.toFinset_card_of_nodup hnd_abIdx, List.toFinset_card_of_nodup hE_nd, hlen])
    exact (List.perm_ext_iff_of_nodup hnd_abIdx hE_nd).mpr fun x => by
      simpa [List.mem_toFinset] using Finset.ext_iff.mp hfs x
  -- Since `List.ofFn a' ++ List.ofFn b'` is a cyclic sublist of `Ω`, `abIdx` is a cyclic rotation of `E`!
  obtain ⟨r, hsub_rot⟩ := hord'
  have habIdx_eq_rot : ∃ d < 2 * u, abIdx = E.rotate d := by
    have hd_mem : abIdx[0]'(by simp [abIdx]; wr_omega) ∈ E := hab_perm_E.subset (List.getElem_mem _)
    let d := E.idxOf (abIdx[0]'(by simp [abIdx]; wr_omega))
    have hd_lt : d < 2 * u := by
      have := List.idxOf_lt_length_of_mem hd_mem; wr_omega
    refine ⟨d, hd_lt, ?_⟩
    -- Both `abIdx` and `E.rotate d` are permutations of `E` starting at `E[d]` and strictly increasing
    -- in `(Ω.rotate r).idxOf (Ω[·])`!
    have hcyc_ab : ∀ i j, (hi : i < 2 * u) → (hj : j < 2 * u) → i < j →
        (Ω.rotate r).idxOf (Ω.getD (abIdx[i]'(by simp [abIdx]; wr_omega)) 0) <
        (Ω.rotate r).idxOf (Ω.getD (abIdx[j]'(by simp [abIdx]; wr_omega)) 0) := by
      intro i j hi hj hij
      have hget : ∀ t (ht : t < 2 * u),
          Ω.getD (abIdx[t]'(by simp [abIdx]; wr_omega)) 0 = (List.ofFn a' ++ List.ofFn b')[t]'(by simp; wr_omega) := by
        intro t ht
        simp only [abIdx, List.getElem_map]
        have hmem := hab_inΩ _ (List.getElem_mem (show t < (List.ofFn a' ++ List.ofFn b').length by simp; wr_omega))
        rw [List.getD_eq_getElem _ _ (List.idxOf_lt_length_of_mem hmem), List.getElem_idxOf]
      rw [hget i hi, hget j hj]
      have hpw_rot : (Ω.rotate r).Pairwise (fun x y => (Ω.rotate r).idxOf x < (Ω.rotate r).idxOf y) := by
        rw [List.pairwise_iff_getElem]
        intro x y hx hy hxy
        rw [List.Nodup.idxOf_getElem (List.nodup_rotate.mpr hΩ) x hx,
          List.Nodup.idxOf_getElem (List.nodup_rotate.mpr hΩ) y hy]
        exact hxy
      exact List.pairwise_iff_getElem.mp (hpw_rot.sublist hsub_rot) i j (by simp; wr_omega) (by simp; wr_omega) hij
    -- Prove by induction / cyclic-order uniqueness: `abIdx` is a rotation of `E`!
    -- Specifically, `E.rotate d` has the SAME strict cyclic order as `E` (and `abIdx`), and starts at `E[d] = abIdx[0]`.
    -- In fact, in `E.rotate d`, every `0 < t < 2*u` has `CyclicBetween (E[d]) (E.rotate d [t]) ...` matching `Ω.rotate r`!
    -- Even simpler: let `r' := r % Ω.length`. For any `c < Ω.length`, `(Ω.rotate r).idxOf (Ω[c]) = (c + Ω.length - r') % Ω.length`.
    -- So the elements of `E` sorted by `(c + Ω.length - r') % Ω.length` are literally `E.rotate d₀` where `d₀` is the
    -- first index in `E` with `r' ≤ E[d₀]` (or `0` if none)!
    have hidx_rot : ∀ c (hc : c < Ω.length),
        (Ω.rotate r).idxOf (Ω.getD c 0) = (c + Ω.length - r % Ω.length) % Ω.length := by
      intro c hc
      rw [List.getD_eq_getElem _ _ hc, CyclicSublist.idxOf_rotate hΩ r (List.getElem_mem hc),
        List.Nodup.idxOf_getElem hΩ c hc]
      have hrm : r % Ω.length < Ω.length := Nat.mod_lt r (by wr_omega)
      have h1 : c + (Ω.length - r % Ω.length) = c + Ω.length - r % Ω.length := by wr_omega
      rw [h1]
    -- Find the unique cyclic shift `d₀` of `E` where `E.rotate d₀` is strictly increasing under `f c := (c + Ω.length - r % Ω.length) % Ω.length`.
    let f : ℕ → ℕ := fun c => (c + Ω.length - r % Ω.length) % Ω.length
    have hf_ab : abIdx.Pairwise (fun x y => f x < f y) := by
      rw [List.pairwise_iff_getElem]
      intro i j hi hj hij
      have hi' : i < 2 * u := by simp [abIdx] at hi; wr_omega
      have hj' : j < 2 * u := by simp [abIdx] at hj; wr_omega
      have hci : abIdx[i]'hi < Ω.length := hE_bnd _ (hab_perm_E.subset (List.getElem_mem hi))
      have hcj : abIdx[j]'hj < Ω.length := hE_bnd _ (hab_perm_E.subset (List.getElem_mem hj))
      simpa only [f, ← hidx_rot _ hci, ← hidx_rot _ hcj] using hcyc_ab i j hi' hj' hij
    -- Let `d₀` be the number of elements in `E` strictly less than `r % Ω.length`.
    let d₀ := (E.filter fun c => decide (c < r % Ω.length)).length
    have hd0_le : d₀ ≤ 2 * u := by
      have := List.length_filter_le (fun c => decide (c < r % Ω.length)) E; wr_omega
    have hE_split : ∀ t (ht : t < E.length), E[t]'ht < r % Ω.length ↔ t < d₀ := by
      have hcount : ∀ (l : List ℕ) (M : ℕ), l.Pairwise (· < ·) →
          ∀ t (ht : t < l.length), l[t]'ht < M ↔ t < (l.filter fun c => decide (c < M)).length := by
        intro l M hpw
        induction l with
        | nil => intro t ht; simp at ht
        | cons x xs ih =>
          intro t ht
          rw [List.pairwise_cons] at hpw
          by_cases hx : x < M
          · simp only [List.filter_cons, hx, decide_true, ↓reduceIte, List.length_cons]
            cases t with
            | zero => simp [hx]
            | succ t' =>
              simp only [List.getElem_cons_succ, Nat.add_lt_add_iff_right]
              exact ih hpw.2 t' (by simpa using ht)
          · have hnone : xs.filter (fun c => decide (c < M)) = [] := by
              rw [List.filter_eq_nil_iff]
              intro y hy; simp only [decide_eq_true_eq]; have := hpw.1 y hy; wr_omega
            simp only [List.filter_cons, hx, decide_false, Bool.false_eq_true, ↓reduceIte, hnone,
              List.length_nil, Nat.not_lt_zero, iff_false]
            cases t with
            | zero => exact hx
            | succ t' =>
              have := hpw.1 (xs[t']'(by simpa using ht)) (List.getElem_mem _)
              simp only [List.getElem_cons_succ]; wr_omega
      exact hcount E (r % Ω.length) hE_lt
    have hΩpos : 0 < Ω.length := by
      have := hE_bnd _ (List.getElem_mem (show 0 < E.length by wr_omega)); wr_omega
    have hf_rot : (E.rotate d₀).Pairwise (fun x y => f x < f y) := by
      rw [List.pairwise_iff_getElem]
      intro i j hi hj hij
      rw [List.length_rotate, hE_len] at hi hj
      rw [List.getElem_rotate, List.getElem_rotate]
      simp only [hE_len]
      have hrm : r % Ω.length < Ω.length := Nat.mod_lt r hΩpos
      have hval : ∀ t (ht : t < 2 * u),
          f (E[(t + d₀) % (2 * u)]'(by rw [hE_len]; exact Nat.mod_lt _ (by wr_omega))) =
            if hlt' : t + d₀ < 2 * u then E[t + d₀]'(by rw [hE_len]; wr_omega) - r % Ω.length
            else E[t + d₀ - 2 * u]'(by rw [hE_len]; wr_omega) + Ω.length - r % Ω.length := by
        intro t ht
        split_ifs with hlt'
        · have hidx : (t + d₀) % (2 * u) = t + d₀ := Nat.mod_eq_of_lt hlt'
          have hge : ¬ E[t + d₀]'(by rw [hE_len]; exact hlt') < r % Ω.length := by
            rw [hE_split _ (by rw [hE_len]; exact hlt')]; wr_omega
          have hltΩ := hE_bnd _ (List.getElem_mem (show t + d₀ < E.length by rw [hE_len]; exact hlt'))
          simp only [hidx, f]
          have h1 : E[t + d₀]'(by rw [hE_len]; exact hlt') + Ω.length - r % Ω.length =
              (E[t + d₀]'(by rw [hE_len]; exact hlt') - r % Ω.length) + Ω.length := by wr_omega
          rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt (by wr_omega)]
        · have hidx : (t + d₀) % (2 * u) = t + d₀ - 2 * u := by
            have h1 : t + d₀ = (t + d₀ - 2 * u) + 2 * u := by wr_omega
            conv_lhs => rw [h1]
            rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by wr_omega)]
          have hltM : E[t + d₀ - 2 * u]'(by rw [hE_len]; wr_omega) < r % Ω.length := by
            rw [hE_split _ (by rw [hE_len]; wr_omega)]; wr_omega
          simp only [hidx, f]
          rw [Nat.mod_eq_of_lt (by wr_omega)]
      rw [hval i hi, hval j hj]
      split_ifs with h1 h2 h2
      · have hltE := List.pairwise_iff_getElem.mp hE_lt (i + d₀) (j + d₀)
          (by rw [hE_len]; wr_omega) (by rw [hE_len]; wr_omega) (by wr_omega)
        have hge : ¬ E[i + d₀]'(by rw [hE_len]; wr_omega) < r % Ω.length := by
          rw [hE_split _ (by rw [hE_len]; wr_omega)]; wr_omega
        wr_omega
      · have hltΩ := hE_bnd _ (List.getElem_mem (show i + d₀ < E.length by rw [hE_len]; wr_omega))
        wr_omega
      · wr_omega
      · have hltE := List.pairwise_iff_getElem.mp hE_lt (i + d₀ - 2 * u) (j + d₀ - 2 * u)
          (by rw [hE_len]; wr_omega) (by rw [hE_len]; wr_omega) (by wr_omega)
        wr_omega
    -- Two permutations of the same list that are both strictly increasing under `f` are EQUAL!
    have heq_ab_rot : abIdx = E.rotate d₀ := by
      have hperm_both : abIdx.Perm (E.rotate d₀) := hab_perm_E.trans (List.rotate_perm E d₀).symm
      have huniq : ∀ (l₁ l₂ : List ℕ), l₁.Perm l₂ →
          l₁.Pairwise (fun x y => f x < f y) → l₂.Pairwise (fun x y => f x < f y) → l₁ = l₂ := by
        intro l₁
        induction l₁ with
        | nil => intro l₂ hp _ _; exact hp.nil_eq
        | cons x xs ih =>
          intro l₂ hp h1 h2
          cases l₂ with
          | nil => exact absurd hp.symm.nil_eq (by simp)
          | cons y ys =>
            rw [List.pairwise_cons] at h1 h2
            have hxy : x = y := by
              have hx_in : x ∈ y :: ys := hp.subset List.mem_cons_self
              have hy_in : y ∈ x :: xs := hp.symm.subset List.mem_cons_self
              rcases List.mem_cons.mp hx_in with rfl | hx_ys
              · rfl
              · rcases List.mem_cons.mp hy_in with rfl | hy_xs
                · rfl
                · have := h1.1 y hy_xs; have := h2.1 x hx_ys; wr_omega
            subst hxy
            exact congrArg (x :: ·) (ih ys ((List.perm_cons x).mp hp) h1.2 h2.2)
      exact huniq abIdx (E.rotate d₀) hperm_both hf_ab hf_rot
    -- Now `abIdx[0] = (E.rotate d₀)[0] = E[d₀ % (2 * u)]`, so `d = d₀ % (2 * u)`!
    have hd_eq : d = d₀ % (2 * u) := by
      have h0 : abIdx[0]'(by simp [abIdx]; wr_omega) = E[d₀ % (2 * u)]'(by rw [hE_len]; exact Nat.mod_lt _ (by wr_omega)) := by
        have := congrArg (fun l => l.getD 0 0) heq_ab_rot
        rw [List.getD_eq_getElem _ _ (by simp [abIdx]; wr_omega),
          List.getD_eq_getElem _ _ (by rw [List.length_rotate, hE_len]; wr_omega),
          List.getElem_rotate] at this
        simpa [hE_len] using this
      simp only [d, h0, List.Nodup.idxOf_getElem hE_nd]
    rw [heq_ab_rot, hd_eq, ← List.rotate_mod, hE_len]
  -- Pick `s := d % u`! If `d < u`, `a` is `E[d .. d+u-1]` and `b` is the complement;
  -- if `u ≤ d < 2*u`, `b` is `E[d-u .. d-1]` and `a` is the complement (same boundaries, swapped!).
  obtain ⟨d, hd_lt, hab_rot⟩ := habIdx_eq_rot
  let s := d % u
  have hs_lt : s < u := Nat.mod_lt d (by wr_omega)
  refine ⟨s, hs_lt, ?_⟩
  -- Express `aIdx` and `bIdx` in terms of `E.rotate d`!
  have hab_get : ∀ t (ht : t < 2 * u),
      abIdx[t]'(by simp [abIdx]; wr_omega) = E[(t + d) % (2 * u)]'(by rw [hE_len]; exact Nat.mod_lt _ (by wr_omega)) := by
    intro t ht
    have h := congrArg (fun l => l.getD t 0) hab_rot
    rw [List.getD_eq_getElem _ _ (by simp [abIdx]; wr_omega),
      List.getD_eq_getElem _ _ (by rw [List.length_rotate, hE_len]; wr_omega),
      List.getElem_rotate] at h
    simpa [hE_len] using h
  have ha_idx : ∀ i : Fin u, Ω.idxOf (a ⟨i.1, by wr_omega⟩) =
      E[(i.1 + d) % (2 * u)]'(by rw [hE_len]; exact Nat.mod_lt _ (by wr_omega)) := by
    intro i
    have := hab_get i.1 (by wr_omega)
    simpa [abIdx, List.getElem_append_left (show i.1 < (List.ofFn a').length by simp), a'] using this
  have hb_idx : ∀ j : Fin u, Ω.idxOf (b ⟨j.1, by wr_omega⟩) =
      E[(u + j.1 + d) % (2 * u)]'(by rw [hE_len]; exact Nat.mod_lt _ (by wr_omega)) := by
    intro j
    have := hab_get (u + j.1) (by wr_omega)
    simpa [abIdx, List.getElem_append_right (show (List.ofFn a').length ≤ u + j.1 by simp), b'] using this
  -- Use `isCrookedPairing_bijection_iff` to get `π 0 ≠ u - 1` and `π (u - 1) ≠ 0`!
  have hperm_bp : ((mapSitePairs Ω idxPairs).map (fun p => s(p.1, p.2))).Perm
      ((bijectionPairs a b π).map (fun p => s(p.1, p.2))) := by
    have hsym_iff : ∀ x, x ∈ (mapSitePairs Ω idxPairs).map (fun p => s(p.1, p.2)) ↔
        x ∈ (bijectionPairs a b π).map (fun p => s(p.1, p.2)) := by
      intro x; simp only [List.mem_map]
      constructor
      · rintro ⟨p, hp, rfl⟩
        obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hp
        refine ⟨(bijectionPairs a b π)[(e ⟨k, hk⟩).1]'(by simp [bijectionPairs]),
          List.getElem_mem _, ?_⟩
        simp only [bijectionPairs, List.getElem_ofFn]
        rcases hmatch ⟨k, hk⟩ with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · simp only [Fin.getElem_fin] at h1 h2; rw [h1, h2]
        · simp only [Fin.getElem_fin] at h1 h2; rw [h1, h2, Sym2.eq_swap]
      · rintro ⟨p, hp, rfl⟩
        obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hp
        let k' := e.symm ⟨k, by simp [bijectionPairs] at hk; exact hk⟩
        refine ⟨(mapSitePairs Ω idxPairs)[k'.1]'k'.2, List.getElem_mem _, ?_⟩
        simp only [bijectionPairs, List.getElem_ofFn]
        have hek : e k' = ⟨k, by simp [bijectionPairs] at hk; exact hk⟩ := Equiv.apply_symm_apply e _
        rcases hmatch k' with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · simp only [Fin.getElem_fin] at h1 h2; rw [h1, h2, hek]
        · simp only [Fin.getElem_fin] at h1 h2; rw [h1, h2, hek, Sym2.eq_swap]
    have hnd1 : ((mapSitePairs Ω idxPairs).map (fun p => s(p.1, p.2))).Nodup := by
      rw [List.nodup_iff_injective_getElem]
      intro k1 k2 heq; by_contra hne
      simp only [List.getElem_map] at heq
      have h1 : (mapSitePairs Ω idxPairs)[k1.1].1 ∈ [(mapSitePairs Ω idxPairs)[k1.1].1, (mapSitePairs Ω idxPairs)[k1.1].2] := by simp
      have h2 : (mapSitePairs Ω idxPairs)[k1.1].1 ∈ [(mapSitePairs Ω idxPairs)[k2.1].1, (mapSitePairs Ω idxPairs)[k2.1].2] := by
        rw [Sym2.eq_iff] at heq; rcases heq with ⟨ha, _⟩ | ⟨ha, _⟩ <;> simp [ha]
      have hpw := List.pairwise_iff_getElem.mp (List.nodup_flatMap.mp hcr.1.1).2
      rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt' | hgt'
      · exact hpw k1.1 k2.1 (by simpa using k1.2) (by simpa using k2.2) hlt' h1 h2
      · exact hpw k2.1 k1.1 (by simpa using k2.2) (by simpa using k1.2) hgt' h2 h1
    have hnd2 : ((bijectionPairs a b π).map (fun p => s(p.1, p.2))).Nodup := by
      rw [List.nodup_iff_injective_getElem]
      intro k1 k2 heq
      simp only [List.getElem_map, bijectionPairs, List.getElem_ofFn, Sym2.eq_iff] at heq
      have hnd_ab := hord.nodup hΩ
      rcases heq with ⟨h1, _⟩ | ⟨h1, _⟩
      · exact Fin.ext ((List.Nodup.getElem_inj_iff (List.nodup_append.mp hnd_ab).1
          (hi := by simp; have := k1.2; simp [bijectionPairs] at this; exact this)
          (hj := by simp; have := k2.2; simp [bijectionPairs] at this; exact this)).mp (by
          rw [List.getElem_ofFn, List.getElem_ofFn]; exact h1))
      · exact ((List.nodup_append.mp hnd_ab).2.2 _
          (List.mem_ofFn.mpr ⟨⟨k1.1, by have := k1.2; simp [bijectionPairs] at this; exact this⟩, rfl⟩)
          _ (List.mem_ofFn.mpr ⟨π ⟨k2.1, by have := k2.2; simp [bijectionPairs] at this; exact this⟩, rfl⟩) h1).elim
    exact (List.perm_ext_iff_of_nodup hnd1 hnd2).mpr hsym_iff
  have hcr_bp : IsCrookedPairing Ω (bijectionPairs a b π) :=
    (IsCrookedPairing.of_unordered_perm hperm_bp).mp hcr
  have ⟨hπ0, hπL⟩ := (isCrookedPairing_bijection_iff (by wr_omega) hΩ a b hord π).mp hcr_bp
  -- Now verify `isCrookedSplitAt u E idxPairs s = true`!
  simp only [isCrookedSplitAt, List.all_eq_true, Bool.and_eq_true, Bool.not_eq_true',
    Bool.or_eq_false_iff, Bool.and_eq_false_iff, bne_iff_ne,
    beq_eq_false_iff_ne]
  intro p hp
  obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hp
  have hp1_lt := hlt idxPairs[k].1 (mem_pairEnds_iff.mpr ⟨idxPairs[k], List.getElem_mem hk, Or.inl rfl⟩)
  have hp2_lt := hlt idxPairs[k].2 (mem_pairEnds_iff.mpr ⟨idxPairs[k], List.getElem_mem hk, Or.inr rfl⟩)
  have hmk := hmatch ⟨k, by rw [hlen_m]; exact hk⟩
  simp only [mapSitePairs] at hmk
  let i0 : Fin u := ⟨(e ⟨k, by rw [hlen_m]; exact hk⟩).1, by have := (e ⟨k, by rw [hlen_m]; exact hk⟩).2; wr_omega⟩
  let j0 : Fin u := ⟨(π (e ⟨k, by rw [hlen_m]; exact hk⟩)).1, by have := (π (e ⟨k, by rw [hlen_m]; exact hk⟩)).2; wr_omega⟩
  have hpair_pos : (idxPairs[k].1 = E[(i0.1 + d) % (2 * u)]'(by rw [hE_len]; exact Nat.mod_lt _ (by wr_omega)) ∧
                    idxPairs[k].2 = E[(u + j0.1 + d) % (2 * u)]'(by rw [hE_len]; exact Nat.mod_lt _ (by wr_omega))) ∨
                   (idxPairs[k].1 = E[(u + j0.1 + d) % (2 * u)]'(by rw [hE_len]; exact Nat.mod_lt _ (by wr_omega)) ∧
                    idxPairs[k].2 = E[(i0.1 + d) % (2 * u)]'(by rw [hE_len]; exact Nat.mod_lt _ (by wr_omega))) := by
    have hidx_get : ∀ c (hc : c < Ω.length), Ω.idxOf (Ω.getD c 0) = c := fun c hc => by
      rw [List.getD_eq_getElem _ _ hc, List.Nodup.idxOf_getElem hΩ c hc]
    rcases hmk with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · left
      simp only [Fin.getElem_fin, List.getElem_map] at h1 h2
      have c1 := congrArg Ω.idxOf h1; rw [hidx_get _ hp1_lt] at c1
      have c2 := congrArg Ω.idxOf h2; rw [hidx_get _ hp2_lt] at c2
      exact ⟨c1.trans (ha_idx i0), c2.trans (hb_idx j0)⟩
    · right
      simp only [Fin.getElem_fin, List.getElem_map] at h1 h2
      have c1 := congrArg Ω.idxOf h1; rw [hidx_get _ hp1_lt] at c1
      have c2 := congrArg Ω.idxOf h2; rw [hidx_get _ hp2_lt] at c2
      exact ⟨c1.trans (hb_idx j0), c2.trans (ha_idx i0)⟩
  -- For `d < u`: `s = d`, `i0 + d ∈ [s, s + u)` and `(u + j0 + d) % (2*u) ∉ [s, s + u)`.
  -- For `u ≤ d`: `s = d - u`, `(u + j0 + d) % (2*u) = j0 + s ∈ [s, s + u)` and `(i0 + d) % (2*u) ∉ [s, s + u)`.
  have hmem_s : ∀ t (ht : t < 2 * u),
      (E.getD s 0 ≤ E[t]'(by wr_omega) ∧ E[t]'(by wr_omega) ≤ E.getD (s + u - 1) 0) ↔ (s ≤ t ∧ t < s + u) :=
    fun t ht => mem_range_iff_getElem_between hE_lt (by wr_omega) (by wr_omega) (by wr_omega)
  have he0 : E.getD s 0 = E[s]'(by wr_omega) := List.getD_eq_getElem _ _ (by wr_omega)
  have he1 : E.getD (s + u - 1) 0 = E[s + u - 1]'(by wr_omega) := List.getD_eq_getElem _ _ (by wr_omega)
  have he2 : E.getD (s + u) 0 = E[s + u]'(by wr_omega) := List.getD_eq_getElem _ _ (by wr_omega)
  have he3 : E.getD (if s = 0 then 2 * u - 1 else s - 1) 0 =
      E[if s = 0 then 2 * u - 1 else s - 1]'(by split_ifs <;> wr_omega) :=
    List.getD_eq_getElem _ _ (by split_ifs <;> wr_omega)
  have hgap_ne : ¬ (i0.1 = 0 ∧ j0.1 = u - 1) ∧ ¬ (i0.1 = u - 1 ∧ j0.1 = 0) := by
    constructor
    · rintro ⟨h1, h2⟩
      have he0' : e ⟨k, by rw [hlen_m]; exact hk⟩ = ⟨0, by wr_omega⟩ := Fin.ext h1
      have hπ' : π ⟨0, by wr_omega⟩ = ⟨u - 1, by wr_omega⟩ := by rw [← he0']; exact Fin.ext h2
      exact hπ0 (by simpa [hlen_m] using hπ')
    · rintro ⟨h1, h2⟩
      have heL' : e ⟨k, by rw [hlen_m]; exact hk⟩ = ⟨u - 1, by wr_omega⟩ := Fin.ext h1
      have hπ' : π ⟨u - 1, by wr_omega⟩ = ⟨0, by wr_omega⟩ := by rw [← heL']; exact Fin.ext h2
      exact hπL (by simpa [hlen_m] using hπ')
  by_cases hdu : d < u
  · have hs_eq : s = d := Nat.mod_eq_of_lt hdu
    have hidxA : (i0.1 + d) % (2 * u) = s + i0.1 := by rw [Nat.mod_eq_of_lt (by wr_omega)]; wr_omega
    have hidxB_not : ¬ (s ≤ (u + j0.1 + d) % (2 * u) ∧ (u + j0.1 + d) % (2 * u) < s + u) := by
      by_cases hlt' : u + j0.1 + d < 2 * u
      · rw [Nat.mod_eq_of_lt hlt']; wr_omega
      · have h1 : (u + j0.1 + d) % (2 * u) = u + j0.1 + d - 2 * u := by
          have hadd : u + j0.1 + d = (u + j0.1 + d - 2 * u) + 2 * u := by wr_omega
          conv_lhs => rw [hadd]
          rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by wr_omega)]
        rw [h1]; wr_omega
    have hB_eq_e3 : (u + j0.1 + d) % (2 * u) = (if s = 0 then 2 * u - 1 else s - 1) → j0.1 = u - 1 := by
      intro heq
      by_cases hlt' : u + j0.1 + d < 2 * u
      · rw [Nat.mod_eq_of_lt hlt'] at heq; split_ifs at heq <;> wr_omega
      · have h1 : (u + j0.1 + d) % (2 * u) = u + j0.1 + d - 2 * u := by
          have hadd : u + j0.1 + d = (u + j0.1 + d - 2 * u) + 2 * u := by wr_omega
          conv_lhs => rw [hadd]
          rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by wr_omega)]
        rw [h1] at heq; split_ifs at heq <;> wr_omega
    have hB_eq_e2 : (u + j0.1 + d) % (2 * u) = s + u → j0.1 = 0 := by
      intro heq
      by_cases hlt' : u + j0.1 + d < 2 * u
      · rw [Nat.mod_eq_of_lt hlt'] at heq; wr_omega
      · have h1 : (u + j0.1 + d) % (2 * u) = u + j0.1 + d - 2 * u := by
          have hadd : u + j0.1 + d = (u + j0.1 + d - 2 * u) + 2 * u := by wr_omega
          conv_lhs => rw [hadd]
          rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by wr_omega)]
        rw [h1] at heq; wr_omega
    rcases hpair_pos with ⟨hp1, hp2⟩ | ⟨hp1, hp2⟩
    · simp only [hp1, hp2, he0, he1, he2, he3]
      have hA_in : E[s]'(by wr_omega) ≤ E[(i0.1 + d) % (2 * u)]'(by rw [hE_len]; exact Nat.mod_lt _ (by wr_omega)) ∧
          E[(i0.1 + d) % (2 * u)]'(by rw [hE_len]; exact Nat.mod_lt _ (by wr_omega)) ≤ E[s + u - 1]'(by wr_omega) := by
        rw [← he0, ← he1]; exact (hmem_s _ (Nat.mod_lt _ (by wr_omega))).mpr (by wr_omega)
      have hB_not : ¬ (E[s]'(by wr_omega) ≤ E[(u + j0.1 + d) % (2 * u)]'(by rw [hE_len]; exact Nat.mod_lt _ (by wr_omega)) ∧
          E[(u + j0.1 + d) % (2 * u)]'(by rw [hE_len]; exact Nat.mod_lt _ (by wr_omega)) ≤ E[s + u - 1]'(by wr_omega)) := by
        rw [← he0, ← he1, hmem_s _ (Nat.mod_lt _ (by wr_omega))]; exact hidxB_not
      refine ⟨⟨by rw [decide_eq_true hA_in, decide_eq_false hB_not]; decide, ⟨?_, ?_⟩⟩, ⟨?_, ?_⟩⟩
      · by_contra h; push Not at h
        have h1 := (List.Nodup.getElem_inj_iff hE_nd).mp h.1
        have h2 := (List.Nodup.getElem_inj_iff hE_nd).mp h.2
        exact hgap_ne.1 ⟨by wr_omega, hB_eq_e3 h2⟩
      · left; intro h; have := (List.Nodup.getElem_inj_iff hE_nd).mp h; split_ifs at this <;> wr_omega
      · by_contra h; push Not at h
        have h1 := (List.Nodup.getElem_inj_iff hE_nd).mp h.1
        have h2 := (List.Nodup.getElem_inj_iff hE_nd).mp h.2
        exact hgap_ne.2 ⟨by wr_omega, hB_eq_e2 h2⟩
      · left; intro h; have := (List.Nodup.getElem_inj_iff hE_nd).mp h; wr_omega
    · simp only [hp1, hp2, he0, he1, he2, he3]
      have hA_in : E[s]'(by wr_omega) ≤ E[(i0.1 + d) % (2 * u)]'(by rw [hE_len]; exact Nat.mod_lt _ (by wr_omega)) ∧
          E[(i0.1 + d) % (2 * u)]'(by rw [hE_len]; exact Nat.mod_lt _ (by wr_omega)) ≤ E[s + u - 1]'(by wr_omega) := by
        rw [← he0, ← he1]; exact (hmem_s _ (Nat.mod_lt _ (by wr_omega))).mpr (by wr_omega)
      have hB_not : ¬ (E[s]'(by wr_omega) ≤ E[(u + j0.1 + d) % (2 * u)]'(by rw [hE_len]; exact Nat.mod_lt _ (by wr_omega)) ∧
          E[(u + j0.1 + d) % (2 * u)]'(by rw [hE_len]; exact Nat.mod_lt _ (by wr_omega)) ≤ E[s + u - 1]'(by wr_omega)) := by
        rw [← he0, ← he1, hmem_s _ (Nat.mod_lt _ (by wr_omega))]; exact hidxB_not
      refine ⟨⟨by rw [decide_eq_false hB_not, decide_eq_true hA_in]; decide, ⟨?_, ?_⟩⟩, ⟨?_, ?_⟩⟩
      · left; intro h; have := (List.Nodup.getElem_inj_iff hE_nd).mp h; exact hidxB_not (by wr_omega)
      · by_contra h; push Not at h
        have h1 := (List.Nodup.getElem_inj_iff hE_nd).mp h.1
        have h2 := (List.Nodup.getElem_inj_iff hE_nd).mp h.2
        exact hgap_ne.1 ⟨by wr_omega, hB_eq_e3 h1⟩
      · left; intro h; have := (List.Nodup.getElem_inj_iff hE_nd).mp h; exact hidxB_not (by wr_omega)
      · by_contra h; push Not at h
        have h1 := (List.Nodup.getElem_inj_iff hE_nd).mp h.1
        have h2 := (List.Nodup.getElem_inj_iff hE_nd).mp h.2
        exact hgap_ne.2 ⟨by wr_omega, hB_eq_e2 h1⟩
  · have hs_eq : s = d - u := by
      have hd_eq' : d = (d - u) + u := by wr_omega
      dsimp only [s]; conv_lhs => rw [hd_eq']
      rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by wr_omega)]
    have hidxB : (u + j0.1 + d) % (2 * u) = s + j0.1 := by
      have hadd : u + j0.1 + d = (s + j0.1) + 2 * u := by wr_omega
      conv_lhs => rw [hadd]
      rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by wr_omega)]
    have hidxA_not : ¬ (s ≤ (i0.1 + d) % (2 * u) ∧ (i0.1 + d) % (2 * u) < s + u) := by
      by_cases hlt' : i0.1 + d < 2 * u
      · rw [Nat.mod_eq_of_lt hlt']; wr_omega
      · have h1 : (i0.1 + d) % (2 * u) = i0.1 + d - 2 * u := by
          have hadd : i0.1 + d = (i0.1 + d - 2 * u) + 2 * u := by wr_omega
          conv_lhs => rw [hadd]
          rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by wr_omega)]
        rw [h1]; wr_omega
    have hA_eq_e3 : (i0.1 + d) % (2 * u) = (if s = 0 then 2 * u - 1 else s - 1) → i0.1 = u - 1 := by
      intro heq
      by_cases hlt' : i0.1 + d < 2 * u
      · rw [Nat.mod_eq_of_lt hlt'] at heq; split_ifs at heq <;> wr_omega
      · have h1 : (i0.1 + d) % (2 * u) = i0.1 + d - 2 * u := by
          have hadd : i0.1 + d = (i0.1 + d - 2 * u) + 2 * u := by wr_omega
          conv_lhs => rw [hadd]
          rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by wr_omega)]
        rw [h1] at heq; split_ifs at heq <;> wr_omega
    have hA_eq_e2 : (i0.1 + d) % (2 * u) = s + u → i0.1 = 0 := by
      intro heq
      by_cases hlt' : i0.1 + d < 2 * u
      · rw [Nat.mod_eq_of_lt hlt'] at heq; wr_omega
      · have h1 : (i0.1 + d) % (2 * u) = i0.1 + d - 2 * u := by
          have hadd : i0.1 + d = (i0.1 + d - 2 * u) + 2 * u := by wr_omega
          conv_lhs => rw [hadd]
          rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by wr_omega)]
        rw [h1] at heq; wr_omega
    rcases hpair_pos with ⟨hp1, hp2⟩ | ⟨hp1, hp2⟩
    · simp only [hp1, hp2, he0, he1, he2, he3]
      have hB_in : E[s]'(by wr_omega) ≤ E[(u + j0.1 + d) % (2 * u)]'(by rw [hE_len]; exact Nat.mod_lt _ (by wr_omega)) ∧
          E[(u + j0.1 + d) % (2 * u)]'(by rw [hE_len]; exact Nat.mod_lt _ (by wr_omega)) ≤ E[s + u - 1]'(by wr_omega) := by
        rw [← he0, ← he1]; exact (hmem_s _ (Nat.mod_lt _ (by wr_omega))).mpr (by wr_omega)
      have hA_not : ¬ (E[s]'(by wr_omega) ≤ E[(i0.1 + d) % (2 * u)]'(by rw [hE_len]; exact Nat.mod_lt _ (by wr_omega)) ∧
          E[(i0.1 + d) % (2 * u)]'(by rw [hE_len]; exact Nat.mod_lt _ (by wr_omega)) ≤ E[s + u - 1]'(by wr_omega)) := by
        rw [← he0, ← he1, hmem_s _ (Nat.mod_lt _ (by wr_omega))]; exact hidxA_not
      refine ⟨⟨by rw [decide_eq_false hA_not, decide_eq_true hB_in]; decide, ⟨?_, ?_⟩⟩, ⟨?_, ?_⟩⟩
      · left; intro h; have := (List.Nodup.getElem_inj_iff hE_nd).mp h; exact hidxA_not (by wr_omega)
      · by_contra h; push Not at h
        have h1 := (List.Nodup.getElem_inj_iff hE_nd).mp h.1
        have h2 := (List.Nodup.getElem_inj_iff hE_nd).mp h.2
        exact hgap_ne.2 ⟨hA_eq_e3 h1, by wr_omega⟩
      · left; intro h; have := (List.Nodup.getElem_inj_iff hE_nd).mp h; exact hidxA_not (by wr_omega)
      · by_contra h; push Not at h
        have h1 := (List.Nodup.getElem_inj_iff hE_nd).mp h.1
        have h2 := (List.Nodup.getElem_inj_iff hE_nd).mp h.2
        exact hgap_ne.1 ⟨hA_eq_e2 h1, by wr_omega⟩
    · simp only [hp1, hp2, he0, he1, he2, he3]
      have hB_in : E[s]'(by wr_omega) ≤ E[(u + j0.1 + d) % (2 * u)]'(by rw [hE_len]; exact Nat.mod_lt _ (by wr_omega)) ∧
          E[(u + j0.1 + d) % (2 * u)]'(by rw [hE_len]; exact Nat.mod_lt _ (by wr_omega)) ≤ E[s + u - 1]'(by wr_omega) := by
        rw [← he0, ← he1]; exact (hmem_s _ (Nat.mod_lt _ (by wr_omega))).mpr (by wr_omega)
      have hA_not : ¬ (E[s]'(by wr_omega) ≤ E[(i0.1 + d) % (2 * u)]'(by rw [hE_len]; exact Nat.mod_lt _ (by wr_omega)) ∧
          E[(i0.1 + d) % (2 * u)]'(by rw [hE_len]; exact Nat.mod_lt _ (by wr_omega)) ≤ E[s + u - 1]'(by wr_omega)) := by
        rw [← he0, ← he1, hmem_s _ (Nat.mod_lt _ (by wr_omega))]; exact hidxA_not
      refine ⟨⟨by rw [decide_eq_true hB_in, decide_eq_false hA_not]; decide, ⟨?_, ?_⟩⟩, ⟨?_, ?_⟩⟩
      · by_contra h; push Not at h
        have h1 := (List.Nodup.getElem_inj_iff hE_nd).mp h.1
        have h2 := (List.Nodup.getElem_inj_iff hE_nd).mp h.2
        exact hgap_ne.2 ⟨hA_eq_e3 h2, by wr_omega⟩
      · left; intro h; have := (List.Nodup.getElem_inj_iff hE_nd).mp h; split_ifs at this <;> wr_omega
      · by_contra h; push Not at h
        have h1 := (List.Nodup.getElem_inj_iff hE_nd).mp h.1
        have h2 := (List.Nodup.getElem_inj_iff hE_nd).mp h.2
        exact hgap_ne.1 ⟨hA_eq_e2 h2, by wr_omega⟩
      · left; intro h; have := (List.Nodup.getElem_inj_iff hE_nd).mp h; wr_omega

/-- Complete iff specification of `findCrookedSplitIdx`: it returns `< idxPairs.length` iff
`mapSitePairs Ω idxPairs` is a crooked pairing on `Ω`. -/
public theorem findCrookedSplitIdx_lt_iff {Ω : List ℕ} (hΩ : Ω.Nodup)
    {idxPairs : List (ℕ × ℕ)} (hu : 2 ≤ idxPairs.length)
    (hnd : (pairEnds idxPairs).Nodup) (hlt : ∀ v ∈ pairEnds idxPairs, v < Ω.length) :
    findCrookedSplitIdx idxPairs < idxPairs.length ↔
      IsCrookedPairing Ω (mapSitePairs Ω idxPairs) := by
  rw [findCrookedSplitIdx_lt_iff_exists]
  exact ⟨fun ⟨s, hs, hok⟩ => isCrookedPairing_of_isCrookedSplitAt hΩ hu hnd hlt hs hok,
    exists_isCrookedSplitAt_of_isCrookedPairing hΩ hu hnd hlt⟩

/-! ## Section 2: Same-gap single-restriction equivalence (Section 12) -/

/-- Replacing one element `x` by `y` in a duplicate-free list `l` when no other element of `l` lies
strictly between `min x y` and `max x y` preserves the sorted order at every index. -/
private theorem insertionSort_replace_same_gap {l : List ℕ} (hnd : l.Nodup)
    {x y : ℕ} (hy : y ∉ l)
    (hgap : ∀ z ∈ l, z ≠ x → ¬ (min x y < z ∧ z < max x y)) :
    insertionSort (l.map fun v => if v = x then y else v) =
      (insertionSort l).map (fun v => if v = x then y else v) := by
  let f : ℕ → ℕ := fun v => if v = x then y else v
  have hf_lt : ∀ a ∈ l, ∀ b ∈ l, a < b → f a < f b := by
    intro a ha b hb hab
    dsimp only [f]
    split_ifs with h1 h2 h2
    · wr_omega
    · subst h1; have hyb : y ≠ b := fun h => hy (h ▸ hb)
      have := hgap b hb (by wr_omega); simp only [min_def, max_def] at this; split_ifs at this <;> wr_omega
    · subst h2; have hya : y ≠ a := fun h => hy (h ▸ ha)
      have := hgap a ha (by wr_omega); simp only [min_def, max_def] at this; split_ifs at this <;> wr_omega
    · exact hab
  have hsorted : ((insertionSort l).map f).Pairwise (· < ·) := by
    have hE := insertionSort_nodup_lt hnd
    rw [List.pairwise_map]
    exact hE.imp_of_mem fun {a b} ha hb hab =>
      hf_lt a ((insertionSort_perm l).subset ha) b ((insertionSort_perm l).subset hb) hab
  have hnd_map : (l.map f).Nodup := by
    refine List.Nodup.map_on (fun a ha b hb heq => ?_) hnd
    dsimp only [f] at heq
    split_ifs at heq with h1 h2 h2
    · exact h1.trans h2.symm
    · exact (hy (heq ▸ hb)).elim
    · exact (hy (heq.symm ▸ ha)).elim
    · exact heq
  have hsorted_lhs : (insertionSort (l.map f)).Pairwise (· < ·) := insertionSort_nodup_lt hnd_map
  have hperm : (insertionSort (l.map f)).Perm ((insertionSort l).map f) :=
    (insertionSort_perm (l.map f)).trans ((insertionSort_perm l).symm.map f)
  -- Two permutations that are both strictly sorted are equal.
  have huniq : ∀ (l₁ l₂ : List ℕ), l₁.Perm l₂ → l₁.Pairwise (· < ·) → l₂.Pairwise (· < ·) → l₁ = l₂ := by
    intro l₁
    induction l₁ with
    | nil => intro l₂ hp _ _; exact hp.nil_eq
    | cons a as ih =>
      intro l₂ hp h1 h2
      cases l₂ with
      | nil => exact absurd hp.symm.nil_eq (by simp)
      | cons b bs =>
        rw [List.pairwise_cons] at h1 h2
        have hab : a = b := by
          rcases List.mem_cons.mp (hp.subset List.mem_cons_self) with rfl | ha_bs
          · rfl
          · rcases List.mem_cons.mp (hp.symm.subset List.mem_cons_self) with rfl | hb_as
            · rfl
            · have := h1.1 b hb_as; have := h2.1 a ha_bs; wr_omega
        subst hab
        exact congrArg (a :: ·) (ih bs ((List.perm_cons a).mp hp) h1.2 h2.2)
  exact huniq _ _ hperm hsorted_lhs hsorted

/-- Helper: replacing one endpoint `x` by `y` in the same gap preserves `isCrookedSplitAt`. -/
private theorem isCrookedSplitAt_replace_same_gap {idxPairs : List (ℕ × ℕ)}
    (hu : 2 ≤ idxPairs.length) (hnd : (pairEnds idxPairs).Nodup)
    {x y : ℕ} (hy : y ∉ pairEnds idxPairs)
    (hgap : ∀ z ∈ pairEnds idxPairs, z ≠ x → ¬ (min x y < z ∧ z < max x y))
    {s : ℕ} (hs : s < idxPairs.length) :
    let f : ℕ → ℕ := fun v => if v = x then y else v
    let idxPairs' := idxPairs.map fun p => (f p.1, f p.2)
    isCrookedSplitAt idxPairs.length (insertionSort (pairEnds idxPairs')) idxPairs' s =
      isCrookedSplitAt idxPairs.length (insertionSort (pairEnds idxPairs)) idxPairs s := by
  intro f idxPairs'
  have hpe_eq : pairEnds idxPairs' = (pairEnds idxPairs).map f := by
    have haux : ∀ l : List (ℕ × ℕ), pairEnds (l.map fun p => (f p.1, f p.2)) = (pairEnds l).map f := by
      intro l
      induction l with
      | nil => simp [pairEnds]
      | cons p ps ih =>
        simp only [pairEnds, List.map_cons, List.flatMap_cons, List.cons_append, List.nil_append]
        exact congrArg (f p.1 :: f p.2 :: ·) ih
    exact haux idxPairs
  have hE' : insertionSort (pairEnds idxPairs') = (insertionSort (pairEnds idxPairs)).map f := by
    rw [hpe_eq]
    exact insertionSort_replace_same_gap hnd hy hgap
  wr_set E := insertionSort (pairEnds idxPairs)
  have hE_perm : E.Perm (pairEnds idxPairs) := insertionSort_perm _
  have hE_len : E.length = 2 * idxPairs.length := by rw [hE_perm.length_eq, length_pairEnds]
  have hf_le : ∀ a ∈ pairEnds idxPairs, ∀ b ∈ pairEnds idxPairs, (f a ≤ f b ↔ a ≤ b) := by
    intro a ha b hb
    dsimp only [f]
    split_ifs with h1 h2 h2
    · wr_omega
    · subst h1; have hyb : y ≠ b := fun h => hy (h ▸ hb)
      have := hgap b hb (by wr_omega); simp only [min_def, max_def] at this; split_ifs at this <;> wr_omega
    · subst h2; have hya : y ≠ a := fun h => hy (h ▸ ha)
      have := hgap a ha (by wr_omega); simp only [min_def, max_def] at this; split_ifs at this <;> wr_omega
    · exact Iff.rfl
  have hf_eq : ∀ a ∈ pairEnds idxPairs, ∀ b ∈ pairEnds idxPairs, (f a = f b ↔ a = b) := by
    intro a ha b hb
    dsimp only [f]
    split_ifs with h1 h2 h2
    · simp [h1, h2]
    · exact ⟨fun h => (hy (h ▸ hb)).elim, fun h => (h2 (h ▸ h1)).elim⟩
    · exact ⟨fun h => (hy (h.symm ▸ ha)).elim, fun h => (h1 (h ▸ h2)).elim⟩
    · exact Iff.rfl
  have hgetD_map : ∀ t (ht : t < E.length), (E.map f).getD t 0 = f (E.getD t 0) := fun t ht => by
    rw [List.getD_eq_getElem _ _ (by simp [ht]), List.getElem_map, List.getD_eq_getElem _ _ ht]
  have he_mem : ∀ t (ht : t < E.length), E.getD t 0 ∈ pairEnds idxPairs := fun t ht => by
    rw [List.getD_eq_getElem _ _ ht]; exact hE_perm.subset (List.getElem_mem ht)
  rw [hE']
  simp only [isCrookedSplitAt, idxPairs', List.all_map]
  rw [hgetD_map s (by wr_omega), hgetD_map (s + idxPairs.length - 1) (by wr_omega),
    hgetD_map (s + idxPairs.length) (by wr_omega),
    hgetD_map (if s = 0 then 2 * idxPairs.length - 1 else s - 1) (by split_ifs <;> wr_omega)]
  have hall_ext : ∀ (l : List (ℕ × ℕ)) (p q : ℕ × ℕ → Bool),
      (∀ x ∈ l, p x = q x) → l.all p = l.all q := fun l p q h => by
    induction l with
    | nil => rfl
    | cons a tl ih => simp [h a List.mem_cons_self, ih (fun x hx => h x (List.mem_cons_of_mem _ hx))]
  apply hall_ext idxPairs
  intro p hp
  have hp1 := mem_pairEnds_iff.mpr ⟨p, hp, Or.inl rfl⟩
  have hp2 := mem_pairEnds_iff.mpr ⟨p, hp, Or.inr rfl⟩
  have he0m := he_mem s (by wr_omega)
  have he1m := he_mem (s + idxPairs.length - 1) (by wr_omega)
  have he2m := he_mem (s + idxPairs.length) (by wr_omega)
  have he3m := he_mem (if s = 0 then 2 * idxPairs.length - 1 else s - 1) (by split_ifs <;> wr_omega)
  have hf_beq : ∀ a ∈ pairEnds idxPairs, ∀ b ∈ pairEnds idxPairs, (f a == f b) = (a == b) :=
    fun a ha b hb => by rw [Bool.eq_iff_iff]; simp only [beq_iff_eq]; exact hf_eq a ha b hb
  simp only [Function.comp_def, hf_le _ he0m _ hp1, hf_le _ hp1 _ he1m,
    hf_le _ he0m _ hp2, hf_le _ hp2 _ he1m,
    hf_beq _ hp1 _ he0m, hf_beq _ hp2 _ he3m, hf_beq _ hp1 _ he3m, hf_beq _ hp2 _ he0m,
    hf_beq _ hp1 _ he1m, hf_beq _ hp2 _ he2m, hf_beq _ hp1 _ he2m, hf_beq _ hp2 _ he1m]

/-- **Same-gap single-restriction equivalence (Section 12):**
When two fresh society vertex positions `x, y < Ω.length` (`x, y ∉ pairEnds idxPairs`) have no
current endpoint strictly between `min x y` and `max x y`, restricting path `i` at `x` or at `y`
gives equivalent crookedness tests for both `cropFirst` and `cropSecond`. -/
public theorem isCrookedPairing_crop_same_gap {Ω : List ℕ} (hΩ : Ω.Nodup)
    {idxPairs : List (ℕ × ℕ)} (hu : 2 ≤ idxPairs.length)
    (hnd : (pairEnds idxPairs).Nodup) (hlt : ∀ v ∈ pairEnds idxPairs, v < Ω.length)
    (i : Fin idxPairs.length) {x y : ℕ} (hx_lt : x < Ω.length) (hy_lt : y < Ω.length)
    (hx : x ∉ pairEnds idxPairs) (hy : y ∉ pairEnds idxPairs)
    (hgap : ∀ z ∈ pairEnds idxPairs, ¬ (min x y < z ∧ z < max x y)) :
    (IsCrookedPairing Ω (mapSitePairs Ω (cropFirst idxPairs i x)) ↔
      IsCrookedPairing Ω (mapSitePairs Ω (cropFirst idxPairs i y))) ∧
    (IsCrookedPairing Ω (mapSitePairs Ω (cropSecond idxPairs i x)) ↔
      IsCrookedPairing Ω (mapSitePairs Ω (cropSecond idxPairs i y))) := by
  have hset_nd : ∀ (z : ℕ) (hz : z ∉ pairEnds idxPairs) (first : Bool),
      (pairEnds (if first then cropFirst idxPairs i z else cropSecond idxPairs i z)).Nodup := by
    intro z hz first
    -- Replacing one element in a duplicate-free list with a fresh element preserves Nodup.
    have hlen_pe : (pairEnds idxPairs).length = 2 * idxPairs.length := length_pairEnds _
    have hpe_set : ∀ (l : List (ℕ × ℕ)) (k : Fin l.length) (a b : ℕ),
        pairEnds (l.set k.1 (a, b)) = ((pairEnds l).set (2 * k.1) a).set (2 * k.1 + 1) b := by
      intro l
      induction l with
      | nil => intro k; exact Fin.elim0 k
      | cons p ps ih =>
        intro k a b
        cases k using Fin.cases with
        | zero => simp [pairEnds]
        | succ k' =>
          simp only [List.set_cons_succ, pairEnds, List.flatMap_cons, List.cons_append,
            List.nil_append, Fin.val_succ]
          have h1 : 2 * (k'.1 + 1) = (2 * k'.1) + 2 := by wr_omega
          have h2 : 2 * (k'.1 + 1) + 1 = (2 * k'.1 + 1) + 2 := by wr_omega
          rw [h2, h1, List.set_cons_succ, List.set_cons_succ, List.set_cons_succ, List.set_cons_succ]
          congr 2; exact ih k' a b
    have hset_nodup : ∀ (L : List ℕ) (idx val : ℕ), L.Nodup → val ∉ L → (L.set idx val).Nodup := by
      intro L idx val hL hval
      rw [List.nodup_iff_injective_getElem]
      intro a b hab
      by_contra hne
      have ha : a.1 < L.length := by simpa using a.2
      have hb : b.1 < L.length := by simpa using b.2
      simp only [List.getElem_set] at hab
      split_ifs at hab with h1 h2 h2
      · exact hne (Fin.ext (h1.symm.trans h2))
      · exact hval (hab ▸ List.getElem_mem hb)
      · exact hval (hab.symm ▸ List.getElem_mem ha)
      · exact hne (Fin.ext ((List.Nodup.getElem_inj_iff hL).mp hab))
    have hpe_get : ∀ (l : List (ℕ × ℕ)) (k : Fin l.length),
        (pairEnds l)[2 * k.1]'(by rw [length_pairEnds]; wr_omega) = l[k.1].1 ∧
        (pairEnds l)[2 * k.1 + 1]'(by rw [length_pairEnds]; wr_omega) = l[k.1].2 := by
      intro l
      induction l with
      | nil => intro k; exact Fin.elim0 k
      | cons p ps ih =>
        intro k
        cases k using Fin.cases with
        | zero => simp [pairEnds]
        | succ k' =>
          simp only [pairEnds, List.flatMap_cons, List.cons_append, List.nil_append, Fin.val_succ,
            show 2 * (k'.1 + 1) = 2 * k'.1 + 2 by wr_omega,
            List.getElem_cons_succ]
          exact ih k'
    cases first
    · simp only [Bool.false_eq_true, ↓reduceIte, cropSecond, hpe_set]
      have hnoop : (((pairEnds idxPairs).set (2 * i.1) z).set (2 * i.1 + 1) idxPairs[i].2) =
          (pairEnds idxPairs).set (2 * i.1) z := by
        apply List.ext_getElem (by simp)
        intro t ht _
        simp only [List.getElem_set]
        split_ifs with h1 h2
        · wr_omega
        · subst h1; exact (hpe_get idxPairs i).2.symm
        · rfl
        · rfl
      rw [hnoop]; exact hset_nodup _ _ _ hnd hz
    · simp only [↓reduceIte, cropFirst, hpe_set]
      have hnoop : (pairEnds idxPairs).set (2 * i.1) idxPairs[i].1 = pairEnds idxPairs := by
        apply List.ext_getElem (by simp)
        intro t ht _
        simp only [List.getElem_set]
        split_ifs with h1
        · subst h1; exact (hpe_get idxPairs i).1.symm
        · rfl
      rw [hnoop]; exact hset_nodup _ _ _ hnd hz
  have hcrop_hlt : ∀ (z : ℕ) (hz_lt : z < Ω.length) (first : Bool) v,
      v ∈ pairEnds (if first then cropFirst idxPairs i z else cropSecond idxPairs i z) → v < Ω.length := by
    intro z hz_lt first v hv
    obtain ⟨p, hp, rfl | rfl⟩ := mem_pairEnds_iff.mp hv
    · cases first
      · simp only [Bool.false_eq_true, ↓reduceIte, cropSecond] at hp
        rcases List.mem_iff_getElem.mp hp with ⟨k, hk, rfl⟩
        rw [List.getElem_set]
        split_ifs
        · exact hz_lt
        · exact hlt _ (mem_pairEnds_iff.mpr ⟨_, List.getElem_mem (by simpa using hk), Or.inl rfl⟩)
      · simp only [↓reduceIte, cropFirst] at hp
        rcases List.mem_iff_getElem.mp hp with ⟨k, hk, rfl⟩
        rw [List.getElem_set]
        split_ifs
        · exact hlt _ (mem_pairEnds_iff.mpr ⟨_, List.getElem_mem i.2, Or.inl rfl⟩)
        · exact hlt _ (mem_pairEnds_iff.mpr ⟨_, List.getElem_mem (by simpa using hk), Or.inl rfl⟩)
    · cases first
      · simp only [Bool.false_eq_true, ↓reduceIte, cropSecond] at hp
        rcases List.mem_iff_getElem.mp hp with ⟨k, hk, rfl⟩
        rw [List.getElem_set]
        split_ifs
        · exact hlt _ (mem_pairEnds_iff.mpr ⟨_, List.getElem_mem i.2, Or.inr rfl⟩)
        · exact hlt _ (mem_pairEnds_iff.mpr ⟨_, List.getElem_mem (by simpa using hk), Or.inr rfl⟩)
      · simp only [↓reduceIte, cropFirst] at hp
        rcases List.mem_iff_getElem.mp hp with ⟨k, hk, rfl⟩
        rw [List.getElem_set]
        split_ifs
        · exact hz_lt
        · exact hlt _ (mem_pairEnds_iff.mpr ⟨_, List.getElem_mem (by simpa using hk), Or.inr rfl⟩)
  by_cases hxy : x = y
  · subst hxy; exact ⟨Iff.rfl, Iff.rfl⟩
  constructor
  · have hnd1 := hset_nd x hx true
    have hnd2 := hset_nd y hy true
    have hlt1 := hcrop_hlt x hx_lt true
    have hlt2 := hcrop_hlt y hy_lt true
    simp only [↓reduceIte] at hnd1 hnd2 hlt1 hlt2
    rw [← findCrookedSplitIdx_lt_iff hΩ (by simp [cropFirst]; exact hu) hnd1 hlt1,
      ← findCrookedSplitIdx_lt_iff hΩ (by simp [cropFirst]; exact hu) hnd2 hlt2,
      findCrookedSplitIdx_lt_iff_exists, findCrookedSplitIdx_lt_iff_exists]
    simp only [cropFirst, List.length_set]
    have hmap_eq : (idxPairs.set i.1 (idxPairs[i].1, y)) =
        (idxPairs.set i.1 (idxPairs[i].1, x)).map (fun p =>
          (if p.1 = x then y else p.1, if p.2 = x then y else p.2)) := by
      apply List.ext_getElem (by simp)
      intro k hk _
      have hki : k < idxPairs.length := by simpa using hk
      simp only [List.getElem_map, List.getElem_set]
      by_cases h1 : i.1 = k
      · have hne1 : idxPairs[i].1 ≠ x := fun h => hx (h ▸ mem_pairEnds_iff.mpr ⟨_, List.getElem_mem i.2, Or.inl rfl⟩)
        simp only [Fin.getElem_fin, h1] at hne1
        simp [h1, hne1]
      · have hne1 : idxPairs[k].1 ≠ x := fun h => hx (h ▸ mem_pairEnds_iff.mpr ⟨_, List.getElem_mem hki, Or.inl rfl⟩)
        have hne2 : idxPairs[k].2 ≠ x := fun h => hx (h ▸ mem_pairEnds_iff.mpr ⟨_, List.getElem_mem hki, Or.inr rfl⟩)
        simp [h1, hne1, hne2]
    have hy_not : y ∉ pairEnds (cropFirst idxPairs i x) := by
      intro hmem
      obtain ⟨p, hp, rfl | rfl⟩ := mem_pairEnds_iff.mp hmem
      · simp only [cropFirst] at hp
        obtain ⟨k, hk, hkeq⟩ := List.mem_iff_getElem.mp hp
        rw [List.getElem_set] at hkeq
        split_ifs at hkeq
        · rw [← hkeq] at hy; exact hy (mem_pairEnds_iff.mpr ⟨_, List.getElem_mem i.2, Or.inl rfl⟩)
        · rw [← hkeq] at hy; exact hy (mem_pairEnds_iff.mpr ⟨_, List.getElem_mem (by simpa using hk), Or.inl rfl⟩)
      · simp only [cropFirst] at hp
        obtain ⟨k, hk, hkeq⟩ := List.mem_iff_getElem.mp hp
        rw [List.getElem_set] at hkeq
        split_ifs at hkeq
        · exact hxy (by simpa using congrArg Prod.snd hkeq)
        · rw [← hkeq] at hy; exact hy (mem_pairEnds_iff.mpr ⟨_, List.getElem_mem (by simpa using hk), Or.inr rfl⟩)
    have hgap1 : ∀ z ∈ pairEnds (cropFirst idxPairs i x), z ≠ x → ¬ (min x y < z ∧ z < max x y) := by
      intro z hz hzx
      obtain ⟨p, hp, rfl | rfl⟩ := mem_pairEnds_iff.mp hz
      · simp only [cropFirst] at hp
        obtain ⟨k, hk, hkeq⟩ := List.mem_iff_getElem.mp hp
        rw [List.getElem_set] at hkeq
        split_ifs at hkeq
        · rw [← hkeq]; exact hgap _ (mem_pairEnds_iff.mpr ⟨_, List.getElem_mem i.2, Or.inl rfl⟩)
        · rw [← hkeq]; exact hgap _ (mem_pairEnds_iff.mpr ⟨_, List.getElem_mem (by simpa using hk), Or.inl rfl⟩)
      · simp only [cropFirst] at hp
        obtain ⟨k, hk, hkeq⟩ := List.mem_iff_getElem.mp hp
        rw [List.getElem_set] at hkeq
        split_ifs at hkeq
        · have hxx : x = p.2 := by simpa using congrArg Prod.snd hkeq
          exact (hzx hxx.symm).elim
        · rw [← hkeq]; exact hgap _ (mem_pairEnds_iff.mpr ⟨_, List.getElem_mem (by simpa using hk), Or.inr rfl⟩)
    constructor <;> rintro ⟨s, hs, hok⟩ <;> refine ⟨s, hs, ?_⟩
    · rw [hmap_eq]
      have hrep := isCrookedSplitAt_replace_same_gap (idxPairs := cropFirst idxPairs i x)
        (by simp [cropFirst]; exact hu) hnd1 hy_not hgap1 (by simp [cropFirst]; exact hs)
      simp only [cropFirst, List.length_set] at hrep
      exact hrep.trans hok
    · rw [hmap_eq] at hok
      have hrep := isCrookedSplitAt_replace_same_gap (idxPairs := cropFirst idxPairs i x)
        (by simp [cropFirst]; exact hu) hnd1 hy_not hgap1 (by simp [cropFirst]; exact hs)
      simp only [cropFirst, List.length_set] at hrep
      exact hrep.symm.trans hok
  · have hnd1 := hset_nd x hx false
    have hnd2 := hset_nd y hy false
    have hlt1 := hcrop_hlt x hx_lt false
    have hlt2 := hcrop_hlt y hy_lt false
    simp only [Bool.false_eq_true, ↓reduceIte] at hnd1 hnd2 hlt1 hlt2
    rw [← findCrookedSplitIdx_lt_iff hΩ (by simp [cropSecond]; exact hu) hnd1 hlt1,
      ← findCrookedSplitIdx_lt_iff hΩ (by simp [cropSecond]; exact hu) hnd2 hlt2,
      findCrookedSplitIdx_lt_iff_exists, findCrookedSplitIdx_lt_iff_exists]
    simp only [cropSecond, List.length_set]
    have hmap_eq : (idxPairs.set i.1 (y, idxPairs[i].2)) =
        (idxPairs.set i.1 (x, idxPairs[i].2)).map (fun p =>
          (if p.1 = x then y else p.1, if p.2 = x then y else p.2)) := by
      apply List.ext_getElem (by simp)
      intro k hk _
      have hki : k < idxPairs.length := by simpa using hk
      simp only [List.getElem_map, List.getElem_set]
      by_cases h1 : i.1 = k
      · have hne2 : idxPairs[i].2 ≠ x := fun h => hx (h ▸ mem_pairEnds_iff.mpr ⟨_, List.getElem_mem i.2, Or.inr rfl⟩)
        simp only [Fin.getElem_fin, h1] at hne2
        simp [h1, hne2]
      · have hne1 : idxPairs[k].1 ≠ x := fun h => hx (h ▸ mem_pairEnds_iff.mpr ⟨_, List.getElem_mem hki, Or.inl rfl⟩)
        have hne2 : idxPairs[k].2 ≠ x := fun h => hx (h ▸ mem_pairEnds_iff.mpr ⟨_, List.getElem_mem hki, Or.inr rfl⟩)
        simp [h1, hne1, hne2]
    have hy_not : y ∉ pairEnds (cropSecond idxPairs i x) := by
      intro hmem
      obtain ⟨p, hp, rfl | rfl⟩ := mem_pairEnds_iff.mp hmem
      · simp only [cropSecond] at hp
        obtain ⟨k, hk, hkeq⟩ := List.mem_iff_getElem.mp hp
        rw [List.getElem_set] at hkeq
        split_ifs at hkeq
        · exact hxy (by simpa using congrArg Prod.fst hkeq)
        · rw [← hkeq] at hy; exact hy (mem_pairEnds_iff.mpr ⟨_, List.getElem_mem (by simpa using hk), Or.inl rfl⟩)
      · simp only [cropSecond] at hp
        obtain ⟨k, hk, hkeq⟩ := List.mem_iff_getElem.mp hp
        rw [List.getElem_set] at hkeq
        split_ifs at hkeq
        · rw [← hkeq] at hy; exact hy (mem_pairEnds_iff.mpr ⟨_, List.getElem_mem i.2, Or.inr rfl⟩)
        · rw [← hkeq] at hy; exact hy (mem_pairEnds_iff.mpr ⟨_, List.getElem_mem (by simpa using hk), Or.inr rfl⟩)
    have hgap1 : ∀ z ∈ pairEnds (cropSecond idxPairs i x), z ≠ x → ¬ (min x y < z ∧ z < max x y) := by
      intro z hz hzx
      obtain ⟨p, hp, rfl | rfl⟩ := mem_pairEnds_iff.mp hz
      · simp only [cropSecond] at hp
        obtain ⟨k, hk, hkeq⟩ := List.mem_iff_getElem.mp hp
        rw [List.getElem_set] at hkeq
        split_ifs at hkeq
        · have hxx : x = p.1 := by simpa using congrArg Prod.fst hkeq
          exact (hzx hxx.symm).elim
        · rw [← hkeq]; exact hgap _ (mem_pairEnds_iff.mpr ⟨_, List.getElem_mem (by simpa using hk), Or.inl rfl⟩)
      · simp only [cropSecond] at hp
        obtain ⟨k, hk, hkeq⟩ := List.mem_iff_getElem.mp hp
        rw [List.getElem_set] at hkeq
        split_ifs at hkeq
        · rw [← hkeq]; exact hgap _ (mem_pairEnds_iff.mpr ⟨_, List.getElem_mem i.2, Or.inr rfl⟩)
        · rw [← hkeq]; exact hgap _ (mem_pairEnds_iff.mpr ⟨_, List.getElem_mem (by simpa using hk), Or.inr rfl⟩)
    constructor <;> rintro ⟨s, hs, hok⟩ <;> refine ⟨s, hs, ?_⟩
    · rw [hmap_eq]
      have hrep := isCrookedSplitAt_replace_same_gap (idxPairs := cropSecond idxPairs i x)
        (by simp [cropSecond]; exact hu) hnd1 hy_not hgap1 (by simp [cropSecond]; exact hs)
      simp only [cropSecond, List.length_set] at hrep
      exact hrep.trans hok
    · rw [hmap_eq] at hok
      have hrep := isCrookedSplitAt_replace_same_gap (idxPairs := cropSecond idxPairs i x)
        (by simp [cropSecond]; exact hu) hnd1 hy_not hgap1 (by simp [cropSecond]; exact hs)
      simp only [cropSecond, List.length_set] at hrep
      exact hrep.symm.trans hok

/-! ## Section 3: Four-extremes thinning and crossing-half thinning -/

/-- **Four-extremes thinning (Section 12):**
Given a crooked split `s < u` on `idxPairs` with sorted endpoints `E` and four block extremes
`e0 = E[s]`, `e1 = E[s + u - 1]`, `e2 = E[s + u]`, `e3 = E[(s + 2u - 1) % (2u)]`, any subset
`sub` of `idxPairs` of size `q ≥ 4` (with `pairEnds sub` duplicate-free) containing every pair of
`idxPairs` touching `{e0, e1, e2, e3}` is still a crooked pairing on `Ω`. -/
public theorem isCrookedPairing_four_extremes {Ω : List ℕ} (hΩ : Ω.Nodup)
    {idxPairs sub : List (ℕ × ℕ)} (hq : 4 ≤ sub.length)
    (hnd : (pairEnds idxPairs).Nodup) (hlt : ∀ v ∈ pairEnds idxPairs, v < Ω.length)
    {s : ℕ} (hs : s < idxPairs.length)
    (hok : isCrookedSplitAt idxPairs.length (insertionSort (pairEnds idxPairs)) idxPairs s = true)
    (hsub_mem : ∀ p ∈ sub, p ∈ idxPairs) (hsub_nd : (pairEnds sub).Nodup)
    (he0_mem : (insertionSort (pairEnds idxPairs)).getD s 0 ∈ pairEnds sub)
    (he1_mem : (insertionSort (pairEnds idxPairs)).getD (s + idxPairs.length - 1) 0 ∈ pairEnds sub)
    (he2_mem : (insertionSort (pairEnds idxPairs)).getD (s + idxPairs.length) 0 ∈ pairEnds sub)
    (he3_mem : (insertionSort (pairEnds idxPairs)).getD
      (if s = 0 then 2 * idxPairs.length - 1 else s - 1) 0 ∈ pairEnds sub) :
    IsCrookedPairing Ω (mapSitePairs Ω sub) := by
  wr_set u := idxPairs.length
  wr_set q := sub.length
  wr_set E := insertionSort (pairEnds idxPairs)
  wr_set E' := insertionSort (pairEnds sub)
  have hE_perm : E.Perm (pairEnds idxPairs) := insertionSort_perm _
  have hE_len : E.length = 2 * u := by rw [hE_perm.length_eq, length_pairEnds]
  have hE_lt : E.Pairwise (· < ·) := insertionSort_nodup_lt hnd
  have hE'_perm : E'.Perm (pairEnds sub) := insertionSort_perm _
  have hE'_len : E'.length = 2 * q := by rw [hE'_perm.length_eq, length_pairEnds]
  have hE'_lt : E'.Pairwise (· < ·) := insertionSort_nodup_lt hsub_nd
  have hE'_nd : E'.Nodup := hE'_perm.nodup_iff.mpr hsub_nd
  have hsub_hlt : ∀ v ∈ pairEnds sub, v < Ω.length := fun v hv => by
    obtain ⟨p, hp, rfl | rfl⟩ := mem_pairEnds_iff.mp hv
    · exact hlt _ (mem_pairEnds_iff.mpr ⟨p, hsub_mem p hp, Or.inl rfl⟩)
    · exact hlt _ (mem_pairEnds_iff.mpr ⟨p, hsub_mem p hp, Or.inr rfl⟩)
  have hsub_pe : ∀ v ∈ pairEnds sub, v ∈ pairEnds idxPairs := fun v hv => by
    obtain ⟨p, hp, rfl | rfl⟩ := mem_pairEnds_iff.mp hv
    · exact mem_pairEnds_iff.mpr ⟨p, hsub_mem p hp, Or.inl rfl⟩
    · exact mem_pairEnds_iff.mpr ⟨p, hsub_mem p hp, Or.inr rfl⟩
  let e0 := E.getD s 0
  let e1 := E.getD (s + u - 1) 0
  let e2 := E.getD (s + u) 0
  let e3 := E.getD (if s = 0 then 2 * u - 1 else s - 1) 0
  have he0_inE' : e0 ∈ E' := hE'_perm.symm.subset he0_mem
  have he1_inE' : e1 ∈ E' := hE'_perm.symm.subset he1_mem
  have he2_inE' : e2 ∈ E' := hE'_perm.symm.subset he2_mem
  have he3_inE' : e3 ∈ E' := hE'_perm.symm.subset he3_mem
  let s' := E'.idxOf e0
  have hs'_lt_len : s' < 2 * q := by have := List.idxOf_lt_length_of_mem he0_inE'; wr_omega
  -- Unpack `hok` for `sub`.
  simp only [isCrookedSplitAt, List.all_eq_true, Bool.and_eq_true, Bool.not_eq_true',
    Bool.or_eq_false_iff, Bool.and_eq_false_iff, bne_iff_ne,
    beq_eq_false_iff_ne] at hok
  -- Count elements of `E'` in `[e0, e1]`: each `p ∈ sub` contributes EXACTLY 1 element in `[e0, e1]`!
  have hcount_A : (E'.filter fun v => decide (e0 ≤ v ∧ v ≤ e1)).length = q := by
    have hperm_f := hE'_perm.filter (fun v => decide (e0 ≤ v ∧ v ≤ e1))
    rw [hperm_f.length_eq]
    have haux : ∀ (l : List (ℕ × ℕ)), (∀ p ∈ l, decide (e0 ≤ p.1 ∧ p.1 ≤ e1) ≠ decide (e0 ≤ p.2 ∧ p.2 ≤ e1)) →
        ((pairEnds l).filter fun v => decide (e0 ≤ v ∧ v ≤ e1)).length = l.length := by
      intro l
      induction l with
      | nil => intro _; simp [pairEnds]
      | cons p ps ih =>
        intro hl
        have hp := hl p List.mem_cons_self
        have hps := ih (fun r hr => hl r (List.mem_cons_of_mem _ hr))
        simp only [pairEnds, List.flatMap_cons, List.filter_append, List.filter_cons, List.filter_nil,
          List.length_append, List.length_cons]
        cases h1 : decide (e0 ≤ p.1 ∧ p.1 ≤ e1) <;> cases h2 : decide (e0 ≤ p.2 ∧ p.2 ≤ e1) <;>
          simp_all [pairEnds] <;> wr_omega
    exact haux sub (fun p hp => (hok p (hsub_mem p hp)).1.1)
  -- Since `E'` is strictly increasing and contains `e0 ≤ e1`, the elements of `E'` in `[e0, e1]`
  -- form a contiguous interval `[s', s' + q - 1]` with `E'[s'] = e0` and `E'[s' + q - 1] = e1`!
  have hE'_in_range : ∀ t (ht : t < 2 * q), (e0 ≤ E'[t]'(by wr_omega) ∧ E'[t]'(by wr_omega) ≤ e1) ↔
      s' ≤ t ∧ t ≤ E'.idxOf e1 := by
    intro t ht
    have hidx1 : E'.idxOf e1 < 2 * q := by have := List.idxOf_lt_length_of_mem he1_inE'; wr_omega
    have hmono : ∀ a b, (ha : a < 2 * q) → (hb : b < 2 * q) →
        (E'[a]'(by wr_omega) ≤ E'[b]'(by wr_omega) ↔ a ≤ b) := by
      intro a b ha hb
      constructor
      · intro hle; by_contra hgt
        have := List.pairwise_iff_getElem.mp hE'_lt b a (by wr_omega) (by wr_omega) (by wr_omega); wr_omega
      · intro hle; rcases eq_or_lt_of_le hle with rfl | hlt'
        · exact le_rfl
        · exact le_of_lt (List.pairwise_iff_getElem.mp hE'_lt a b (by wr_omega) (by wr_omega) hlt')
    have he0_eq : E'[s']'(by wr_omega) = e0 := List.getElem_idxOf (by wr_omega)
    have he1_eq : E'[E'.idxOf e1]'(by wr_omega) = e1 := List.getElem_idxOf (by wr_omega)
    conv_lhs => rw [← he0_eq, ← he1_eq]
    rw [hmono s' t hs'_lt_len ht, hmono t (E'.idxOf e1) ht hidx1]
  have hu_ge : 4 ≤ u := by
    have h1 : (pairEnds sub).toFinset ⊆ (pairEnds idxPairs).toFinset :=
      fun v hv => List.mem_toFinset.mpr (hsub_pe v (List.mem_toFinset.mp hv))
    have h2 := Finset.card_le_card h1
    rw [List.toFinset_card_of_nodup hsub_nd, List.toFinset_card_of_nodup hnd,
      length_pairEnds, length_pairEnds] at h2
    wr_omega
  have hs'_le_idx1 : s' ≤ E'.idxOf e1 := by
    have h := (hE'_in_range s' hs'_lt_len).mp
    have he0_eq : E'[s']'(by wr_omega) = e0 := List.getElem_idxOf (by wr_omega)
    have he01 : e0 ≤ e1 := by
      dsimp only [e0, e1]
      rw [List.getD_eq_getElem E 0 (by wr_omega), List.getD_eq_getElem E 0 (by wr_omega)]
      exact le_of_lt (List.pairwise_iff_getElem.mp hE_lt s (s + u - 1) (by wr_omega) (by wr_omega) (by wr_omega))
    exact (h ⟨by rw [he0_eq], by rw [he0_eq]; exact he01⟩).2
  have hidx1_eq : E'.idxOf e1 = s' + q - 1 := by
    have hidx1_lt : E'.idxOf e1 < 2 * q := by have := List.idxOf_lt_length_of_mem he1_inE'; wr_omega
    have hfilt_len : (E'.filter fun v => decide (e0 ≤ v ∧ v ≤ e1)).length = E'.idxOf e1 + 1 - s' := by
      have hsub_fin : (E'.filter fun v => decide (e0 ≤ v ∧ v ≤ e1)).toFinset =
          (Finset.Icc s' (E'.idxOf e1)).image (fun t => E'.getD t 0) := by
        ext v; simp only [List.mem_toFinset, List.mem_filter, decide_eq_true_eq, Finset.mem_image,
          Finset.mem_Icc]
        constructor
        · rintro ⟨hv, h1, h2⟩
          obtain ⟨t, ht, rfl⟩ := List.mem_iff_getElem.mp hv
          have ht' : t < 2 * q := by wr_omega
          exact ⟨t, (hE'_in_range t ht').mp ⟨h1, h2⟩, List.getD_eq_getElem _ _ ht⟩
        · rintro ⟨t, ⟨ht1, ht2⟩, rfl⟩
          have ht' : t < 2 * q := by wr_omega
          rw [List.getD_eq_getElem _ _ (by wr_omega)]
          exact ⟨List.getElem_mem _, (hE'_in_range t ht').mpr ⟨ht1, ht2⟩⟩
      have hcard := congrArg Finset.card hsub_fin
      rw [List.toFinset_card_of_nodup (hE'_nd.filter _),
        Finset.card_image_of_injOn (fun a ha b hb heq => by
          simp only [Finset.mem_coe, Finset.mem_Icc] at ha hb
          rw [List.getD_eq_getElem _ _ (by wr_omega), List.getD_eq_getElem _ _ (by wr_omega)] at heq
          exact (List.Nodup.getElem_inj_iff hE'_nd).mp heq),
        Nat.card_Icc] at hcard
      exact hcard
    wr_omega
  have he1_lt_e2 : e1 < e2 := by
    dsimp only [e1, e2]
    rw [List.getD_eq_getElem E 0 (by wr_omega), List.getD_eq_getElem E 0 (by wr_omega)]
    exact List.pairwise_iff_getElem.mp hE_lt (s + u - 1) (s + u) (by wr_omega) (by wr_omega) (by wr_omega)
  have hidx1_lt_idx2 : E'.idxOf e1 < E'.idxOf e2 := by
    have h1 : E'.idxOf e1 < 2 * q := by have := List.idxOf_lt_length_of_mem he1_inE'; wr_omega
    have h2 : E'.idxOf e2 < 2 * q := by have := List.idxOf_lt_length_of_mem he2_inE'; wr_omega
    by_contra hge
    have hle : E'.idxOf e2 ≤ E'.idxOf e1 := by wr_omega
    have h1' : E'[E'.idxOf e1]'(by wr_omega) = e1 := List.getElem_idxOf (by wr_omega)
    have h2' : E'[E'.idxOf e2]'(by wr_omega) = e2 := List.getElem_idxOf (by wr_omega)
    rcases eq_or_lt_of_le hle with heq | hlt'
    · have : e2 = e1 := by rw [← h2', ← h1']; congr 1
      wr_omega
    · have := List.pairwise_iff_getElem.mp hE'_lt _ _ (by wr_omega) (by wr_omega) hlt'
      wr_omega
  have hs'_lt_q : s' < q := by
    have h2 : E'.idxOf e2 < 2 * q := by have := List.idxOf_lt_length_of_mem he2_inE'; wr_omega
    wr_omega
  have he2_pos : E'.getD (s' + q) 0 = e2 := by
    have hidx2_lt : E'.idxOf e2 < 2 * q := by have := List.idxOf_lt_length_of_mem he2_inE'; wr_omega
    have hno_between : ∀ v ∈ E', ¬ (e1 < v ∧ v < e2) := by
      rintro v hv ⟨h1, h2⟩
      have hvE : v ∈ E := hE_perm.symm.subset (hsub_pe v (hE'_perm.subset hv))
      obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hvE
      dsimp only [e1, e2] at h1 h2
      rw [List.getD_eq_getElem E 0 (by wr_omega)] at h1
      rw [List.getD_eq_getElem E 0 (by wr_omega)] at h2
      have hj1 : s + u - 1 < j := by
        by_contra hle; rcases eq_or_lt_of_le (show j ≤ s + u - 1 by wr_omega) with rfl | hlt'
        · wr_omega
        · have := List.pairwise_iff_getElem.mp hE_lt _ _ hj (by wr_omega) hlt'; wr_omega
      have hj2 : j < s + u := by
        by_contra hle; rcases eq_or_lt_of_le (show s + u ≤ j by wr_omega) with rfl | hlt'
        · wr_omega
        · have := List.pairwise_iff_getElem.mp hE_lt _ _ (by wr_omega) hj hlt'; wr_omega
      wr_omega
    have hidx2_eq : E'.idxOf e2 = s' + q := by
      by_contra hne
      have hgt : s' + q < E'.idxOf e2 := by wr_omega
      have hlt1 : e1 < E'[s' + q]'(by wr_omega) := by
        have := List.pairwise_iff_getElem.mp hE'_lt (E'.idxOf e1) (s' + q) (by wr_omega) (by wr_omega) (by wr_omega)
        rwa [List.getElem_idxOf (by wr_omega)] at this
      have hlt2 : E'[s' + q]'(by wr_omega) < e2 := by
        have := List.pairwise_iff_getElem.mp hE'_lt (s' + q) (E'.idxOf e2) (by wr_omega) (by wr_omega) hgt
        rwa [List.getElem_idxOf (by wr_omega)] at this
      exact hno_between _ (List.getElem_mem _) ⟨hlt1, hlt2⟩
    rw [List.getD_eq_getElem _ _ (by wr_omega)]
    have hget : E'[E'.idxOf e2]'(by wr_omega) = e2 := List.getElem_idxOf (by wr_omega)
    rw [← hget]; congr 1; exact hidx2_eq.symm
  have he3_pos : E'.getD (if s' = 0 then 2 * q - 1 else s' - 1) 0 = e3 := by
    have hidx3_lt : E'.idxOf e3 < 2 * q := by have := List.idxOf_lt_length_of_mem he3_inE'; wr_omega
    split_ifs with hs'0
    · have hs0 : s = 0 := by
        by_contra hsne
        have he3_lt_e0 : e3 < e0 := by
          dsimp only [e3, e0]; simp only [hsne, ↓reduceIte]
          rw [List.getD_eq_getElem E 0 (by wr_omega), List.getD_eq_getElem E 0 (by wr_omega)]
          exact List.pairwise_iff_getElem.mp hE_lt (s - 1) s (by wr_omega) (by wr_omega) (by wr_omega)
        have hle0 : E'[0]'(by wr_omega) ≤ e3 := by
          rcases Nat.eq_zero_or_pos (E'.idxOf e3) with h0 | hpos
          · have h3 : E'[E'.idxOf e3]'(by wr_omega) = e3 := List.getElem_idxOf (by wr_omega)
            have h03 : E'[0]'(by wr_omega) = e3 := by rw [← h3]; congr 1; exact h0.symm
            wr_omega
          · have := List.pairwise_iff_getElem.mp hE'_lt 0 (E'.idxOf e3) (by wr_omega) (by wr_omega) hpos
            rw [List.getElem_idxOf (by wr_omega)] at this; exact le_of_lt this
        have h0_eq : E'[0]'(by wr_omega) = e0 := by
          have hs0' : E'[s']'(by wr_omega) = e0 := List.getElem_idxOf (by wr_omega)
          rw [← hs0']; congr 1; exact hs'0.symm
        wr_omega
      have hmax : ∀ v ∈ E', v ≤ e3 := by
        intro v hv
        have hvE : v ∈ E := hE_perm.symm.subset (hsub_pe v (hE'_perm.subset hv))
        obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hvE
        dsimp only [e3]; simp only [hs0, ↓reduceIte]
        rw [List.getD_eq_getElem E 0 (by wr_omega)]
        rcases eq_or_lt_of_le (show j ≤ 2 * u - 1 by wr_omega) with rfl | hlt'
        · exact le_rfl
        · exact le_of_lt (List.pairwise_iff_getElem.mp hE_lt j (2 * u - 1) hj (by wr_omega) hlt')
      have hidx3_eq : E'.idxOf e3 = 2 * q - 1 := by
        by_contra hne
        have hlt' := List.pairwise_iff_getElem.mp hE'_lt (E'.idxOf e3) (2 * q - 1) (by wr_omega) (by wr_omega) (by wr_omega)
        rw [List.getElem_idxOf (by wr_omega)] at hlt'
        have := hmax _ (List.getElem_mem (show 2 * q - 1 < E'.length by wr_omega))
        wr_omega
      rw [List.getD_eq_getElem _ _ (by wr_omega)]
      have h3 : E'[E'.idxOf e3]'(by wr_omega) = e3 := List.getElem_idxOf (by wr_omega)
      rw [← h3]; congr 1; exact hidx3_eq.symm
    · have hsne : s ≠ 0 := by
        intro hs0
        have h0_lt : E'[0]'(by wr_omega) < e0 := by
          have := List.pairwise_iff_getElem.mp hE'_lt 0 s' (by wr_omega) (by wr_omega) (by wr_omega)
          rwa [List.getElem_idxOf (by wr_omega)] at this
        have hvE : E'[0]'(by wr_omega) ∈ E := hE_perm.symm.subset (hsub_pe _ (hE'_perm.subset (List.getElem_mem _)))
        obtain ⟨j, hj, hj_eq⟩ := List.mem_iff_getElem.mp hvE
        have hs0_eq : e0 = E[0]'(by wr_omega) := by
          dsimp only [e0]; rw [List.getD_eq_getElem E 0 (by wr_omega)]; congr 1
        rw [hs0_eq, ← hj_eq] at h0_lt
        rcases Nat.eq_zero_or_pos j with rfl | hpos
        · wr_omega
        · have := List.pairwise_iff_getElem.mp hE_lt 0 j (by wr_omega) hj hpos; wr_omega
      have he3_lt_e0 : e3 < e0 := by
        dsimp only [e3, e0]; simp only [hsne, ↓reduceIte]
        rw [List.getD_eq_getElem E 0 (by wr_omega), List.getD_eq_getElem E 0 (by wr_omega)]
        exact List.pairwise_iff_getElem.mp hE_lt (s - 1) s (by wr_omega) (by wr_omega) (by wr_omega)
      have hno_between : ∀ v ∈ E', ¬ (e3 < v ∧ v < e0) := by
        rintro v hv ⟨h1, h2⟩
        have hvE : v ∈ E := hE_perm.symm.subset (hsub_pe v (hE'_perm.subset hv))
        obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hvE
        dsimp only [e3, e0] at h1 h2; simp only [hsne, ↓reduceIte] at h1
        rw [List.getD_eq_getElem E 0 (by wr_omega)] at h1
        rw [List.getD_eq_getElem E 0 (by wr_omega)] at h2
        have hj1 : s - 1 < j := by
          by_contra hle; rcases eq_or_lt_of_le (show j ≤ s - 1 by wr_omega) with rfl | hlt'
          · wr_omega
          · have := List.pairwise_iff_getElem.mp hE_lt _ _ hj (by wr_omega) hlt'; wr_omega
        have hj2 : j < s := by
          by_contra hle; rcases eq_or_lt_of_le (show s ≤ j by wr_omega) with rfl | hlt'
          · wr_omega
          · have := List.pairwise_iff_getElem.mp hE_lt _ _ (by wr_omega) hj hlt'; wr_omega
        wr_omega
      have hidx3_lt_s' : E'.idxOf e3 < s' := by
        by_contra hge; rcases eq_or_lt_of_le (show s' ≤ E'.idxOf e3 by wr_omega) with heq | hlt'
        · have h0 : E'[s']'(by wr_omega) = e0 := List.getElem_idxOf (by wr_omega)
          have h3 : E'[E'.idxOf e3]'(by wr_omega) = e3 := List.getElem_idxOf (by wr_omega)
          have : e0 = e3 := by rw [← h0, ← h3]; congr 1
          wr_omega
        · have := List.pairwise_iff_getElem.mp hE'_lt s' (E'.idxOf e3) (by wr_omega) (by wr_omega) hlt'
          rw [List.getElem_idxOf (by wr_omega), List.getElem_idxOf (by wr_omega)] at this; wr_omega
      have hidx3_eq : E'.idxOf e3 = s' - 1 := by
        by_contra hne
        have hlt1 : e3 < E'[s' - 1]'(by wr_omega) := by
          have := List.pairwise_iff_getElem.mp hE'_lt (E'.idxOf e3) (s' - 1) (by wr_omega) (by wr_omega) (by wr_omega)
          rwa [List.getElem_idxOf (by wr_omega)] at this
        have hlt2 : E'[s' - 1]'(by wr_omega) < e0 := by
          have := List.pairwise_iff_getElem.mp hE'_lt (s' - 1) s' (by wr_omega) (by wr_omega) (by wr_omega)
          rwa [List.getElem_idxOf (by wr_omega)] at this
        exact hno_between _ (List.getElem_mem _) ⟨hlt1, hlt2⟩
      rw [List.getD_eq_getElem _ _ (by wr_omega)]
      have h3 : E'[E'.idxOf e3]'(by wr_omega) = e3 := List.getElem_idxOf (by wr_omega)
      rw [← h3]; congr 1; exact hidx3_eq.symm
  -- Apply `isCrookedPairing_of_isCrookedSplitAt` at `s'`!
  apply isCrookedPairing_of_isCrookedSplitAt hΩ (by wr_omega) hsub_nd hsub_hlt hs'_lt_q
  simp only [isCrookedSplitAt, List.all_eq_true, Bool.and_eq_true, Bool.not_eq_true',
    Bool.or_eq_false_iff, Bool.and_eq_false_iff, bne_iff_ne,
    beq_eq_false_iff_ne]
  have he0_pos : E'.getD s' 0 = e0 := by
    rw [List.getD_eq_getElem _ _ (by wr_omega)]; exact List.getElem_idxOf (by wr_omega)
  have he1_pos : E'.getD (s' + q - 1) 0 = e1 := by
    rw [List.getD_eq_getElem _ _ (by wr_omega)]
    have h1 : E'[E'.idxOf e1]'(by wr_omega) = e1 := List.getElem_idxOf (by wr_omega)
    rw [← h1]; congr 1; exact hidx1_eq.symm
  rw [he0_pos, he1_pos, he2_pos, he3_pos]
  exact fun p hp => hok p (hsub_mem p hp)

/-- Decidable cyclic-between test on society vertex positions `< n`. -/
@[expose] public def betweenPos (x y z : ℕ) : Bool :=
  if x < y then decide (x < z ∧ z < y) else decide (x < z ∨ z < y)

/-- Decidable crossing test on two pairs of society vertex positions `< n`. -/
@[expose] public def crossesPos (a b c d : ℕ) : Bool :=
  (betweenPos a b c && betweenPos b a d) || (betweenPos a b d && betweenPos b a c)

public theorem betweenPos_eq_true_iff (x y z : ℕ) :
    betweenPos x y z = true ↔ CyclicBetween x y z := by
  unfold betweenPos CyclicBetween
  split_ifs <;> simp

public theorem crossesPos_eq_true_iff {Ω : List ℕ} (hΩ : Ω.Nodup)
    {a b c d : ℕ} (ha : a < Ω.length) (hb : b < Ω.length) (hc : c < Ω.length) (hd : d < Ω.length) :
    crossesPos a b c d = true ↔
      Crosses Ω (Ω.getD a 0) (Ω.getD b 0) (Ω.getD c 0) (Ω.getD d 0) := by
  unfold crossesPos Crosses
  simp only [Bool.or_eq_true, Bool.and_eq_true, betweenPos_eq_true_iff,
    List.getD_eq_getElem _ _ ha, List.getD_eq_getElem _ _ hb,
    List.getD_eq_getElem _ _ hc, List.getD_eq_getElem _ _ hd,
    List.Nodup.idxOf_getElem hΩ]

/-- Helper: if `(c, d)` crosses `(a, b)` and `x` is fresh (distinct from `a, b, c, d`), then
`(c, d)` crosses either `(a, x)` or `(x, b)`. -/
public theorem crossesPos_split_half {a b c d x : ℕ}
    (hab : a ≠ b) (hxa : x ≠ a) (hxb : x ≠ b) (hxc : x ≠ c) (hxd : x ≠ d)
    (hcr : crossesPos a b c d = true) :
    crossesPos a x c d = true ∨ crossesPos x b c d = true := by
  unfold crossesPos at hcr ⊢
  simp only [Bool.or_eq_true, Bool.and_eq_true, betweenPos_eq_true_iff] at hcr ⊢
  unfold CyclicBetween at hcr ⊢
  split_ifs at hcr ⊢ <;> wr_omega

/-- Helper: any family consisting of a base chord `(p1, p2)` and `m ≥ 1` chords each crossing
`(p1, p2)` (with pairwise distinct endpoints `< Ω.length`) is a crooked pairing on `Ω`! -/
public theorem isCrookedPairing_of_all_cross_base {Ω : List ℕ} (hΩ : Ω.Nodup)
    {p1 p2 : ℕ} {rest : List (ℕ × ℕ)} (hm : 1 ≤ rest.length)
    (hnd : (pairEnds ((p1, p2) :: rest)).Nodup)
    (hlt : ∀ v ∈ pairEnds ((p1, p2) :: rest), v < Ω.length)
    (hcross : ∀ r ∈ rest, crossesPos p1 p2 r.1 r.2 = true) :
    IsCrookedPairing Ω (mapSitePairs Ω ((p1, p2) :: rest)) := by
  classical
  have hp1_lt : p1 < Ω.length := hlt p1 (by simp [pairEnds])
  have hp2_lt : p2 < Ω.length := hlt p2 (by simp [pairEnds])
  have hp12 : p1 ≠ p2 := by
    have := List.nodup_cons.mp hnd; intro h; subst h; exact this.1 (by simp)
  let Ω' := Ω.rotate p1
  have hΩ' : Ω'.Nodup := List.nodup_rotate.mpr hΩ
  have hlenΩ' : Ω'.length = Ω.length := List.length_rotate Ω p1
  let t := Ω'.idxOf (Ω.getD p2 0)
  have hidx_rot : ∀ c (hc : c < Ω.length),
      Ω'.idxOf (Ω.getD c 0) = (c + Ω.length - p1) % Ω.length := by
    intro c hc
    rw [List.getD_eq_getElem _ _ hc, CyclicSublist.idxOf_rotate hΩ p1 (List.getElem_mem hc),
      List.Nodup.idxOf_getElem hΩ c hc, Nat.mod_eq_of_lt hp1_lt]
    congr 1; wr_omega
  have hp1_idx : Ω'.idxOf (Ω.getD p1 0) = 0 := by
    rw [hidx_rot p1 hp1_lt, show p1 + Ω.length - p1 = Ω.length by wr_omega, Nat.mod_self]
  have ht_pos : 0 < t := by
    dsimp only [t]; rw [hidx_rot p2 hp2_lt]
    by_cases h : p1 < p2
    · have : p2 + Ω.length - p1 = (p2 - p1) + Ω.length := by wr_omega
      rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by wr_omega)]; wr_omega
    · rw [Nat.mod_eq_of_lt (by wr_omega)]; wr_omega
  have ht_lt : t < Ω.length := by
    dsimp only [t]; rw [hidx_rot p2 hp2_lt]; exact Nat.mod_lt _ (by wr_omega)
  have hbetween_lt_t : ∀ c (hc : c < Ω.length),
      CyclicBetween p1 p2 c ↔ 0 < Ω'.idxOf (Ω.getD c 0) ∧ Ω'.idxOf (Ω.getD c 0) < t := by
    intro c hc
    rw [cyclicBetween_iff_mod hp1_lt hp2_lt hc hp12, hidx_rot c hc]
    dsimp only [t]; rw [hidx_rot p2 hp2_lt]
  have hbetween_gt_t : ∀ c (hc : c < Ω.length),
      CyclicBetween p2 p1 c ↔ t < Ω'.idxOf (Ω.getD c 0) := by
    intro c hc
    rw [hidx_rot c hc]
    dsimp only [t]; rw [hidx_rot p2 hp2_lt]
    have hne_c : c ≠ p1 → c ≠ p2 → (CyclicBetween p2 p1 c ↔ ¬ CyclicBetween p1 p2 c) := fun h1 h2 =>
      cyclicBetween_not_symm hp12.symm h2 h1
    by_cases h1 : c = p1
    · rw [h1]; simp [cyclicBetween_irrefl_right, show p1 + Ω.length - p1 = Ω.length by wr_omega]
    · by_cases h2 : c = p2
      · rw [h2]; simp [cyclicBetween_irrefl_left]
      · rw [hne_c h1 h2, cyclicBetween_iff_mod hp1_lt hp2_lt hc hp12]
        have hpos_c : 0 < (c + Ω.length - p1) % Ω.length := by
          by_cases hlt' : p1 < c
          · have : c + Ω.length - p1 = (c - p1) + Ω.length := by wr_omega
            rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by wr_omega)]; wr_omega
          · rw [Nat.mod_eq_of_lt (by wr_omega)]; wr_omega
        have hne_mod : (c + Ω.length - p1) % Ω.length ≠ (p2 + Ω.length - p1) % Ω.length := by
          intro heq
          rw [← hidx_rot c hc, ← hidx_rot p2 hp2_lt] at heq
          have hmemc : Ω.getD c 0 ∈ Ω' := List.mem_rotate.mpr (by rw [List.getD_eq_getElem _ _ hc]; exact List.getElem_mem hc)
          have hmem2 : Ω.getD p2 0 ∈ Ω' := List.mem_rotate.mpr (by rw [List.getD_eq_getElem _ _ hp2_lt]; exact List.getElem_mem hp2_lt)
          have hveq : Ω.getD c 0 = Ω.getD p2 0 := by
            have h1' := List.getElem_idxOf (List.idxOf_lt_length_of_mem hmemc)
            have h2' := List.getElem_idxOf (List.idxOf_lt_length_of_mem hmem2)
            simp_all
          rw [List.getD_eq_getElem _ _ hc, List.getD_eq_getElem _ _ hp2_lt] at hveq
          exact h2 ((List.Nodup.getElem_inj_iff hΩ).mp hveq)
        wr_omega
  -- Filter `Ω'.take t` and `Ω'.drop t` onto `pairEnds (mapSitePairs Ω ((p1, p2) :: rest))`!
  wr_set pairs := mapSitePairs Ω ((p1, p2) :: rest)
  have hpe_nd : (pairEnds pairs).Nodup := pairEnds_mapSitePairs_nodup hΩ hnd hlt
  let L := (Ω'.take t).filter fun v => decide (v ∈ pairEnds pairs)
  let R := (Ω'.drop t).filter fun v => decide (v ∈ pairEnds pairs)
  have hLR_cyc : CyclicSublist (L ++ R) Ω :=
    ⟨p1, show (L ++ R).Sublist Ω' by rw [← List.take_append_drop t Ω']; exact List.filter_sublist.append List.filter_sublist⟩
  have hLR_nd : (L ++ R).Nodup := hLR_cyc.nodup hΩ
  have hL_mem : ∀ c (hc : c < Ω.length),
      Ω.getD c 0 ∈ L ↔ c ∈ pairEnds ((p1, p2) :: rest) ∧ Ω'.idxOf (Ω.getD c 0) < t := by
    intro c hc
    have hmemΩ' : Ω.getD c 0 ∈ Ω' := List.mem_rotate.mpr (by rw [List.getD_eq_getElem _ _ hc]; exact List.getElem_mem hc)
    have hpe_iff : Ω.getD c 0 ∈ pairEnds pairs ↔ c ∈ pairEnds ((p1, p2) :: rest) := by
      simp only [pairs, pairEnds_mapSitePairs, List.mem_map]
      constructor
      · rintro ⟨c', hc', heq⟩
        have hc'lt := hlt c' hc'
        rw [List.getD_eq_getElem _ _ hc'lt, List.getD_eq_getElem _ _ hc] at heq
        rwa [← (List.Nodup.getElem_inj_iff hΩ).mp heq]
      · exact fun hc' => ⟨c, hc', rfl⟩
    simp only [L, List.mem_filter, decide_eq_true_eq, hpe_iff]
    constructor
    · rintro ⟨htake, hcpe⟩
      refine ⟨hcpe, ?_⟩
      obtain ⟨j, hj, hj_eq⟩ := List.mem_iff_getElem.mp htake
      have hlen_t : (Ω'.take t).length = t := by rw [List.length_take, hlenΩ']; wr_omega
      rw [List.getElem_take] at hj_eq
      rw [← hj_eq, List.Nodup.idxOf_getElem hΩ' j (by wr_omega)]; wr_omega
    · rintro ⟨hcpe, hlt_t⟩
      refine ⟨?_, hcpe⟩
      have hj : Ω'.idxOf (Ω.getD c 0) < (Ω'.take t).length := by rw [List.length_take, hlenΩ']; wr_omega
      have hget : (Ω'.take t)[Ω'.idxOf (Ω.getD c 0)]'hj = Ω.getD c 0 := by
        rw [List.getElem_take, List.getElem_idxOf]
      exact hget ▸ List.getElem_mem hj
  have hR_mem : ∀ c (hc : c < Ω.length),
      Ω.getD c 0 ∈ R ↔ c ∈ pairEnds ((p1, p2) :: rest) ∧ t ≤ Ω'.idxOf (Ω.getD c 0) := by
    intro c hc
    have hmemΩ' : Ω.getD c 0 ∈ Ω' := List.mem_rotate.mpr (by rw [List.getD_eq_getElem _ _ hc]; exact List.getElem_mem hc)
    have hpe_iff : Ω.getD c 0 ∈ pairEnds pairs ↔ c ∈ pairEnds ((p1, p2) :: rest) := by
      simp only [pairs, pairEnds_mapSitePairs, List.mem_map]
      constructor
      · rintro ⟨c', hc', heq⟩
        have hc'lt := hlt c' hc'
        rw [List.getD_eq_getElem _ _ hc'lt, List.getD_eq_getElem _ _ hc] at heq
        rwa [← (List.Nodup.getElem_inj_iff hΩ).mp heq]
      · exact fun hc' => ⟨c, hc', rfl⟩
    simp only [R, List.mem_filter, decide_eq_true_eq, hpe_iff]
    constructor
    · rintro ⟨hdrop, hcpe⟩
      refine ⟨hcpe, ?_⟩
      obtain ⟨j, hj, hj_eq⟩ := List.mem_iff_getElem.mp hdrop
      rw [List.length_drop, hlenΩ'] at hj
      rw [List.getElem_drop] at hj_eq
      rw [← hj_eq, List.Nodup.idxOf_getElem hΩ' (t + j) (by wr_omega)]; wr_omega
    · rintro ⟨hcpe, hge_t⟩
      refine ⟨?_, hcpe⟩
      have hvi : Ω'.idxOf (Ω.getD c 0) < Ω'.length := List.idxOf_lt_length_of_mem hmemΩ'
      have hj : Ω'.idxOf (Ω.getD c 0) - t < (Ω'.drop t).length := by rw [List.length_drop]; wr_omega
      have hget : (Ω'.drop t)[Ω'.idxOf (Ω.getD c 0) - t]'hj = Ω.getD c 0 := by
        rw [List.getElem_drop]
        have hidx : t + (Ω'.idxOf (Ω.getD c 0) - t) = Ω'.idxOf (Ω.getD c 0) := by wr_omega
        simp only [hidx, List.getElem_idxOf]
      exact hget ▸ List.getElem_mem hj
  -- Every pair in `pairs` has one end in `L` and one end in `R`!
  have hsplit_LR : ∀ q ∈ pairs, (q.1 ∈ L ∧ q.2 ∈ R) ∨ (q.1 ∈ R ∧ q.2 ∈ L) := by
    intro q hq
    obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hq
    rcases List.mem_cons.mp hr with rfl | hr'
    · left
      exact ⟨(hL_mem p1 hp1_lt).mpr ⟨by simp [pairEnds], by wr_omega⟩,
        (hR_mem p2 hp2_lt).mpr ⟨by simp [pairEnds], le_rfl⟩⟩
    · have hr1 := hlt r.1 (mem_pairEnds_iff.mpr ⟨r, hr, Or.inl rfl⟩)
      have hr2 := hlt r.2 (mem_pairEnds_iff.mpr ⟨r, hr, Or.inr rfl⟩)
      have hcr := hcross r hr'
      simp only [crossesPos, Bool.or_eq_true, Bool.and_eq_true, betweenPos_eq_true_iff] at hcr
      rcases hcr with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · left
        have h1' := (hbetween_lt_t r.1 hr1).mp h1
        have h2' := (hbetween_gt_t r.2 hr2).mp h2
        exact ⟨(hL_mem r.1 hr1).mpr ⟨mem_pairEnds_iff.mpr ⟨r, hr, Or.inl rfl⟩, h1'.2⟩,
          (hR_mem r.2 hr2).mpr ⟨mem_pairEnds_iff.mpr ⟨r, hr, Or.inr rfl⟩, le_of_lt h2'⟩⟩
      · right
        have h1' := (hbetween_lt_t r.2 hr2).mp h1
        have h2' := (hbetween_gt_t r.1 hr1).mp h2
        exact ⟨(hR_mem r.1 hr1).mpr ⟨mem_pairEnds_iff.mpr ⟨r, hr, Or.inl rfl⟩, le_of_lt h2'⟩,
          (hL_mem r.2 hr2).mpr ⟨mem_pairEnds_iff.mpr ⟨r, hr, Or.inr rfl⟩, h1'.2⟩⟩
  -- `L[0] = Ω.getD p1 0` and `R[0] = Ω.getD p2 0`!
  have hL0 : ∃ h : 0 < L.length, L[0]'h = Ω.getD p1 0 := by
    have h0_mem : Ω.getD p1 0 ∈ L := (hL_mem p1 hp1_lt).mpr ⟨by simp [pairEnds], by wr_omega⟩
    have hne : 0 < L.length := List.length_pos_of_mem h0_mem
    refine ⟨hne, ?_⟩
    have hL0_take : L[0]'hne ∈ Ω'.take t := (List.mem_filter.mp (List.getElem_mem hne)).1
    have hpw : L.Pairwise (fun x y => Ω'.idxOf x < Ω'.idxOf y) := by
      have hΩ'pw : Ω'.Pairwise (fun x y => Ω'.idxOf x < Ω'.idxOf y) := by
        rw [List.pairwise_iff_getElem]
        intro a b ha hb hab
        rw [List.Nodup.idxOf_getElem hΩ' a ha, List.Nodup.idxOf_getElem hΩ' b hb]; exact hab
      exact hΩ'pw.sublist (List.filter_sublist.trans (List.take_sublist t Ω'))
    obtain ⟨j, hj, hj_eq⟩ := List.mem_iff_getElem.mp h0_mem
    cases j with
    | zero => exact hj_eq
    | succ j' =>
      have := List.pairwise_iff_getElem.mp hpw 0 (j' + 1) hne hj (by wr_omega)
      rw [hj_eq, hp1_idx] at this; wr_omega
  have hR0 : ∃ h : 0 < R.length, R[0]'h = Ω.getD p2 0 := by
    have h0_mem : Ω.getD p2 0 ∈ R := (hR_mem p2 hp2_lt).mpr ⟨by simp [pairEnds], le_rfl⟩
    have hne : 0 < R.length := List.length_pos_of_mem h0_mem
    refine ⟨hne, ?_⟩
    have hpw : R.Pairwise (fun x y => Ω'.idxOf x < Ω'.idxOf y) := by
      have hΩ'pw : Ω'.Pairwise (fun x y => Ω'.idxOf x < Ω'.idxOf y) := by
        rw [List.pairwise_iff_getElem]
        intro a b ha hb hab
        rw [List.Nodup.idxOf_getElem hΩ' a ha, List.Nodup.idxOf_getElem hΩ' b hb]; exact hab
      exact hΩ'pw.sublist (List.filter_sublist.trans (List.drop_sublist t Ω'))
    obtain ⟨j, hj, hj_eq⟩ := List.mem_iff_getElem.mp h0_mem
    cases j with
    | zero => exact hj_eq
    | succ j' =>
      have hlt' := List.pairwise_iff_getElem.mp hpw 0 (j' + 1) hne hj (by wr_omega)
      rw [hj_eq] at hlt'
      have hge_t : t ≤ Ω'.idxOf (R[0]'hne) := by
        have hdrop := (List.mem_filter.mp (List.getElem_mem hne)).1
        obtain ⟨k, hk, hk_eq⟩ := List.mem_iff_getElem.mp hdrop
        rw [List.length_drop, hlenΩ'] at hk
        rw [List.getElem_drop] at hk_eq
        rw [← hk_eq, List.Nodup.idxOf_getElem hΩ' (t + k) (by wr_omega)]; wr_omega
      wr_omega
  -- Now prove `IsTwoBankPairing` and `IsCrookedPairs` directly!
  obtain ⟨A, B, hA, hB, hAB_disj, hsubA, hsubB⟩ := CyclicSublist.exists_disjoint_segments hΩ hLR_cyc
  have htb : IsTwoBankPairing Ω pairs :=
    ⟨hpe_nd, A, B, hA, hB, hAB_disj, fun q hq => by
      rcases hsplit_LR q hq with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact Or.inl ⟨hsubA _ h1, hsubB _ h2⟩
      · exact Or.inr ⟨hsubB _ h1, hsubA _ h2⟩⟩
  refine ⟨htb, ?_⟩
  -- For crookedness: `L` and `R` both have length `1 + rest.length ≥ 2`, `L[0] = Ω[p1]` is paired with
  -- `R[0] = Ω[p2]`, so NO pair can connect `{L[0], R[last]}` or `{L[last], R[0]}`!
  -- Check `ConsecutiveIn Ω (pairEnds pairs) q.1 q.2` via `L ++ R` (which is a `CyclicSublist` of `Ω`
  -- containing the exact same elements as `pairEnds pairs`)!
  have hLR_eq_pe : ∀ v, v ∈ L ++ R ↔ v ∈ pairEnds pairs := by
    intro v
    constructor
    · intro hv
      rcases List.mem_append.mp hv with h | h
      · exact of_decide_eq_true (List.mem_filter.mp h).2
      · exact of_decide_eq_true (List.mem_filter.mp h).2
    · intro hv
      obtain ⟨q, hq, rfl | rfl⟩ := mem_pairEnds_iff.mp hv
      · rcases hsplit_LR q hq with ⟨h1, _⟩ | ⟨h1, _⟩
        · exact List.mem_append_left _ h1
        · exact List.mem_append_right _ h1
      · rcases hsplit_LR q hq with ⟨_, h2⟩ | ⟨_, h2⟩
        · exact List.mem_append_right _ h2
        · exact List.mem_append_left _ h2
  have hLR_len : (L ++ R).length = 2 * pairs.length := by
    have hperm : (L ++ R).Perm (pairEnds pairs) := (List.perm_ext_iff_of_nodup hLR_nd hpe_nd).mpr hLR_eq_pe
    rw [hperm.length_eq, length_pairEnds]
  -- Moreover `L.length = pairs.length` and `R.length = pairs.length` (from 1 end per boundary per
  -- pair).
  have hL_len : L.length = pairs.length := by
    have haux : ∀ (l : List (ℕ × ℕ)), (pairEnds l).Nodup →
        (∀ q ∈ l, (q.1 ∈ L ∧ q.2 ∈ R) ∨ (q.1 ∈ R ∧ q.2 ∈ L)) →
        ((pairEnds l).filter fun v => decide (v ∈ L)).length = l.length := by
      intro l
      induction l with
      | nil => intro _ _; simp [pairEnds]
      | cons q qs ih =>
        intro hnd_l hsp
        have hq := hsp q List.mem_cons_self
        have hqs := ih ((List.nodup_append.mp hnd_l).2.1) (fun r hr => hsp r (List.mem_cons_of_mem _ hr))
        have hdisjLR : ∀ x ∈ L, x ∉ R := fun x hx1 hx2 => (List.nodup_append.mp hLR_nd).2.2 x hx1 x hx2 rfl
        simp only [pairEnds, List.flatMap_cons, List.filter_append, List.filter_cons, List.filter_nil,
          List.length_append, List.length_cons]
        rcases hq with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · have h2' : q.2 ∉ L := fun h => hdisjLR q.2 h h2
          simp [h1, h2', pairEnds] at hqs ⊢; wr_omega
        · have h1' : q.1 ∉ L := fun h => hdisjLR q.1 h h1
          simp [h1', h2, pairEnds] at hqs ⊢; wr_omega
    have hperm_L : L.Perm ((pairEnds pairs).filter fun v => decide (v ∈ L)) := by
      refine (List.perm_ext_iff_of_nodup (List.nodup_append.mp hLR_nd).1 (hpe_nd.filter _)).mpr fun v => ?_
      simp only [List.mem_filter, decide_eq_true_eq]
      exact ⟨fun hv => ⟨(hLR_eq_pe v).mp (List.mem_append_left _ hv), hv⟩, fun h => h.2⟩
    rw [hperm_L.length_eq, haux pairs hpe_nd hsplit_LR]
  have hR_len : R.length = pairs.length := by rw [List.length_append] at hLR_len; wr_omega
  -- Now prove `IsCrookedPairs Ω pairs`!
  intro q hq hcons
  have hcons_LR : ConsecutiveIn (L ++ R) (L ++ R) q.1 q.2 := by
    have hq1 : q.1 ∈ L ++ R := (hLR_eq_pe _).mpr (mem_pairEnds_iff.mpr ⟨q, hq, Or.inl rfl⟩)
    have hq2 : q.2 ∈ L ++ R := (hLR_eq_pe _).mpr (mem_pairEnds_iff.mpr ⟨q, hq, Or.inr rfl⟩)
    have h1 : ConsecutiveIn Ω (L ++ R) q.1 q.2 := by
      unfold ConsecutiveIn at hcons ⊢; simpa only [hLR_eq_pe] using hcons
    exact (hLR_cyc.consecutiveIn_iff hΩ (fun _ => Iff.rfl) hq1 hq2).mp h1
  -- In `L ++ R`, two elements from `L` and `R` are consecutive ONLY at the two gaps
  -- `{L[0], R[R.length - 1]}` or `{L[L.length - 1], R[0]}`!
  have hlen_p : 2 ≤ pairs.length := by simp [pairs, mapSitePairs]; wr_omega
  obtain ⟨hL0_pos, hL0_eq⟩ := hL0
  obtain ⟨hR0_pos, hR0_eq⟩ := hR0
  have hgap_only : ∀ u ∈ L, ∀ v ∈ R, ConsecutiveIn (L ++ R) (L ++ R) u v →
      (u = L[0]'hL0_pos ∧ v = R[R.length - 1]'(by wr_omega)) ∨
      (u = L[L.length - 1]'(by wr_omega) ∧ v = R[0]'hR0_pos) := by
    intro u hu v hv hc
    obtain ⟨iu, hiu, rfl⟩ := List.mem_iff_getElem.mp hu
    obtain ⟨iv, hiv, rfl⟩ := List.mem_iff_getElem.mp hv
    have hu_idx : (L ++ R).idxOf (L[iu]'hiu) = iu := by
      have hget : (L ++ R)[iu]'(by rw [List.length_append]; wr_omega) = L[iu]'hiu := List.getElem_append_left hiu
      rw [← hget, List.Nodup.idxOf_getElem hLR_nd]
    have hv_idx : (L ++ R).idxOf (R[iv]'hiv) = L.length + iv := by
      have hget : (L ++ R)[L.length + iv]'(by rw [List.length_append]; wr_omega) = R[iv]'hiv := by
        simp [List.getElem_append_right (Nat.le_add_right _ _)]
      rw [← hget, List.Nodup.idxOf_getElem hLR_nd]
    rcases hc with hc1 | hc2
    · -- No element of `L ++ R` between `iu` and `L.length + iv` → `iu = L.length - 1` and `iv = 0`!
      right
      have hmid : ∀ w, iu < w → w < L.length + iv → False := fun w hw1 hw2 => by
        have hw_lt : w < (L ++ R).length := by rw [List.length_append]; wr_omega
        have := hc1 ((L ++ R)[w]'hw_lt) (List.getElem_mem hw_lt)
        rw [hu_idx, hv_idx, List.Nodup.idxOf_getElem hLR_nd] at this
        unfold CyclicBetween at this; split_ifs at this <;> wr_omega
      have hiu_eq : iu = L.length - 1 := by by_contra hne; exact hmid (iu + 1) (by wr_omega) (by wr_omega)
      have hiv_eq : iv = 0 := by by_contra hne; exact hmid L.length (by wr_omega) (by wr_omega)
      subst hiu_eq; subst hiv_eq; exact ⟨rfl, rfl⟩
    · -- No element of `L ++ R` between `L.length + iv` and `iu` → `iu = 0` and `iv = R.length - 1`!
      left
      have hmid : ∀ w, w < (L ++ R).length → (L.length + iv < w ∨ w < iu) → False := fun w hw hcond => by
        have := hc2 ((L ++ R)[w]'hw) (List.getElem_mem hw)
        rw [hu_idx, hv_idx, List.Nodup.idxOf_getElem hLR_nd] at this
        unfold CyclicBetween at this; split_ifs at this <;> wr_omega
      have hiu_eq : iu = 0 := by by_contra hne; exact hmid 0 (by rw [List.length_append]; wr_omega) (Or.inr (by wr_omega))
      have hiv_eq : iv = R.length - 1 := by
        by_contra hne; exact hmid (L.length + iv + 1) (by rw [List.length_append]; wr_omega) (Or.inl (by wr_omega))
      subst hiu_eq; subst hiv_eq; exact ⟨rfl, rfl⟩
  -- Neither gap pair can belong to `pairs`, because `(L[0], R[0]) = (Ω[p1], Ω[p2])` is in `pairs` and
  -- `L[0] ≠ L[L.length - 1]`, `R[0] ≠ R[R.length - 1]`, while `(pairEnds pairs).Nodup`!
  have hnot_gap : ∀ u v, (u = L[0]'hL0_pos ∧ v = R[R.length - 1]'(by wr_omega)) ∨
      (u = L[L.length - 1]'(by wr_omega) ∧ v = R[0]'hR0_pos) →
      (u, v) ∉ pairs ∧ (v, u) ∉ pairs := by
    intro u v hgap
    have hL_ne : L[0]'hL0_pos ≠ L[L.length - 1]'(by wr_omega) := fun h => by
      have := (List.Nodup.getElem_inj_iff (List.nodup_append.mp hLR_nd).1).mp h; wr_omega
    have hR_ne : R[0]'hR0_pos ≠ R[R.length - 1]'(by wr_omega) := fun h => by
      have := (List.Nodup.getElem_inj_iff (List.nodup_append.mp hLR_nd).2.1).mp h; wr_omega
    have hLR_disj : ∀ x ∈ L, ∀ y ∈ R, x ≠ y := (List.nodup_append.mp hLR_nd).2.2
    have h0_pair : pairs[0]'(by simp [pairs, mapSitePairs]) = (L[0]'hL0_pos, R[0]'hR0_pos) := by
      simp [pairs, mapSitePairs, hL0_eq, hR0_eq]
    have hpw := List.pairwise_iff_getElem.mp (List.nodup_flatMap.mp hpe_nd).2
    constructor <;> intro hmem
    · obtain ⟨k, hk, hkeq⟩ := List.mem_iff_getElem.mp hmem
      cases k with
      | zero =>
        rw [h0_pair] at hkeq
        rcases hgap with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact hR_ne (congrArg Prod.snd hkeq)
        · exact hL_ne (congrArg Prod.fst hkeq)
      | succ k' =>
        rcases hgap with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact hpw 0 (k' + 1) (by wr_omega) hk (by wr_omega) (a := L[0]'hL0_pos)
            (by rw [h0_pair]; simp) (by rw [hkeq]; simp)
        · exact hpw 0 (k' + 1) (by wr_omega) hk (by wr_omega) (a := R[0]'hR0_pos)
            (by rw [h0_pair]; simp) (by rw [hkeq]; simp)
    · obtain ⟨k, hk, hkeq⟩ := List.mem_iff_getElem.mp hmem
      cases k with
      | zero =>
        rw [h0_pair] at hkeq
        rcases hgap with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact hLR_disj _ (List.getElem_mem hL0_pos) _ (List.getElem_mem _) (congrArg Prod.fst hkeq)
        · exact hLR_disj _ (List.getElem_mem hL0_pos) _ (List.getElem_mem _) (congrArg Prod.fst hkeq)
      | succ k' =>
        rcases hgap with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact hpw 0 (k' + 1) (by wr_omega) hk (by wr_omega) (a := L[0]'hL0_pos)
            (by rw [h0_pair]; simp) (by rw [hkeq]; simp)
        · exact hpw 0 (k' + 1) (by wr_omega) hk (by wr_omega) (a := R[0]'hR0_pos)
            (by rw [h0_pair]; simp) (by rw [hkeq]; simp)
  rcases hsplit_LR q hq with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact (hnot_gap q.1 q.2 (hgap_only q.1 h1 q.2 h2 hcons_LR)).1 hq
  · have hcons_sym : ConsecutiveIn (L ++ R) (L ++ R) q.2 q.1 := by
      unfold ConsecutiveIn at hcons_LR ⊢; exact hcons_LR.symm
    exact (hnot_gap q.2 q.1 (hgap_only q.2 h2 q.1 h1 hcons_sym)).2 hq

private theorem cropFirst_mapSitePairs (Ω : List ℕ) (ps : List (ℕ × ℕ)) (i : Fin ps.length) (x : ℕ) :
    cropFirst (mapSitePairs Ω ps) ⟨i.1, by simp [mapSitePairs]⟩ (Ω.getD x 0) =
      mapSitePairs Ω (cropFirst ps i x) := by
  let iM : Fin (mapSitePairs Ω ps).length := ⟨i.1, by simp [mapSitePairs]⟩
  change cropFirst (mapSitePairs Ω ps) iM (Ω.getD x 0) = _
  unfold cropFirst
  have h1 : (mapSitePairs Ω ps)[iM] = (Ω.getD (ps[i.1]'i.2).1 0, Ω.getD (ps[i.1]'i.2).2 0) :=
    List.getElem_map ..
  rw [h1]; unfold mapSitePairs; rw [List.map_set]; rfl

private theorem cropSecond_mapSitePairs (Ω : List ℕ) (ps : List (ℕ × ℕ)) (i : Fin ps.length) (x : ℕ) :
    cropSecond (mapSitePairs Ω ps) ⟨i.1, by simp [mapSitePairs]⟩ (Ω.getD x 0) =
      mapSitePairs Ω (cropSecond ps i x) := by
  let iM : Fin (mapSitePairs Ω ps).length := ⟨i.1, by simp [mapSitePairs]⟩
  change cropSecond (mapSitePairs Ω ps) iM (Ω.getD x 0) = _
  unfold cropSecond
  have h1 : (mapSitePairs Ω ps)[iM] = (Ω.getD (ps[i.1]'i.2).1 0, Ω.getD (ps[i.1]'i.2).2 0) :=
    List.getElem_map ..
  rw [h1]; unfold mapSitePairs; rw [List.map_set]; rfl

/-- **Crossing-half pigeonhole theorem (Section 12):**
At `u = 2 * q - 2` (`q ≥ 4`), if a single fresh visit `x` on path `i` fails both single
restrictions, then at least one of the two halves `(a, x)` or `(x, b)` is crossed by at least
`q - 1` other chords, and keeping that half together with any `q - 1` crossing chords yields a
crooked pairing of order `q`. -/
public theorem isCrookedPairing_crossing_half {Ω : List ℕ} (hΩ : Ω.Nodup)
    {q : ℕ} (hq : 4 ≤ q) {idxPairs : List (ℕ × ℕ)} (hu : idxPairs.length = 2 * q - 2)
    (hnd : (pairEnds idxPairs).Nodup) (hlt : ∀ v ∈ pairEnds idxPairs, v < Ω.length)
    (hcr : IsCrookedPairing Ω (mapSitePairs Ω idxPairs))
    (i : Fin idxPairs.length) {x : ℕ} (hx_lt : x < Ω.length) (hx : x ∉ pairEnds idxPairs)
    (hfail1 : ¬ IsCrookedPairing Ω (mapSitePairs Ω (cropFirst idxPairs i x)))
    (hfail2 : ¬ IsCrookedPairing Ω (mapSitePairs Ω (cropSecond idxPairs i x))) :
    let a := idxPairs[i].1
    let b := idxPairs[i].2
    let leftList := (List.range idxPairs.length).filter fun j =>
      decide (j ≠ i.1) && crossesPos a x (idxPairs.getD j (0, 0)).1 (idxPairs.getD j (0, 0)).2
    let rightList := (List.range idxPairs.length).filter fun j =>
      decide (j ≠ i.1) && crossesPos x b (idxPairs.getD j (0, 0)).1 (idxPairs.getD j (0, 0)).2
    (q - 1 ≤ leftList.length ∧
      IsCrookedPairing Ω (mapSitePairs Ω ((a, x) :: (leftList.take (q - 1)).map fun j => idxPairs.getD j (0, 0)))) ∨
    (q - 1 ≤ rightList.length ∧
      IsCrookedPairing Ω (mapSitePairs Ω ((x, b) :: (rightList.take (q - 1)).map fun j => idxPairs.getD j (0, 0)))) := by
  intro a b leftList rightList
  have hlen_m : (mapSitePairs Ω idxPairs).length = idxPairs.length := by simp [mapSitePairs]
  let i' : Fin (mapSitePairs Ω idxPairs).length := ⟨i.1, by wr_omega⟩
  have hmap_cf : cropFirst (mapSitePairs Ω idxPairs) i' (Ω.getD x 0) =
      mapSitePairs Ω (cropFirst idxPairs i x) := cropFirst_mapSitePairs Ω idxPairs i x
  have hmap_cs : cropSecond (mapSitePairs Ω idxPairs) i' (Ω.getD x 0) =
      mapSitePairs Ω (cropSecond idxPairs i x) := cropSecond_mapSitePairs Ω idxPairs i x
  have hx_memΩ : Ω.getD x 0 ∈ Ω := by rw [List.getD_eq_getElem _ _ hx_lt]; exact List.getElem_mem hx_lt
  have hx_not_pe : Ω.getD x 0 ∉ pairEnds (mapSitePairs Ω idxPairs) := by
    rw [pairEnds_mapSitePairs]; intro hm
    obtain ⟨c, hc, heq⟩ := List.mem_map.mp hm
    have hc_lt := hlt c hc
    rw [List.getD_eq_getElem _ _ hc_lt, List.getD_eq_getElem _ _ hx_lt] at heq
    exact hx ((List.Nodup.getElem_inj_iff hΩ).mp heq ▸ hc)
  have hA5 := (lemma_11_5 hΩ (by wr_omega) hcr).1 i' hx_memΩ hx_not_pe (by rwa [hmap_cf]) (by rwa [hmap_cs])
  -- Every `j ≠ i` in `List.range idxPairs.length` lies in `leftList` or `rightList`!
  have hcover : ∀ j ∈ List.range idxPairs.length, j ≠ i.1 → j ∈ leftList ∨ j ∈ rightList := by
    intro j hj hji
    have hj_lt : j < idxPairs.length := List.mem_range.mp hj
    have hcr_j := hA5 ⟨j, by wr_omega⟩ (fun h => hji (congrArg Fin.val h))
    simp only [Fin.getElem_fin, mapSitePairs, List.getElem_map, i'] at hcr_j
    have ha_lt := hlt a (mem_pairEnds_iff.mpr ⟨_, List.getElem_mem i.2, Or.inl rfl⟩)
    have hb_lt := hlt b (mem_pairEnds_iff.mpr ⟨_, List.getElem_mem i.2, Or.inr rfl⟩)
    have hc_lt := hlt idxPairs[j].1 (mem_pairEnds_iff.mpr ⟨_, List.getElem_mem hj_lt, Or.inl rfl⟩)
    have hd_lt := hlt idxPairs[j].2 (mem_pairEnds_iff.mpr ⟨_, List.getElem_mem hj_lt, Or.inr rfl⟩)
    have hcp : crossesPos a b idxPairs[j].1 idxPairs[j].2 = true :=
      (crossesPos_eq_true_iff hΩ ha_lt hb_lt hc_lt hd_lt).mpr hcr_j
    have hab : a ≠ b := by
      have hne := hcr.1.fst_ne_snd (List.mem_map.mpr ⟨idxPairs[i], List.getElem_mem i.2, rfl⟩)
      intro h; simp only [a, b] at h; exact hne (by dsimp only; rw [h])
    have hxa : x ≠ a := fun h => hx (h ▸ mem_pairEnds_iff.mpr ⟨_, List.getElem_mem i.2, Or.inl rfl⟩)
    have hxb : x ≠ b := fun h => hx (h ▸ mem_pairEnds_iff.mpr ⟨_, List.getElem_mem i.2, Or.inr rfl⟩)
    have hxc : x ≠ idxPairs[j].1 := fun h => hx (h ▸ mem_pairEnds_iff.mpr ⟨_, List.getElem_mem hj_lt, Or.inl rfl⟩)
    have hxd : x ≠ idxPairs[j].2 := fun h => hx (h ▸ mem_pairEnds_iff.mpr ⟨_, List.getElem_mem hj_lt, Or.inr rfl⟩)
    rcases crossesPos_split_half hab hxa hxb hxc hxd hcp with hL | hR
    · left; simp only [leftList, List.mem_filter, Bool.and_eq_true, decide_eq_true_eq,
        List.getD_eq_getElem _ _ hj_lt]; exact ⟨hj, hji, hL⟩
    · right; simp only [rightList, List.mem_filter, Bool.and_eq_true, decide_eq_true_eq,
        List.getD_eq_getElem _ _ hj_lt]; exact ⟨hj, hji, hR⟩
  -- Pigeonhole: `leftList.length + rightList.length ≥ idxPairs.length - 1 = 2 * q - 3`!
  have hsum_ge : idxPairs.length - 1 ≤ leftList.length + rightList.length := by
    have hsub : ((List.range idxPairs.length).erase i.1).toFinset ⊆
        leftList.toFinset ∪ rightList.toFinset := by
      intro j hj
      rw [List.mem_toFinset] at hj
      have hj_mem : j ∈ List.range idxPairs.length := List.mem_of_mem_erase hj
      have hji : j ≠ i.1 := by
        intro heq; subst heq
        exact (List.Nodup.not_mem_erase List.nodup_range) hj
      rcases hcover j hj_mem hji with hL | hR
      · exact Finset.mem_union_left _ (List.mem_toFinset.mpr hL)
      · exact Finset.mem_union_right _ (List.mem_toFinset.mpr hR)
    have hcard := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
    rw [List.toFinset_card_of_nodup (List.nodup_range.erase _),
      List.toFinset_card_of_nodup (List.nodup_range.filter _),
      List.toFinset_card_of_nodup (List.nodup_range.filter _),
      List.length_erase_of_mem (List.mem_range.mpr i.2), List.length_range] at hcard
    exact hcard
  -- Helper: `(p1, p2) :: (K.map idxPairs.getD)` has duplicate-free endpoints `< Ω.length`.
  have hbuild_nd : ∀ (p1 p2 : ℕ) (K : List ℕ),
      (p1 = a ∧ p2 = x ∨ p1 = x ∧ p2 = b) →
      K.Nodup → (∀ j ∈ K, j < idxPairs.length ∧ j ≠ i.1) →
      (pairEnds ((p1, p2) :: K.map fun j => idxPairs.getD j (0, 0))).Nodup ∧
      ∀ v ∈ pairEnds ((p1, p2) :: K.map fun j => idxPairs.getD j (0, 0)), v < Ω.length := by
    intro p1 p2 K hp12 hKnd hKmem
    have hpw := List.pairwise_iff_getElem.mp (List.nodup_flatMap.mp hnd).2
    have hdisj_ij : ∀ j1 j2 (h1 : j1 < idxPairs.length) (h2 : j2 < idxPairs.length), j1 ≠ j2 →
        ∀ v ∈ [(idxPairs[j1]'h1).1, (idxPairs[j1]'h1).2], v ∉ [(idxPairs[j2]'h2).1, (idxPairs[j2]'h2).2] := by
      intro j1 j2 h1 h2 hne v hv1 hv2
      rcases lt_or_gt_of_ne hne with hlt' | hgt'
      · exact hpw j1 j2 h1 h2 hlt' hv1 hv2
      · exact hpw j2 j1 h2 h1 hgt' hv2 hv1
    have hp12_ne : p1 ≠ p2 := by
      rcases hp12 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact fun h => hx (h ▸ mem_pairEnds_iff.mpr ⟨_, List.getElem_mem i.2, Or.inl rfl⟩)
      · exact fun h => hx (h ▸ mem_pairEnds_iff.mpr ⟨_, List.getElem_mem i.2, Or.inr rfl⟩)
    constructor
    · rw [pairEnds, List.flatMap_cons, List.nodup_append]
      refine ⟨by simp [hp12_ne], ?_, ?_⟩
      · rw [List.flatMap_map, List.nodup_flatMap]
        refine ⟨fun j hj => ?_, ?_⟩
        · have hjlt := (hKmem j hj).1
          rw [List.getD_eq_getElem _ _ hjlt]
          exact (List.nodup_flatMap.mp hnd).1 _ (List.getElem_mem hjlt)
        · rw [List.pairwise_iff_getElem]
          intro t1 t2 ht1 ht2 ht12 v hv1 hv2
          have hj1 := (hKmem K[t1] (List.getElem_mem ht1)).1
          have hj2 := (hKmem K[t2] (List.getElem_mem ht2)).1
          dsimp only at hv1 hv2
          rw [List.getD_eq_getElem _ _ hj1] at hv1
          rw [List.getD_eq_getElem _ _ hj2] at hv2
          exact hdisj_ij _ _ hj1 hj2 (fun h => Nat.ne_of_lt ht12 ((List.Nodup.getElem_inj_iff hKnd).mp h)) v hv1 hv2
      · intro v hv1 w hv2 hvw; subst hvw
        obtain ⟨_, hmem_map, hv2'⟩ := List.mem_flatMap.mp hv2
        obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hmem_map
        have ⟨hjlt, hji⟩ := hKmem j hj
        rw [List.getD_eq_getElem _ _ hjlt] at hv2'
        rcases List.mem_cons.mp hv1 with rfl | hv1'
        · rcases hp12 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact hdisj_ij i.1 j i.2 hjlt hji.symm a (by simp [a]) hv2'
          · apply hx
            rcases List.mem_cons.mp hv2' with h | h
            · exact h ▸ mem_pairEnds_iff.mpr ⟨_, List.getElem_mem hjlt, Or.inl rfl⟩
            · rw [List.mem_singleton] at h; exact h ▸ mem_pairEnds_iff.mpr ⟨_, List.getElem_mem hjlt, Or.inr rfl⟩
        · rw [List.mem_singleton] at hv1'; subst hv1'
          rcases hp12 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · apply hx
            rcases List.mem_cons.mp hv2' with h | h
            · exact h ▸ mem_pairEnds_iff.mpr ⟨_, List.getElem_mem hjlt, Or.inl rfl⟩
            · rw [List.mem_singleton] at h; exact h ▸ mem_pairEnds_iff.mpr ⟨_, List.getElem_mem hjlt, Or.inr rfl⟩
          · exact hdisj_ij i.1 j i.2 hjlt hji.symm b (by simp [b]) hv2'
    · intro v hv
      obtain ⟨p, hp, rfl | rfl⟩ := mem_pairEnds_iff.mp hv
      · rcases List.mem_cons.mp hp with rfl | hp'
        · rcases hp12 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact hlt a (mem_pairEnds_iff.mpr ⟨_, List.getElem_mem i.2, Or.inl rfl⟩)
          · exact hx_lt
        · obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hp'
          have hjlt := (hKmem j hj).1; rw [List.getD_eq_getElem _ _ hjlt]
          exact hlt _ (mem_pairEnds_iff.mpr ⟨_, List.getElem_mem hjlt, Or.inl rfl⟩)
      · rcases List.mem_cons.mp hp with rfl | hp'
        · rcases hp12 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact hx_lt
          · exact hlt b (mem_pairEnds_iff.mpr ⟨_, List.getElem_mem i.2, Or.inr rfl⟩)
        · obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hp'
          have hjlt := (hKmem j hj).1; rw [List.getD_eq_getElem _ _ hjlt]
          exact hlt _ (mem_pairEnds_iff.mpr ⟨_, List.getElem_mem hjlt, Or.inr rfl⟩)
  by_cases hL : q - 1 ≤ leftList.length
  · left
    refine ⟨hL, ?_⟩
    have hKnd : (leftList.take (q - 1)).Nodup := (List.nodup_range.filter _).sublist (List.take_sublist _ _)
    have hKmem : ∀ j ∈ leftList.take (q - 1), j < idxPairs.length ∧ j ≠ i.1 := fun j hj => by
      have := List.mem_filter.mp (List.mem_of_mem_take hj)
      exact ⟨List.mem_range.mp this.1, of_decide_eq_true (Bool.and_eq_true_iff.mp this.2).1⟩
    have ⟨hnd', hlt'⟩ := hbuild_nd a x (leftList.take (q - 1)) (Or.inl ⟨rfl, rfl⟩) hKnd hKmem
    apply isCrookedPairing_of_all_cross_base hΩ (by simp; wr_omega) hnd' hlt'
    intro r hr
    obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hr
    exact (Bool.and_eq_true_iff.mp (List.mem_filter.mp (List.mem_of_mem_take hj)).2).2
  · right
    have hR : q - 1 ≤ rightList.length := by wr_omega
    refine ⟨hR, ?_⟩
    have hKnd : (rightList.take (q - 1)).Nodup := (List.nodup_range.filter _).sublist (List.take_sublist _ _)
    have hKmem : ∀ j ∈ rightList.take (q - 1), j < idxPairs.length ∧ j ≠ i.1 := fun j hj => by
      have := List.mem_filter.mp (List.mem_of_mem_take hj)
      exact ⟨List.mem_range.mp this.1, of_decide_eq_true (Bool.and_eq_true_iff.mp this.2).1⟩
    have ⟨hnd', hlt'⟩ := hbuild_nd x b (rightList.take (q - 1)) (Or.inr ⟨rfl, rfl⟩) hKnd hKmem
    apply isCrookedPairing_of_all_cross_base hΩ (by simp; wr_omega) hnd' hlt'
    intro r hr
    obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hr
    exact (Bool.and_eq_true_iff.mp (List.mem_filter.mp (List.mem_of_mem_take hj)).2).2

/-! ## Section 4: Flat-slice state machine and proof of Lemma 12.1 -/

@[expose] public def flattenChainsGo {S : Society} {u : ℕ} {Ps : List Path}
    (F : TrimmedSegFamily S u Ps) (k : ℕ) (accSegs : List PathSeg) (accSlices : List (ℕ × ℕ)) :
    List PathSeg × List (ℕ × ℕ) :=
  if hk : k < u then
    let c := F.chains ⟨k, hk⟩
    let lo := accSegs.length
    let hi := lo + c.length
    flattenChainsGo F (k + 1) (accSegs ++ c) (accSlices ++ [(lo, hi)])
  else (accSegs, accSlices)
termination_by u - k

/-- Concatenate the `u` segment chains of `F : TrimmedSegFamily S u Ps` into a single flat array
`segs` together with initial slice bounds `[(base_0, base_0 + len_0), …]`. -/
@[expose] public def flattenChains {S : Society} {u : ℕ} {Ps : List Path}
    (F : TrimmedSegFamily S u Ps) : List PathSeg × List (ℕ × ℕ) :=
  flattenChainsGo F 0 [] []

/-- Current endpoint index pairs `(segs[lo].startPos, segs[hi - 1].endPos)` of a slice array. -/
@[expose] public def sliceIdxPairs (segs : List PathSeg) (slices : List (ℕ × ℕ)) : List (ℕ × ℕ) :=
  slices.map fun sl =>
    ((segs.getD sl.1 ⟨0, 0, 0, 0, 0, false⟩).startPos,
     (segs.getD (sl.2 - 1) ⟨0, 0, 0, 0, 0, false⟩).endPos)

/-- Pure invariant maintained throughout cap restricting (`capPos = 0 .. S.sites.length`) and visit
restricting (`capPos = S.sites.length`). -/
@[expose] public def SliceInv (S : Society) (u : ℕ) (Ps : List Path)
    (F : TrimmedSegFamily S u Ps) (segs : List PathSeg)
    (chainBase : Fin u → ℕ) (slices : List (ℕ × ℕ)) (capPos : ℕ) : Prop :=
  ∃ hlen : slices.length = u,
  -- 1. Every active slice `k` lies inside a single original chain `p`, is nonempty, and its first
  --    and last segments are non-caps.
  (∀ k (hk : k < u), ∃ p : Fin u,
    let lo := (slices[k]'(by wr_omega)).1
    let hi := (slices[k]'(by wr_omega)).2
    chainBase p ≤ lo ∧ lo < hi ∧ hi ≤ chainBase p + (F.chains p).length ∧
    (segs.getD lo ⟨0, 0, 0, 0, 0, false⟩).isCap = false ∧
    (segs.getD (hi - 1) ⟨0, 0, 0, 0, 0, false⟩).isCap = false) ∧
  -- 2. Distinct active slices on the same chain are strictly separated in index space (so their
  --    underlying `Path` vertex intervals are strictly disjoint!).
  (∀ k₁ (hk₁ : k₁ < u) k₂ (hk₂ : k₂ < u), k₁ ≠ k₂ →
    (segs.getD (slices[k₁]'(by wr_omega)).1 ⟨0, 0, 0, 0, 0, false⟩).pathIdx =
      (segs.getD (slices[k₂]'(by wr_omega)).1 ⟨0, 0, 0, 0, 0, false⟩).pathIdx →
    (slices[k₁]'(by wr_omega)).2 < (slices[k₂]'(by wr_omega)).1 ∨
      (slices[k₂]'(by wr_omega)).2 < (slices[k₁]'(by wr_omega)).1) ∧
  -- 3. Current endpoints are pairwise distinct, `< S.sites.length`, and form a crooked pairing.
  (pairEnds (sliceIdxPairs segs slices)).Nodup ∧
  (∀ v ∈ pairEnds (sliceIdxPairs segs slices), v < S.sites.length) ∧
  IsCrookedPairing S.sites (mapSitePairs S.sites (sliceIdxPairs segs slices)) ∧
  -- 4. During cap-restricting (`capPos ≤ S.sites.length`), every current endpoint is either an arm
  -- tip
  --    or an endpoint of some cap with `min(startPos, endPos) < capPos`, and no cap with
  --    `min(startPos, endPos) < capPos` survives inside any active slice.
  (∀ v ∈ pairEnds (sliceIdxPairs segs slices),
    (∃ p : Fin u, v = ((F.chains p)[0]'(F.chains_nonempty p)).startPos ∨
      v = ((F.chains p)[(F.chains p).length - 1]'(Nat.sub_lt (F.chains_nonempty p) Nat.one_pos)).endPos) ∨
    (∃ p : Fin u, ∃ j, ∃ hj : j < (F.chains p).length,
      let c := (F.chains p)[j]'hj
      c.isCap = true ∧ min c.startPos c.endPos < capPos ∧ (v = c.startPos ∨ v = c.endPos))) ∧
  (∀ k (hk : k < u), ∀ g, (slices[k]'(by wr_omega)).1 ≤ g → g < (slices[k]'(by wr_omega)).2 →
    (segs.getD g ⟨0, 0, 0, 0, 0, false⟩).isCap = true →
    capPos ≤ min (segs.getD g ⟨0, 0, 0, 0, 0, false⟩).startPos
      (segs.getD g ⟨0, 0, 0, 0, 0, false⟩).endPos)

private theorem flattenChains_go_spec {S : Society} {u : ℕ} {Ps : List Path}
    (F : TrimmedSegFamily S u Ps) (k : ℕ) (hk : k ≤ u)
    (accSegs : List PathSeg) (accSlices : List (ℕ × ℕ)) (hlen : accSlices.length = k)
    (hprev : ∀ i (hi : i < k),
      let sl := accSlices[i]'(by wr_omega)
      sl.2 = sl.1 + (F.chains ⟨i, by wr_omega⟩).length ∧ sl.2 ≤ accSegs.length ∧
      (∀ j (hj : j < (F.chains ⟨i, by wr_omega⟩).length),
        accSegs.getD (sl.1 + j) ⟨0, 0, 0, 0, 0, false⟩ = (F.chains ⟨i, by wr_omega⟩)[j]'hj))
    (hord : ∀ i₁ (h1 : i₁ < k) i₂ (h2 : i₂ < k), i₁ < i₂ →
      (accSlices[i₁]'(by wr_omega)).2 ≤ (accSlices[i₂]'(by wr_omega)).1)
    (hcov : ∀ g < accSegs.length, ∃ i, ∃ hi : i < k, ∃ j,
      j < (F.chains ⟨i, by wr_omega⟩).length ∧ g = (accSlices[i]'(by wr_omega)).1 + j) :
    let res := flattenChainsGo F k accSegs accSlices
    ∃ hlen' : res.2.length = u,
      (∀ i (hi : i < u),
        let sl := res.2[i]'(by wr_omega)
        sl.2 = sl.1 + (F.chains ⟨i, hi⟩).length ∧ sl.2 ≤ res.1.length ∧
        (∀ j (hj : j < (F.chains ⟨i, hi⟩).length),
          res.1.getD (sl.1 + j) ⟨0, 0, 0, 0, 0, false⟩ = (F.chains ⟨i, hi⟩)[j]'hj)) ∧
      (∀ i₁ (h1 : i₁ < u) i₂ (h2 : i₂ < u), i₁ < i₂ →
        (res.2[i₁]'(by wr_omega)).2 ≤ (res.2[i₂]'(by wr_omega)).1) ∧
      (∀ g < res.1.length, ∃ i, ∃ hi : i < u, ∃ j,
        j < (F.chains ⟨i, hi⟩).length ∧ g = (res.2[i]'(by wr_omega)).1 + j) := by
  dsimp only
  unfold flattenChainsGo
  split_ifs with hku
  · apply flattenChains_go_spec F (k + 1) (by wr_omega) _ _ (by simp [hlen])
    · intro i hi
      by_cases hik : i < k
      · have hget : (accSlices ++ [(accSegs.length, accSegs.length + (F.chains ⟨k, hku⟩).length)])[i]'(by simp; wr_omega) =
            accSlices[i]'(by wr_omega) := List.getElem_append_left (by wr_omega)
        obtain ⟨h1, h2, h3⟩ := hprev i hik
        refine ⟨by simpa [hget] using h1, by simp [hget]; wr_omega, fun j hj => ?_⟩
        rw [hget, List.getD_eq_getElem _ _ (by simp; wr_omega), List.getElem_append_left (by wr_omega),
          ← List.getD_eq_getElem _ _ (by wr_omega)]
        exact h3 j hj
      · have hieq : i = k := by wr_omega
        subst hieq
        have hget : (accSlices ++ [(accSegs.length, accSegs.length + (F.chains ⟨i, hku⟩).length)])[i]'(by simp; wr_omega) =
            (accSegs.length, accSegs.length + (F.chains ⟨i, hku⟩).length) := by
          rw [List.getElem_append_right (by wr_omega)]; simp [hlen]
        refine ⟨by simp [hget], by simp [hget], fun j hj => ?_⟩
        rw [hget, List.getD_eq_getElem _ _ (by simp; wr_omega), List.getElem_append_right (by wr_omega)]
        simp
    · intro i1 h1 i2 h2 h12
      by_cases hi2k : i2 < k
      · rw [List.getElem_append_left (by wr_omega), List.getElem_append_left (by wr_omega)]
        exact hord i1 (by wr_omega) i2 hi2k h12
      · have hi2eq : i2 = k := by wr_omega
        subst hi2eq
        rw [List.getElem_append_left (by wr_omega), List.getElem_append_right (by wr_omega)]
        simp only [hlen, Nat.sub_self, List.getElem_cons_zero]
        exact (hprev i1 (by wr_omega)).2.1
    · intro g hg
      rw [List.length_append] at hg
      by_cases hgl : g < accSegs.length
      · obtain ⟨i, hi, j, hj, rfl⟩ := hcov g hgl
        refine ⟨i, by wr_omega, j, hj, ?_⟩
        rw [List.getElem_append_left (by wr_omega)]
      · refine ⟨k, by wr_omega, g - accSegs.length, by wr_omega, ?_⟩
        rw [List.getElem_append_right (by wr_omega)]
        simp only [hlen, Nat.sub_self, List.getElem_cons_zero]; wr_omega
  · have hkeq : k = u := by wr_omega
    subst hkeq; exact ⟨hlen, hprev, hord, hcov⟩
termination_by u - k

/-- Helper: structural properties of `flattenChains`. -/
public theorem flattenChains_spec {S : Society} {u : ℕ} {Ps : List Path}
    (F : TrimmedSegFamily S u Ps) :
    let res := flattenChains F
    ∃ hlen : res.2.length = u,
    ∃ chainBase : Fin u → ℕ,
      (∀ p : Fin u, res.2[p.1]'(by wr_omega) = (chainBase p, chainBase p + (F.chains p).length)) ∧
      (∀ p : Fin u, chainBase p + (F.chains p).length ≤ res.1.length) ∧
      (∀ p : Fin u, ∀ j (hj : j < (F.chains p).length),
        res.1.getD (chainBase p + j) ⟨0, 0, 0, 0, 0, false⟩ = (F.chains p)[j]'hj) ∧
      (∀ p₁ p₂ : Fin u, p₁ < p₂ → chainBase p₁ + (F.chains p₁).length ≤ chainBase p₂) ∧
      (∀ g < res.1.length, ∃ p : Fin u, ∃ j, j < (F.chains p).length ∧ g = chainBase p + j) := by
  have ⟨hlen, h1, h2, h3⟩ := flattenChains_go_spec F 0 (Nat.zero_le _) [] [] rfl
    (fun _ hi => by wr_omega) (fun _ h1 => by wr_omega) (fun _ hg => by simp at hg)
  dsimp only [flattenChains]
  refine ⟨hlen, fun p => ((flattenChainsGo F 0 [] []).2[p.1]'(by wr_omega)).1, ?_, ?_, ?_, ?_, ?_⟩
  · intro p; exact Prod.ext rfl (h1 p.1 p.2).1
  · intro p; dsimp only; have hp := h1 p.1 p.2; simp only [Fin.eta] at hp; wr_omega
  · intro p j hj; exact (h1 p.1 p.2).2.2 j hj
  · intro p1 p2 h12; dsimp only
    have ha := (h1 p1.1 p1.2).1; have hb := h2 p1.1 p1.2 p2.1 p2.2 h12
    simp only [Fin.eta] at ha hb; wr_omega
  · intro g hg; obtain ⟨i, hi, j, hj, rfl⟩ := h3 g hg; exact ⟨⟨i, hi⟩, j, hj, rfl⟩

/-- Initial flat slices satisfy `SliceInv` at `capPos = 0`. -/
public theorem initSlices_inv {S : Society} (_hS : S.IsValid) {u : ℕ} {Ps : List Path}
    (F : TrimmedSegFamily S u Ps) :
    let (segs, initSlices) := flattenChains F
    ∃ chainBase : Fin u → ℕ,
      (∀ p : Fin u, chainBase p + (F.chains p).length ≤ segs.length) ∧
      (∀ p : Fin u, ∀ j (hj : j < (F.chains p).length),
        segs.getD (chainBase p + j) ⟨0, 0, 0, 0, 0, false⟩ = (F.chains p)[j]'hj) ∧
      (∀ p₁ p₂ : Fin u, p₁ < p₂ → chainBase p₁ + (F.chains p₁).length ≤ chainBase p₂) ∧
      (∀ g < segs.length, ∃ p : Fin u, ∃ j, j < (F.chains p).length ∧ g = chainBase p + j) ∧
      SliceInv S u Ps F segs chainBase initSlices 0 := by
  obtain ⟨hlen, chainBase, hbase_eq, hbase_le, hbase_get, hbase_ord, hbase_cov⟩ := flattenChains_spec F
  change ∃ chainBase : Fin u → ℕ,
    (∀ p : Fin u, chainBase p + (F.chains p).length ≤ (flattenChains F).1.length) ∧
    (∀ p : Fin u, ∀ j (hj : j < (F.chains p).length),
      (flattenChains F).1.getD (chainBase p + j) ⟨0, 0, 0, 0, 0, false⟩ = (F.chains p)[j]'hj) ∧
    (∀ p₁ p₂ : Fin u, p₁ < p₂ → chainBase p₁ + (F.chains p₁).length ≤ chainBase p₂) ∧
    (∀ g < (flattenChains F).1.length, ∃ p : Fin u, ∃ j, j < (F.chains p).length ∧ g = chainBase p + j) ∧
    SliceInv S u Ps F (flattenChains F).1 chainBase (flattenChains F).2 0
  have hmap_eq : mapSitePairs S.sites (sliceIdxPairs (flattenChains F).1 (flattenChains F).2) =
      List.ofFn fun k : Fin u =>
        let c := F.chains k
        let s0 := c[0]'(F.chains_nonempty k)
        let sL := c[c.length - 1]'(Nat.sub_lt (F.chains_nonempty k) Nat.one_pos)
        (S.sites.getD s0.startPos 0, S.sites.getD sL.endPos 0) := by
    apply List.ext_getElem (by simp [mapSitePairs, sliceIdxPairs, hlen])
    intro k hk _
    have hku : k < u := by simpa [mapSitePairs, sliceIdxPairs, hlen] using hk
    have hsl := hbase_eq ⟨k, hku⟩
    have hne := F.chains_nonempty ⟨k, hku⟩
    have h0 := hbase_get ⟨k, hku⟩ 0 hne; simp only [Nat.add_zero] at h0
    have hL := hbase_get ⟨k, hku⟩ ((F.chains ⟨k, hku⟩).length - 1) (Nat.sub_lt hne Nat.one_pos)
    simp only [mapSitePairs, sliceIdxPairs, List.getElem_map, List.getElem_ofFn, hsl]
    rw [h0, show chainBase ⟨k, hku⟩ + (F.chains ⟨k, hku⟩).length - 1 =
      chainBase ⟨k, hku⟩ + ((F.chains ⟨k, hku⟩).length - 1) by wr_omega, hL]
  refine ⟨chainBase, hbase_le, hbase_get, hbase_ord, hbase_cov, hlen, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro k hk
    refine ⟨⟨k, hk⟩, ?_⟩
    have hsl := hbase_eq ⟨k, hk⟩
    have hne := F.chains_nonempty ⟨k, hk⟩
    dsimp only
    rw [hsl]
    refine ⟨le_rfl, by wr_omega, le_rfl, ?_, ?_⟩
    · have h0 := hbase_get ⟨k, hk⟩ 0 hne; simp only [Nat.add_zero] at h0
      rw [h0]; exact F.first_not_cap ⟨k, hk⟩
    · have hL := hbase_get ⟨k, hk⟩ ((F.chains ⟨k, hk⟩).length - 1) (Nat.sub_lt hne Nat.one_pos)
      rw [show chainBase ⟨k, hk⟩ + (F.chains ⟨k, hk⟩).length - 1 =
        chainBase ⟨k, hk⟩ + ((F.chains ⟨k, hk⟩).length - 1) by wr_omega, hL]
      exact F.last_not_cap ⟨k, hk⟩
  · intro k1 hk1 k2 hk2 hne hpeq
    exfalso
    have h1 := hbase_eq ⟨k1, hk1⟩; have h2 := hbase_eq ⟨k2, hk2⟩
    rw [h1, h2] at hpeq
    have hg1 := hbase_get ⟨k1, hk1⟩ 0 (F.chains_nonempty ⟨k1, hk1⟩)
    have hg2 := hbase_get ⟨k2, hk2⟩ 0 (F.chains_nonempty ⟨k2, hk2⟩)
    simp only [Nat.add_zero] at hg1 hg2
    rw [hg1, hg2] at hpeq
    have hv1 := (F.seg_valid ⟨k1, hk1⟩ 0 (F.chains_nonempty ⟨k1, hk1⟩)).1
    have hv2 := (F.seg_valid ⟨k2, hk2⟩ 0 (F.chains_nonempty ⟨k2, hk2⟩)).1
    rw [hv1, hv2] at hpeq; exact hne hpeq
  · have hnd_sites : (pairEnds (mapSitePairs S.sites (sliceIdxPairs (flattenChains F).1 (flattenChains F).2))).Nodup := by
      rw [hmap_eq]; exact F.tips_crooked.1.1
    rw [pairEnds_mapSitePairs] at hnd_sites
    exact List.Nodup.of_map _ hnd_sites
  · intro v hv
    obtain ⟨p, hp, rfl | rfl⟩ := mem_pairEnds_iff.mp hv
    · obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hp
      have hku : k < u := by rw [sliceIdxPairs, List.length_map, hlen] at hk; exact hk
      have hsl := hbase_eq ⟨k, hku⟩
      have h0 := hbase_get ⟨k, hku⟩ 0 (F.chains_nonempty ⟨k, hku⟩); simp only [Nat.add_zero] at h0
      simp only [sliceIdxPairs, List.getElem_map, hsl, h0]
      exact (F.seg_valid ⟨k, hku⟩ 0 (F.chains_nonempty ⟨k, hku⟩)).2.2.2.1
    · obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hp
      have hku : k < u := by rw [sliceIdxPairs, List.length_map, hlen] at hk; exact hk
      have hsl := hbase_eq ⟨k, hku⟩
      have hne := F.chains_nonempty ⟨k, hku⟩
      have hL := hbase_get ⟨k, hku⟩ ((F.chains ⟨k, hku⟩).length - 1) (Nat.sub_lt hne Nat.one_pos)
      simp only [sliceIdxPairs, List.getElem_map, hsl,
        show chainBase ⟨k, hku⟩ + (F.chains ⟨k, hku⟩).length - 1 =
          chainBase ⟨k, hku⟩ + ((F.chains ⟨k, hku⟩).length - 1) by wr_omega, hL]
      exact (F.seg_valid ⟨k, hku⟩ _ (Nat.sub_lt hne Nat.one_pos)).2.2.2.2.1
  · rw [hmap_eq]; exact F.tips_crooked
  · intro v hv
    left
    obtain ⟨p, hp, rfl | rfl⟩ := mem_pairEnds_iff.mp hv
    · obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hp
      have hku : k < u := by rw [sliceIdxPairs, List.length_map, hlen] at hk; exact hk
      have hsl := hbase_eq ⟨k, hku⟩
      have h0 := hbase_get ⟨k, hku⟩ 0 (F.chains_nonempty ⟨k, hku⟩); simp only [Nat.add_zero] at h0
      refine ⟨⟨k, hku⟩, Or.inl ?_⟩
      simp only [sliceIdxPairs, List.getElem_map, hsl, h0]
    · obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hp
      have hku : k < u := by rw [sliceIdxPairs, List.length_map, hlen] at hk; exact hk
      have hsl := hbase_eq ⟨k, hku⟩
      have hne := F.chains_nonempty ⟨k, hku⟩
      have hL := hbase_get ⟨k, hku⟩ ((F.chains ⟨k, hku⟩).length - 1) (Nat.sub_lt hne Nat.one_pos)
      refine ⟨⟨k, hku⟩, Or.inr ?_⟩
      simp only [sliceIdxPairs, List.getElem_map, hsl,
        show chainBase ⟨k, hku⟩ + (F.chains ⟨k, hku⟩).length - 1 =
          chainBase ⟨k, hku⟩ + ((F.chains ⟨k, hku⟩).length - 1) by wr_omega, hL]
  · intro _ _ _ _ _ _; exact Nat.zero_le _

/-- Helper: any two indices `g₁ < g₂` within the same original chain have strictly increasing
`Path` vertex indices, hence distinct vertices and distinct society vertex positions! -/
public theorem chain_site_pos_inj {S : Society} {u : ℕ} {Ps : List Path}
    (F : TrimmedSegFamily S u Ps) (p : Fin u) {j₁ j₂ : ℕ}
    (hj₁ : j₁ < (F.chains p).length) (hj₂ : j₂ < (F.chains p).length) (hlt : j₁ < j₂) :
    ((F.chains p)[j₁]'hj₁).hi ≤ ((F.chains p)[j₂]'hj₂).lo := by
  induction j₂ with
  | zero => wr_omega
  | succ j₂ ih =>
    rcases eq_or_lt_of_le (show j₁ ≤ j₂ by wr_omega) with rfl | hlt'
    · exact le_of_eq (F.seg_chain p j₁ hj₂).1
    · have h1 := ih (by wr_omega) hlt'
      have h2 := (F.seg_valid p j₂ (by wr_omega)).2.1
      have h3 := (F.seg_chain p j₂ hj₂).1
      wr_omega

/-- Post-cap-restricting invariant: all segments in all active slices are non-caps (proper
`G`-paths), slices are pairwise vertex-disjoint, and current endpoints form a crooked pairing on
`S.sites`. -/
@[expose] public def VisitInv (S : Society) (u : ℕ) (Ps : List Path)
    (F : TrimmedSegFamily S u Ps) (segs : List PathSeg)
    (chainBase : Fin u → ℕ) (slices : List (ℕ × ℕ)) : Prop :=
  ∃ hlen : slices.length = u,
  (∀ k (hk : k < u), ∃ p : Fin u,
    let lo := (slices[k]'(by wr_omega)).1
    let hi := (slices[k]'(by wr_omega)).2
    chainBase p ≤ lo ∧ lo < hi ∧ hi ≤ chainBase p + (F.chains p).length ∧
    ∀ g, lo ≤ g → g < hi → (segs.getD g ⟨0, 0, 0, 0, 0, false⟩).isCap = false) ∧
  (∀ k₁ (hk₁ : k₁ < u) k₂ (hk₂ : k₂ < u), k₁ ≠ k₂ →
    (segs.getD (slices[k₁]'(by wr_omega)).1 ⟨0, 0, 0, 0, 0, false⟩).pathIdx =
      (segs.getD (slices[k₂]'(by wr_omega)).1 ⟨0, 0, 0, 0, 0, false⟩).pathIdx →
    (slices[k₁]'(by wr_omega)).2 < (slices[k₂]'(by wr_omega)).1 ∨
      (slices[k₂]'(by wr_omega)).2 < (slices[k₁]'(by wr_omega)).1) ∧
  (pairEnds (sliceIdxPairs segs slices)).Nodup ∧
  (∀ v ∈ pairEnds (sliceIdxPairs segs slices), v < S.sites.length) ∧
  IsCrookedPairing S.sites (mapSitePairs S.sites (sliceIdxPairs segs slices))

/-- Total number of remaining internal society visits across all active slices: `∑ (hi - lo - 1)`. -/
@[expose] public def totalVisits (slices : List (ℕ × ℕ)) : ℕ :=
  (slices.map fun sl => sl.2 - sl.1 - 1).sum

/-- Helper: `SliceInv` at `capPos = S.sites.length` implies `VisitInv` (no caps survive). -/
public theorem visitInv_of_sliceInv_end {S : Society} {u : ℕ} {Ps : List Path}
    {F : TrimmedSegFamily S u Ps} {segs : List PathSeg} {chainBase : Fin u → ℕ}
    (hbase_get : ∀ p : Fin u, ∀ j (hj : j < (F.chains p).length),
      segs.getD (chainBase p + j) ⟨0, 0, 0, 0, 0, false⟩ = (F.chains p)[j]'hj)
    {slices : List (ℕ × ℕ)}
    (hinv : SliceInv S u Ps F segs chainBase slices S.sites.length) :
    VisitInv S u Ps F segs chainBase slices := by
  obtain ⟨hlen, hvalid, hdisj, hnd, hlt, hcr, _, hno_old⟩ := hinv
  refine ⟨hlen, ?_, hdisj, hnd, hlt, hcr⟩
  intro k hk
  obtain ⟨p, h1, h2, h3, _, _⟩ := hvalid k hk
  refine ⟨p, h1, h2, h3, fun g hg1 hg2 => ?_⟩
  by_contra h
  have hct : (segs.getD g ⟨0, 0, 0, 0, 0, false⟩).isCap = true := by
    cases hc : (segs.getD g ⟨0, 0, 0, 0, 0, false⟩).isCap <;> simp_all
  have hge := hno_old k hk g hg1 hg2 hct
  have hseg : segs.getD g ⟨0, 0, 0, 0, 0, false⟩ = (F.chains p)[g - chainBase p]'(by wr_omega) := by
    have hb := hbase_get p (g - chainBase p) (by wr_omega)
    rwa [Nat.add_sub_of_le (by wr_omega)] at hb
  have hsp := (F.seg_valid p (g - chainBase p) (by wr_omega)).2.2.2.1
  rw [hseg] at hge; wr_omega

/-- Helper: turning `q` single-segment non-cap slices with crooked endpoints into a proper crooked
`Transaction` of order `q` in `S`! -/
public theorem transaction_of_unit_slices {S : Society} (_hS : S.IsValid) {u q : ℕ}
    {Ps : List Path} (F : TrimmedSegFamily S u Ps)
    {segs : List PathSeg} {chainBase : Fin u → ℕ}
    (hbase_get : ∀ p : Fin u, ∀ j (hj : j < (F.chains p).length),
      segs.getD (chainBase p + j) ⟨0, 0, 0, 0, 0, false⟩ = (F.chains p)[j]'hj)
    {chosen : List ℕ} (hlen : chosen.length = q)
    (hvalid : ∀ g ∈ chosen, ∃ p : Fin u, ∃ j, ∃ hj : j < (F.chains p).length,
      g = chainBase p + j ∧ ((F.chains p)[j]'hj).isCap = false)
    (hdisj : ∀ a (ha : a < chosen.length) b (hb : b < chosen.length), a ≠ b →
      (segs.getD (chosen[a]'ha) ⟨0, 0, 0, 0, 0, false⟩).pathIdx =
        (segs.getD (chosen[b]'hb) ⟨0, 0, 0, 0, 0, false⟩).pathIdx →
      chosen[a]'ha + 1 < chosen[b]'hb ∨ chosen[b]'hb + 1 < chosen[a]'ha)
    (hcr : IsCrookedPairing S.sites (mapSitePairs S.sites
      (chosen.map fun g =>
        let s := segs.getD g ⟨0, 0, 0, 0, 0, false⟩
        (s.startPos, s.endPos)))) :
    let T : Transaction := ⟨chosen.map fun g =>
      let s := segs.getD g ⟨0, 0, 0, 0, 0, false⟩
      slicePath (Ps.getD s.pathIdx ⟨[], []⟩) s.lo s.hi⟩
    T.IsTransaction S ∧ T.IsCrooked S.sites ∧ T.paths.length = q := by
  intro T
  have hends_eq : T.paths.map (fun P => (P.first, P.last)) =
      mapSitePairs S.sites (chosen.map fun g =>
        let s := segs.getD g ⟨0, 0, 0, 0, 0, false⟩
        (s.startPos, s.endPos)) := by
    apply List.ext_getElem (by simp [T, mapSitePairs])
    intro k hk _
    have hkc : k < chosen.length := by simpa [T] using hk
    obtain ⟨p, j, hj, hgeq, _⟩ := hvalid (chosen[k]'hkc) (List.getElem_mem hkc)
    have hsegg : segs.getD (chosen[k]'hkc) ⟨0, 0, 0, 0, 0, false⟩ = (F.chains p)[j]'hj := by
      rw [hgeq]; exact hbase_get p j hj
    have hv := F.seg_valid p j hj
    simp only [T, mapSitePairs, List.getElem_map, hsegg, hv.1]
    rw [slicePath_first (le_of_lt hv.2.1) hv.2.2.1, slicePath_last (le_of_lt hv.2.1) hv.2.2.1,
      ← List.getD_eq_getElem _ 0 (by wr_omega), ← List.getD_eq_getElem _ 0 hv.2.2.1,
      hv.2.2.2.2.2.1, hv.2.2.2.2.2.2]
  have hcr_T : T.IsCrooked S.sites := by
    rw [Transaction.isCrooked_iff_isCrookedPairs, hends_eq]; exact hcr.2
  refine ⟨⟨?_, ?_, ?_⟩, hcr_T, by simp [T, hlen]⟩
  · intro P hP
    obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hP
    obtain ⟨p, j, hj, rfl, hnc⟩ := hvalid g hg
    have hsegg := hbase_get p j hj
    have hv := F.seg_valid p j hj
    dsimp only; rw [hsegg, hv.1]
    exact F.nonCap_proper p _ (List.getElem_mem hj) hnc
  · intro ⟨a, ha⟩ ⟨b, hb⟩ hab v hv1 hv2
    have ha' : a < chosen.length := by simpa [T] using ha
    have hb' : b < chosen.length := by simpa [T] using hb
    have hne : a ≠ b := fun h => hab (Fin.ext h)
    obtain ⟨pa, ja, hja, hga, _⟩ := hvalid (chosen[a]'ha') (List.getElem_mem ha')
    obtain ⟨pb, jb, hjb, hgb, _⟩ := hvalid (chosen[b]'hb') (List.getElem_mem hb')
    have hsa : segs.getD (chosen[a]'ha') ⟨0, 0, 0, 0, 0, false⟩ = (F.chains pa)[ja]'hja := by
      rw [hga]; exact hbase_get pa ja hja
    have hsb : segs.getD (chosen[b]'hb') ⟨0, 0, 0, 0, 0, false⟩ = (F.chains pb)[jb]'hjb := by
      rw [hgb]; exact hbase_get pb jb hjb
    have hva := F.seg_valid pa ja hja
    have hvb := F.seg_valid pb jb hjb
    simp only [T, Fin.getElem_fin, List.getElem_map, hsa, hsb, hva.1, hvb.1] at hv1 hv2
    by_cases hpp : pa = pb
    · subst hpp
      have hsep := hdisj a ha' b hb' hne (by rw [hsa, hsb, hva.1, hvb.1])
      rcases hsep with h1 | h2
      · have hord := chain_site_pos_inj F pa (by wr_omega) hjb (show ja + 1 < jb by wr_omega)
        have hch := (F.seg_chain pa ja (by wr_omega)).1
        have hv_mid := (F.seg_valid pa (ja + 1) (by wr_omega)).2.1
        exact slicePath_disjoint (F.paths_nodup pa) (le_of_lt hva.2.1) (le_of_lt hvb.2.1)
          (by wr_omega) hvb.2.2.1 v hv1 hv2
      · have hord := chain_site_pos_inj F pa (by wr_omega) hja (show jb + 1 < ja by wr_omega)
        have hch := (F.seg_chain pa jb (by wr_omega)).1
        have hv_mid := (F.seg_valid pa (jb + 1) (by wr_omega)).2.1
        exact slicePath_disjoint (F.paths_nodup pa) (le_of_lt hvb.2.1) (le_of_lt hva.2.1)
          (by wr_omega) hva.2.2.1 v hv2 hv1
    · obtain ⟨ia, hia, _, _, rfl⟩ := (slicePath_mem_verts_iff (le_of_lt hva.2.1) hva.2.2.1).mp hv1
      obtain ⟨ib, hib, _, _, hveq⟩ := (slicePath_mem_verts_iff (le_of_lt hvb.2.1) hvb.2.2.1).mp hv2
      exact F.paths_disj pa pb hpp _ (List.getElem_mem hia) (hveq ▸ List.getElem_mem hib)
  · obtain ⟨_, A, B, hA, hB, hAB_disj, hAB⟩ := hcr.1
    refine ⟨A, B, hA, hB, hAB_disj, fun P hP => ?_⟩
    have hmem : (P.first, P.last) ∈ T.paths.map (fun P => (P.first, P.last)) :=
      List.mem_map.mpr ⟨P, hP, rfl⟩
    rw [hends_eq] at hmem
    exact hAB _ hmem

end MinorDecomp
