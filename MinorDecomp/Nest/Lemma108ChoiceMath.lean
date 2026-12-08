module

public import MinorDecomp.Nest.Lemma108Band
public import MinorDecomp.Nest.Lemma108SplitPi
import MinorDecomp.Wram.FastArithHook

/-!
# The planar choice of Lemma 10.8 as a computation (a step of `splitEntry`)

The first step of the proof of Lemma 10.8 (`lem:disk-split`) takes a maximal
set of disjoint crossing pairs of the matching `π`, and then a group of `r` planar paths among the
other paths, with guards. `exists_planarChoice` shows that such a choice exists. Here the choice
is computed from the words `πw` of the matching, in the way the program does it.

* The greedy family (`l108Used`): go through the pairs `a < b` row by row, and mark `a` and `b`
  when both are unmarked and they cross (`π a < π b`). The marked paths are the ends of disjoint
  crossing pairs (`l108Used_inv`), so fewer than `2B` paths are marked. No two unmarked paths
  cross (`l108Used_max`), since the pair was tested when both were unmarked.
* The unmarked paths in order (`l108Rs`) form a planar family: `π` decreases along them.
-/

namespace MinorDecomp

@[expose] public section

/-! ## The greedy family of disjoint crossing pairs -/

/-- The pairs `(a, b)` with `a < b < u`, for one `a`. -/
def l108Row (u a : ℕ) : List (ℕ × ℕ) :=
  (List.range' (a + 1) (u - (a + 1))).map fun b => (a, b)

/-- The pairs `(a, b)` with `a < b < u`, row by row. -/
def l108Pairs (u : ℕ) : List (ℕ × ℕ) :=
  (List.range u).flatMap (l108Row u)

theorem mem_l108Pairs {u : ℕ} {q : ℕ × ℕ} (h : q ∈ l108Pairs u) : q.1 < q.2 ∧ q.2 < u := by
  simp only [l108Pairs, l108Row, List.mem_flatMap, List.mem_range, List.mem_map,
    List.mem_range'_1] at h
  obtain ⟨a, ha, b, hb, rfl⟩ := h
  exact ⟨by simp; wr_omega, by simp; wr_omega⟩

theorem mem_l108Pairs_of {u a b : ℕ} (hab : a < b) (hb : b < u) : (a, b) ∈ l108Pairs u := by
  simp only [l108Pairs, l108Row, List.mem_flatMap, List.mem_range, List.mem_map,
    List.mem_range'_1]
  exact ⟨a, by wr_omega, b, ⟨by wr_omega, by wr_omega⟩, rfl⟩

/-- One step of the greedy family: mark `a` and `b` when both are unmarked and cross. -/
def l108GrStep (πw : List ℕ) (us : List ℕ) (q : ℕ × ℕ) : List ℕ :=
  if us.getD q.1 0 = 0 ∧ us.getD q.2 0 = 0 ∧ πw.getD q.1 0 < πw.getD q.2 0 then
    (us.set q.1 1).set q.2 1
  else us

/-- The steps of the greedy family over a list of pairs. -/
def l108GrRun (πw : List ℕ) (us : List ℕ) (L : List (ℕ × ℕ)) : List ℕ :=
  L.foldl (l108GrStep πw) us

/-- The marks of the greedy family: `1` for a marked path and `0` for the others. -/
def l108Used (πw : List ℕ) (u : ℕ) : List ℕ :=
  l108GrRun πw (List.replicate u 0) (l108Pairs u)

theorem l108GrStep_length (πw us : List ℕ) (q : ℕ × ℕ) :
    (l108GrStep πw us q).length = us.length := by
  unfold l108GrStep
  split_ifs <;> simp

theorem l108GrRun_length (πw us : List ℕ) (L : List (ℕ × ℕ)) :
    (l108GrRun πw us L).length = us.length := by
  induction L generalizing us with
  | nil => rfl
  | cons q L ih => simp only [l108GrRun, List.foldl_cons] at ih ⊢; rw [ih, l108GrStep_length]

theorem l108Used_length (πw : List ℕ) (u : ℕ) : (l108Used πw u).length = u := by
  simp [l108Used, l108GrRun_length]

/-- A mark stays. -/
theorem l108GrStep_mono {πw us : List ℕ} {q : ℕ × ℕ} {v : ℕ} (h : us.getD v 0 ≠ 0) :
    (l108GrStep πw us q).getD v 0 ≠ 0 := by
  unfold l108GrStep
  split_ifs
  · have hv : v < us.length := by
      by_contra hv; rw [List.getD_eq_default _ _ (by wr_omega)] at h; exact h rfl
    simp only [List.getD_eq_getElem?_getD, List.getElem?_set] at h ⊢
    split_ifs <;> simp_all
  · exact h

theorem l108GrRun_mono {πw us : List ℕ} {L : List (ℕ × ℕ)} {v : ℕ} (h : us.getD v 0 ≠ 0) :
    (l108GrRun πw us L).getD v 0 ≠ 0 := by
  induction L generalizing us with
  | nil => exact h
  | cons q L ih => exact ih (l108GrStep_mono h)

/-- **No two unmarked paths of a tested pair cross**: after the steps over `L`, each pair of `L`
has a marked path, or does not cross. -/
theorem l108GrRun_max {πw us : List ℕ} {L : List (ℕ × ℕ)}
    (hL : ∀ q ∈ L, q.2 < us.length) :
    ∀ q ∈ L, (l108GrRun πw us L).getD q.1 0 ≠ 0 ∨ (l108GrRun πw us L).getD q.2 0 ≠ 0 ∨
      ¬ πw.getD q.1 0 < πw.getD q.2 0 := by
  induction L generalizing us with
  | nil => simp
  | cons q L ih =>
    intro q' hq'
    have hlen := l108GrStep_length πw us q
    have hL' : ∀ q'' ∈ L, q''.2 < (l108GrStep πw us q).length := fun q'' h =>
      hlen ▸ hL q'' (List.mem_cons_of_mem _ h)
    show (l108GrRun πw (l108GrStep πw us q) L).getD q'.1 0 ≠ 0 ∨
      (l108GrRun πw (l108GrStep πw us q) L).getD q'.2 0 ≠ 0 ∨ ¬ πw.getD q'.1 0 < πw.getD q'.2 0
    rcases List.mem_cons.mp hq' with rfl | hq'
    · by_cases hc : us.getD q'.1 0 = 0 ∧ us.getD q'.2 0 = 0 ∧ πw.getD q'.1 0 < πw.getD q'.2 0
      · right; left
        apply l108GrRun_mono
        have h2 := hL q' List.mem_cons_self
        simp only [l108GrStep, hc, and_self, ↓reduceIte]
        rw [List.getD_eq_getElem _ _ (by simpa using h2)]
        simp
      · by_cases h1 : us.getD q'.1 0 = 0
        · by_cases h2 : us.getD q'.2 0 = 0
          · right; right; exact fun h3 => hc ⟨h1, h2, h3⟩
          · right; left; exact l108GrRun_mono (l108GrStep_mono h2)
        · left; exact l108GrRun_mono (l108GrStep_mono h1)
    · exact ih hL' q' hq'

/-! ## The marked paths are the ends of disjoint crossing pairs -/

/-- The ends of a list of pairs. -/
def l108Ends (prs : List (ℕ × ℕ)) : List ℕ :=
  prs.flatMap fun q => [q.1, q.2]

theorem l108Ends_cons (q : ℕ × ℕ) (prs : List (ℕ × ℕ)) :
    l108Ends (q :: prs) = q.1 :: q.2 :: l108Ends prs := by
  simp [l108Ends]

/-- The marks `us` are the ends of the pairs `prs`, which cross and have distinct ends. -/
def L108GrInv (πw : List ℕ) (u : ℕ) (us : List ℕ) (prs : List (ℕ × ℕ)) : Prop :=
  us.length = u ∧ (∀ q ∈ prs, q.1 < q.2 ∧ q.2 < u ∧ πw.getD q.1 0 < πw.getD q.2 0) ∧
    (l108Ends prs).Nodup ∧ ∀ v < u, (us.getD v 0 = 0 ↔ v ∉ l108Ends prs)

theorem l108_getD_set_set {us : List ℕ} {a b v : ℕ} (ha : a < us.length) (hb : b < us.length) :
    ((us.set a 1).set b 1).getD v 0 = if v = a ∨ v = b then 1 else us.getD v 0 := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_set, List.length_set]
  by_cases h1 : v = b
  · subst h1; simp [hb]
  · by_cases h2 : v = a
    · subst h2; simp [ha, Ne.symm h1, h1]
    · simp [Ne.symm h1, Ne.symm h2, h1, h2]

/-- A step keeps the invariant. -/
theorem l108GrStep_inv {πw : List ℕ} {u : ℕ} {us : List ℕ} {prs : List (ℕ × ℕ)}
    (h : L108GrInv πw u us prs) {q : ℕ × ℕ} (hq : q.1 < q.2 ∧ q.2 < u) :
    ∃ prs', L108GrInv πw u (l108GrStep πw us q) prs' := by
  obtain ⟨hl, hc, hnd, hiff⟩ := h
  unfold l108GrStep
  split_ifs with hfire
  · obtain ⟨h1, h2, h3⟩ := hfire
    have n1 : q.1 ∉ l108Ends prs := (hiff q.1 (by wr_omega)).mp h1
    have n2 : q.2 ∉ l108Ends prs := (hiff q.2 hq.2).mp h2
    refine ⟨q :: prs, by simp [hl], ?_, ?_, ?_⟩
    · intro q' hq'
      rcases List.mem_cons.mp hq' with rfl | hq'
      · exact ⟨hq.1, hq.2, h3⟩
      · exact hc q' hq'
    · rw [l108Ends_cons]
      refine List.nodup_cons.mpr ⟨?_, List.nodup_cons.mpr ⟨n2, hnd⟩⟩
      simp only [List.mem_cons, not_or]
      exact ⟨by wr_omega, n1⟩
    · intro v hv
      rw [l108_getD_set_set (by wr_omega) (by wr_omega), l108Ends_cons]
      simp only [List.mem_cons, not_or]
      split_ifs with hab
      · simp only [false_iff, not_and, not_not]
        rcases hab with rfl | rfl
        · exact fun h => absurd rfl h
        · exact fun _ h => absurd rfl h
      · rw [not_or] at hab
        rw [hiff v hv]
        exact ⟨fun h => ⟨hab.1, hab.2, h⟩, fun h => h.2.2⟩
  · exact ⟨prs, hl, hc, hnd, hiff⟩

theorem l108GrRun_inv {πw : List ℕ} {u : ℕ} {L : List (ℕ × ℕ)}
    (hL : ∀ q ∈ L, q.1 < q.2 ∧ q.2 < u) {us : List ℕ} {prs : List (ℕ × ℕ)}
    (h : L108GrInv πw u us prs) : ∃ prs', L108GrInv πw u (l108GrRun πw us L) prs' := by
  induction L generalizing us prs with
  | nil => exact ⟨prs, h⟩
  | cons q L ih =>
    obtain ⟨prs', h'⟩ := l108GrStep_inv h (hL q List.mem_cons_self)
    exact ih (fun q' hq' => hL q' (List.mem_cons_of_mem _ hq')) h'

/-- **The marks of the greedy family are the ends of disjoint crossing pairs.** -/
theorem l108Used_inv (πw : List ℕ) (u : ℕ) : ∃ prs, L108GrInv πw u (l108Used πw u) prs := by
  refine l108GrRun_inv (fun q hq => mem_l108Pairs hq) (prs := [])
    ⟨by simp, by simp, by simp [l108Ends], fun v hv => ?_⟩
  simp [l108Ends, List.getD_eq_getElem?_getD, hv]

/-- **No two unmarked paths cross** (the maximality of the greedy family). -/
theorem l108Used_max {πw : List ℕ} {u a b : ℕ} (hab : a < b) (hb : b < u)
    (ha0 : (l108Used πw u).getD a 0 = 0) (hb0 : (l108Used πw u).getD b 0 = 0) :
    ¬ πw.getD a 0 < πw.getD b 0 := by
  have h := l108GrRun_max (πw := πw) (us := List.replicate u 0) (L := l108Pairs u)
    (fun q hq => by simpa using (mem_l108Pairs hq).2) (a, b) (mem_l108Pairs_of hab hb)
  rcases h with h | h | h
  · exact absurd ha0 h
  · exact absurd hb0 h
  · exact h

/-! ## Fewer than `2B` paths are marked -/

/-- Disjoint crossing pairs with distinct ends give `|prs|` disjoint crossing pairs of `π`. -/
theorem l108_crosses_of_inv {u : ℕ} {π : Equiv.Perm (Fin u)} {πw us : List ℕ}
    {prs : List (ℕ × ℕ)} (hπ : ∀ i (hi : i < u), πw.getD i 0 = (π ⟨i, hi⟩).1)
    (h : L108GrInv πw u us prs) : PermHasDisjointCrosses π prs.length := by
  obtain ⟨-, hc, hnd, -⟩ := h
  have hq : ∀ i : Fin prs.length, prs[i].1 < prs[i].2 ∧ prs[i].2 < u ∧
      πw.getD prs[i].1 0 < πw.getD prs[i].2 0 := fun i => hc _ (List.getElem_mem _)
  refine ⟨fun i => ⟨prs[i].1, by have := hq i; wr_omega⟩, fun i => ⟨prs[i].2, (hq i).2.1⟩,
    fun i => ⟨Fin.mk_lt_mk.mpr (hq i).1, ?_⟩, fun i j hij => ?_⟩
  · have h3 := (hq i).2.2
    have e1 := hπ prs[i].1 (by have := hq i; wr_omega)
    have e2 := hπ prs[i].2 (hq i).2.1
    simp only [Fin.lt_def]
    wr_omega
  · rw [l108Ends, List.nodup_flatMap] at hnd
    have hpw := hnd.2
    have key : ∀ i j : Fin prs.length, i.1 < j.1 →
        prs[i].1 ≠ prs[j].1 ∧ prs[i].1 ≠ prs[j].2 ∧ prs[i].2 ≠ prs[j].1 ∧ prs[i].2 ≠ prs[j].2 := by
      intro i j hlt
      have hd := List.pairwise_iff_getElem.mp hpw i j i.2 j.2 hlt
      have m1 : ∀ a b c : ℕ, a = b → a ∈ [b, c] := fun a b c e => by simp [e]
      have m2 : ∀ a b c : ℕ, a = c → a ∈ [b, c] := fun a b c e => by simp [e]
      exact ⟨fun e => hd (a := prs[i].1) (by simp) (m1 _ _ _ e),
        fun e => hd (a := prs[i].1) (by simp) (m2 _ _ _ e),
        fun e => hd (a := prs[i].2) (by simp) (m1 _ _ _ e),
        fun e => hd (a := prs[i].2) (by simp) (m2 _ _ _ e)⟩
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hij) with hlt | hlt
    · obtain ⟨k1, k2, k3, k4⟩ := key i j hlt
      exact ⟨fun e => k1 (congrArg Fin.val e), fun e => k2 (congrArg Fin.val e),
        fun e => k3 (congrArg Fin.val e), fun e => k4 (congrArg Fin.val e)⟩
    · obtain ⟨k1, k2, k3, k4⟩ := key j i hlt
      exact ⟨fun e => k1 (congrArg Fin.val e).symm, fun e => k3 (congrArg Fin.val e).symm,
        fun e => k2 (congrArg Fin.val e).symm, fun e => k4 (congrArg Fin.val e).symm⟩

/-- The unmarked paths, in order. -/
def l108Rs (πw : List ℕ) (u : ℕ) : List ℕ :=
  (List.range u).filter fun v => (l108Used πw u).getD v 0 = 0

theorem mem_l108Rs {πw : List ℕ} {u v : ℕ} :
    v ∈ l108Rs πw u ↔ v < u ∧ (l108Used πw u).getD v 0 = 0 := by
  simp [l108Rs]

/-- **At most `2B - 2` paths are marked**, when `π` has no `B` disjoint crossing pairs. -/
theorem l108Rs_length {u B : ℕ} {π : Equiv.Perm (Fin u)} {πw : List ℕ}
    (hπ : ∀ i (hi : i < u), πw.getD i 0 = (π ⟨i, hi⟩).1)
    (hnoB : ¬ PermHasDisjointCrosses π B) : u + 2 ≤ (l108Rs πw u).length + 2 * B := by
  obtain ⟨prs, hinv⟩ := l108Used_inv πw u
  have hlt : prs.length < B := by
    by_contra hge
    apply hnoB
    obtain ⟨a, b, hcr, hdj⟩ := l108_crosses_of_inv hπ hinv
    have hle : B ≤ prs.length := by wr_omega
    exact ⟨fun i => a (Fin.castLE hle i), fun i => b (Fin.castLE hle i), fun i => hcr _,
      fun i j hij => hdj _ _ (fun e => hij (Fin.castLE_injective hle e))⟩
  have hsplit := List.length_eq_length_filter_add (l := List.range u)
    (fun v => decide ((l108Used πw u).getD v 0 = 0))
  rw [List.length_range] at hsplit
  have hsub : (List.range u).filter (fun v => !decide ((l108Used πw u).getD v 0 = 0)) ⊆
      l108Ends prs := by
    intro v hv
    simp only [List.mem_filter, List.mem_range, Bool.not_eq_true', decide_eq_false_iff_not] at hv
    by_contra hn
    exact hv.2 ((hinv.2.2.2 v hv.1).mpr hn)
  have hnd : ((List.range u).filter
      (fun v => !decide ((l108Used πw u).getD v 0 = 0))).Nodup :=
    (List.nodup_range).filter _
  have hle := (List.subperm_of_subset hnd hsub).length_le
  have hends : ∀ l : List (ℕ × ℕ), (l108Ends l).length = 2 * l.length := by
    intro l
    induction l with
    | nil => rfl
    | cons q l ih => rw [l108Ends_cons]; simp only [List.length_cons, ih]; ring
  have := hends prs
  unfold l108Rs
  wr_omega

/-! ## The nine blocks and the good block -/

/-- The first path of block `c`: the unmarked path at place `c r`. -/
def l108Lo (rs : List ℕ) (r c : ℕ) : ℕ :=
  rs.getD (c * r) 0

/-- The last path of block `c`: the unmarked path at place `c r + r - 1`. -/
def l108Hi (rs : List ℕ) (r c : ℕ) : ℕ :=
  rs.getD (c * r + (r - 1)) 0

/-- The path `m` misses the block from `lo` to `hi`: its red end is outside the red ends of the
block, and its blue end is outside the blue ends of the block. -/
abbrev L108Miss (πw : List ℕ) (lo hi m : ℕ) : Prop :=
  (m < lo ∨ hi < m) ∧ (πw.getD m 0 < πw.getD hi 0 ∨ πw.getD lo 0 < πw.getD m 0)

/-- The block from `lo` to `hi` is good: it misses the four marked paths `0`, `u - 1`, `j0` and
`ju` (the paths whose blue ends are `0` and `u - 1`). -/
abbrev L108Good (πw : List ℕ) (u j0 ju lo hi : ℕ) : Prop :=
  L108Miss πw lo hi 0 ∧ L108Miss πw lo hi (u - 1) ∧ L108Miss πw lo hi j0 ∧ L108Miss πw lo hi ju

section Blocks

variable {πw rs : List ℕ} {r : ℕ}

theorem l108_place_lt (h9 : 9 * r ≤ rs.length) {c j : ℕ} (hc : c < 9) (hj : j < r) :
    c * r + j < rs.length := by
  have : (c + 1) * r ≤ 9 * r := Nat.mul_le_mul_right r hc
  rw [Nat.add_mul, Nat.one_mul] at this
  wr_omega

theorem l108_place_lt_place {c c' j j' : ℕ} (hcc : c < c') (hj : j < r) :
    c * r + j < c' * r + j' := by
  have : (c + 1) * r ≤ c' * r := Nat.mul_le_mul_right r hcc
  rw [Nat.add_mul, Nat.one_mul] at this
  wr_omega

variable (hmono : ∀ i j, i < j → j < rs.length → rs.getD i 0 < rs.getD j 0)
  (hanti : ∀ i j, i < j → j < rs.length →
    πw.getD (rs.getD j 0) 0 < πw.getD (rs.getD i 0) 0)
  (h9 : 9 * r ≤ rs.length) (hr : 1 ≤ r)
include hmono hanti h9 hr

/-- Path `m` is in the red interval (`col = false`) or in the blue interval (`col = true`) of
block `c`. -/
private def l108Bad (πw rs : List ℕ) (r c m : ℕ) (col : Bool) : Prop :=
  if col then πw.getD (l108Hi rs r c) 0 ≤ πw.getD m 0 ∧ πw.getD m 0 ≤ πw.getD (l108Lo rs r c) 0
  else l108Lo rs r c ≤ m ∧ m ≤ l108Hi rs r c

/-- Two blocks do not share a red end or a blue end. -/
private theorem l108Bad_unique {c c' m : ℕ} {col : Bool} (hc : c < 9) (hc' : c' < 9)
    (h : l108Bad πw rs r c m col) (h' : l108Bad πw rs r c' m col) : c = c' := by
  by_contra hne
  have key : ∀ a b, a < b → b < 9 → l108Bad πw rs r a m col → l108Bad πw rs r b m col → False := by
    intro a b hab hb ha hb'
    have hp := l108_place_lt_place (r := r) (j := r - 1) (j' := 0) hab (by wr_omega)
    have hlt : b * r + 0 < rs.length := l108_place_lt h9 hb (by wr_omega)
    have h1 := hmono _ _ hp hlt
    have h2 := hanti _ _ hp hlt
    unfold l108Bad l108Lo l108Hi at ha hb'
    simp only [Nat.add_zero] at h1 h2
    cases col <;> simp only [Bool.false_eq_true, ite_false, ite_true] at ha hb' <;> wr_omega
  rcases lt_or_gt_of_ne hne with hlt | hlt
  · exact key c c' hlt hc' h h'
  · exact key c' c hlt hc h' h

/-- **A good block exists**: each of four paths meets the red ends of at most
one block and the blue ends of at most one block, so at most eight of the nine blocks fail. -/
theorem l108_exists_good (ms : Fin 4 → ℕ) :
    ∃ c < 9, ∀ k, L108Miss πw (l108Lo rs r c) (l108Hi rs r c) (ms k) := by
  classical
  by_contra H
  push Not at H
  have hbad : ∀ c : Fin 9, ∃ kc : Fin 4 × Bool, l108Bad πw rs r c (ms kc.1) kc.2 := by
    intro c
    obtain ⟨k, hk⟩ := H c c.2
    by_cases h1 : l108Lo rs r c ≤ ms k ∧ ms k ≤ l108Hi rs r c
    · exact ⟨(k, false), by unfold l108Bad; simpa using h1⟩
    · refine ⟨(k, true), ?_⟩
      unfold l108Bad
      simp only [ite_true]
      unfold L108Miss at hk
      wr_omega
  choose g hg using hbad
  have hinj : Function.Injective g := by
    intro c c' e
    have h := hg c
    have h' := hg c'
    rw [e] at h
    exact Fin.ext (l108Bad_unique hmono hanti h9 hr c.2 c'.2 h h')
  have := Fintype.card_le_of_injective g hinj
  simp at this

end Blocks

/-! ## The guards -/

/-- Path `m` is a sole guard of the block from `lo` to `hi`: one of its ends lies in each gap. -/
abbrev L108Sole (πw : List ℕ) (lo hi m : ℕ) : Prop :=
  (m < lo ∧ πw.getD m 0 < πw.getD hi 0) ∨ (hi < m ∧ πw.getD lo 0 < πw.getD m 0)

/-- **The four extreme paths are guards when there is no sole guard**: the
paths `0` and `ju` cross in the left gap, and the paths `j0` and `u - 1` cross in the right gap.
Here `ju` and `j0` are the paths whose blue ends are `u - 1` and `0`. The crookedness of `π` keeps
these four paths distinct. -/
theorem l108_fallback {πw : List ℕ} {u j0 ju lo hi : ℕ}
    (hlo : lo ≤ hi) (hhi : hi < u) (hu : 2 ≤ u) (hv : ∀ m < u, πw.getD m 0 < u)
    (hj0 : j0 < u) (hju : ju < u) (hπj0 : πw.getD j0 0 = 0) (hπju : πw.getD ju 0 = u - 1)
    (hcr0 : πw.getD 0 0 ≠ u - 1) (hcr1 : πw.getD (u - 1) 0 ≠ 0)
    (hg : L108Good πw u j0 ju lo hi) (hns : ∀ m < u, ¬ L108Sole πw lo hi m) :
    0 < ju ∧ ju < lo ∧ πw.getD lo 0 < πw.getD 0 0 ∧ πw.getD 0 0 < πw.getD ju 0 ∧
      hi < j0 ∧ j0 < u - 1 ∧ πw.getD j0 0 < πw.getD (u - 1) 0 ∧
      πw.getD (u - 1) 0 < πw.getD hi 0 := by
  obtain ⟨⟨g0r, g0b⟩, ⟨gur, gub⟩, ⟨gj0r, gj0b⟩, ⟨gjur, gjub⟩⟩ := hg
  have n0 := hns 0 (by wr_omega)
  have nu := hns (u - 1) (by wr_omega)
  have nj0 := hns j0 hj0
  have nju := hns ju hju
  have vhi := hv hi hhi
  have h1 : 0 < lo := by
    rcases g0r with h | h
    · exact h
    · wr_omega
  have h2 : πw.getD lo 0 < πw.getD 0 0 := by
    rcases g0b with h | h
    · exact absurd (Or.inl ⟨h1, h⟩) n0
    · exact h
  have h3 : hi < u - 1 := by
    rcases gur with h | h
    · wr_omega
    · exact h
  have h4 : πw.getD (u - 1) 0 < πw.getD hi 0 := by
    rcases gub with h | h
    · exact h
    · exact absurd (Or.inr ⟨h3, h⟩) nu
  have h5 : πw.getD lo 0 < u - 1 := by
    rcases gjub with h | h
    · rw [hπju] at h; wr_omega
    · rwa [hπju] at h
  have h6 : ju < lo := by
    rcases gjur with h | h
    · exact h
    · exact absurd (Or.inr ⟨h, by rw [hπju]; exact h5⟩) nju
  have h7 : 0 < πw.getD hi 0 := by
    rcases gj0b with h | h
    · rwa [hπj0] at h
    · rw [hπj0] at h; wr_omega
  have h8 : hi < j0 := by
    rcases gj0r with h | h
    · exact absurd (Or.inl ⟨h, by rw [hπj0]; exact h7⟩) nj0
    · exact h
  have hne0 : ju ≠ 0 := fun e => hcr0 (by subst e; exact hπju)
  have hneu : j0 ≠ u - 1 := fun e => hcr1 (by rw [← e]; exact hπj0)
  refine ⟨by wr_omega, h6, h2, ?_, h8, by wr_omega, ?_, h4⟩
  · rw [hπju]
    have := hv 0 (by wr_omega)
    wr_omega
  · rw [hπj0]
    wr_omega

/-! ## The choice -/

/-- The first good block, among the nine blocks of `r` unmarked paths. -/
def l108GoodC (πw : List ℕ) (u r : ℕ) : Option ℕ :=
  (List.range 9).find? fun c => decide (L108Good πw u (πw.idxOf 0) (πw.idxOf (u - 1))
    (l108Lo (l108Rs πw u) r c) (l108Hi (l108Rs πw u) r c))

/-- The first sole guard of the block from `lo` to `hi`. -/
def l108SoleM (πw : List ℕ) (u lo hi : ℕ) : Option ℕ :=
  (List.range u).find? fun m => decide (L108Sole πw lo hi m)

/-- The words of the group: the unmarked paths of block `c`. -/
def l108SelWords (πw : List ℕ) (u r c : ℕ) : List ℕ :=
  List.ofFn fun j : Fin r => (l108Rs πw u).getD (c * r + j) 0

/-- The words of the guards: the first sole guard, or else the four extreme paths. -/
def l108GuardWords (πw : List ℕ) (u lo hi : ℕ) : List ℕ :=
  match l108SoleM πw u lo hi with
  | some m => [m]
  | none => [0, πw.idxOf (u - 1), πw.idxOf 0, u - 1]

theorem l108PiWords_getD {u : ℕ} (π : Equiv.Perm (Fin u)) (i : ℕ) (hi : i < u) :
    (l108PiWords π).getD i 0 = (π ⟨i, hi⟩).1 := by
  rw [List.getD_eq_getElem _ _ (by simp [l108PiWords]; wr_omega)]
  simp [l108PiWords]

theorem l108PiWords_nodup {u : ℕ} (π : Equiv.Perm (Fin u)) : (l108PiWords π).Nodup :=
  List.nodup_ofFn.mpr fun _ _ e => π.injective (Fin.ext e)

theorem l108PiWords_idxOf {u : ℕ} (π : Equiv.Perm (Fin u)) (v : ℕ) (hv : v < u) :
    (l108PiWords π).idxOf v = (π.symm ⟨v, hv⟩).1 := by
  have hl : (π.symm ⟨v, hv⟩).1 < (l108PiWords π).length := by simp [l108PiWords]
  have e : (l108PiWords π)[(π.symm ⟨v, hv⟩).1]'hl = v := by
    simp [l108PiWords]
  conv_lhs => rw [← e]
  exact (l108PiWords_nodup π).idxOf_getElem _ hl

namespace SplitInput

variable {p B x M : ℕ} (I : SplitInput p B x M)

/-- **The planar choice of the program**: the first good block of `r` unmarked
paths, with its first sole guard, or the four extreme paths when there is none, is a
`PlanarChoice`. The program writes these words. -/
theorem exists_choice_words {r : ℕ} (hr : 1 ≤ r) (hu : 9 * r + 2 * B ≤ I.u) :
    ∃ (pc : I.PlanarChoice r) (c : ℕ), l108GoodC (l108PiWords I.π) I.u r = some c ∧
      List.ofFn (fun j => (pc.sel j).1) = l108SelWords (l108PiWords I.π) I.u r c ∧
      pc.guards.map Fin.val = l108GuardWords (l108PiWords I.π) I.u
        (l108Lo (l108Rs (l108PiWords I.π) I.u) r c) (l108Hi (l108Rs (l108PiWords I.π) I.u) r c) := by
  classical
  have hU : I.u = M * x / 32 := rfl
  wr_set πw := l108PiWords I.π with hπw_def
  wr_set u := I.u with hu_def
  wr_set rs := l108Rs πw u with hrs_def
  have hπ : ∀ i (hi : i < u), πw.getD i 0 = (I.π ⟨i, hi⟩).1 := l108PiWords_getD I.π
  have hv : ∀ m < u, πw.getD m 0 < u := fun m hm => by rw [hπ m hm]; exact (I.π _).2
  have hB2 := I.hB
  have hu2 : 2 ≤ u := by wr_omega
  have hrsl : u + 2 ≤ rs.length + 2 * B := l108Rs_length hπ I.no_perm_crosses
  have h9 : 9 * r ≤ rs.length := by wr_omega
  have hrs_mem : ∀ i < rs.length, rs.getD i 0 < u ∧ (l108Used πw u).getD (rs.getD i 0) 0 = 0 :=
    fun i hi => mem_l108Rs.mp (by rw [List.getD_eq_getElem _ _ hi]; exact List.getElem_mem _)
  have hsorted : rs.Pairwise (· < ·) := (List.pairwise_lt_range).filter _
  have hmono : ∀ i j, i < j → j < rs.length → rs.getD i 0 < rs.getD j 0 := by
    intro i j hij hj
    rw [List.getD_eq_getElem _ _ (by wr_omega), List.getD_eq_getElem _ _ hj]
    exact List.pairwise_iff_getElem.mp hsorted i j (by wr_omega) hj hij
  have hanti : ∀ i j, i < j → j < rs.length →
      πw.getD (rs.getD j 0) 0 < πw.getD (rs.getD i 0) 0 := by
    intro i j hij hj
    have hi' := hrs_mem i (by wr_omega)
    have hj' := hrs_mem j hj
    have hlt := hmono i j hij hj
    have hn := l108Used_max hlt hj'.1 hi'.2 hj'.2
    have hne : πw.getD (rs.getD i 0) 0 ≠ πw.getD (rs.getD j 0) 0 := by
      rw [hπ _ hi'.1, hπ _ hj'.1]
      intro e
      have := congrArg Fin.val (I.π.injective (Fin.ext e))
      simp only at this
      wr_omega
    wr_omega
  -- the marked paths
  have hj0 : πw.idxOf 0 < u := by
    rw [l108PiWords_idxOf I.π 0 (by wr_omega)]; exact (I.π.symm _).2
  have hju : πw.idxOf (u - 1) < u := by
    rw [l108PiWords_idxOf I.π (u - 1) (by wr_omega)]; exact (I.π.symm _).2
  have hπj0 : πw.getD (πw.idxOf 0) 0 = 0 := by
    rw [hπ _ hj0]; simp [πw, l108PiWords_idxOf I.π 0 (by wr_omega)]
  have hπju : πw.getD (πw.idxOf (u - 1)) 0 = u - 1 := by
    rw [hπ _ hju]; simp [πw, l108PiWords_idxOf I.π (u - 1) (by wr_omega)]
  have hcr0 : πw.getD 0 0 ≠ u - 1 := by
    rw [hπ 0 (by wr_omega)]
    intro e
    exact I.hπ0 (Fin.ext e)
  have hcr1 : πw.getD (u - 1) 0 ≠ 0 := by
    rw [hπ (u - 1) (by wr_omega)]
    intro e
    exact I.pi_last_ne (Fin.ext e)
  -- the good block
  obtain ⟨c₀, hc₀, hgood₀⟩ := l108_exists_good hmono hanti h9 hr
    ![0, u - 1, πw.idxOf 0, πw.idxOf (u - 1)]
  obtain ⟨c, hc⟩ : ∃ c, l108GoodC πw u r = some c := by
    apply Option.isSome_iff_exists.mp
    rw [l108GoodC, List.find?_isSome]
    exact ⟨c₀, List.mem_range.mpr hc₀, by
      simp only [decide_eq_true_eq]
      exact ⟨hgood₀ 0, hgood₀ 1, hgood₀ 2, hgood₀ 3⟩⟩
  have hc9 : c < 9 := List.mem_range.mp (List.mem_of_find?_eq_some hc)
  have hgood : L108Good πw u (πw.idxOf 0) (πw.idxOf (u - 1)) (l108Lo rs r c) (l108Hi rs r c) := by
    have hc' := hc
    rw [l108GoodC] at hc'
    have h1 := List.find?_some hc'
    simp only [decide_eq_true_eq] at h1
    exact h1
  -- the group
  have hplace : ∀ j < r, c * r + j < rs.length := fun j hj => l108_place_lt h9 hc9 hj
  let sel : Fin r → Fin u := fun j => ⟨rs.getD (c * r + j) 0, (hrs_mem _ (hplace j j.2)).1⟩
  have hsel : ∀ j : Fin r, (sel j).1 = rs.getD (c * r + j) 0 := fun _ => rfl
  have hlo : (sel ⟨0, by wr_omega⟩).1 = l108Lo rs r c := by simp [hsel, l108Lo]
  have hhi : (sel ⟨r - 1, by wr_omega⟩).1 = l108Hi rs r c := by simp [hsel, l108Hi]
  have hlohi : l108Lo rs r c ≤ l108Hi rs r c := by
    unfold l108Lo l108Hi
    rcases Nat.eq_zero_or_pos (r - 1) with h | h
    · rw [h, Nat.add_zero]
    · exact le_of_lt (hmono _ _ (by wr_omega) (hplace _ (by wr_omega)))
  have hhiu : l108Hi rs r c < u := by rw [← hhi]; exact (sel _).2
  have hlou : l108Lo rs r c < u := by wr_omega
  have hvlo := hv _ hlou
  have hvhi := hv _ hhiu
  have hπsel : ∀ j : Fin r, (I.π (sel j)).1 = πw.getD (sel j).1 0 := fun j => (hπ _ _).symm
  have hπfin : ∀ m : Fin u, (I.π m).1 = πw.getD m.1 0 := fun m => (hπ _ _).symm
  obtain ⟨g0, gu, gj0, gju⟩ := hgood
  have p1 : StrictMono sel := by
    intro i j hij
    exact Fin.mk_lt_mk.mpr (hmono _ _ (by have : i.1 < j.1 := hij; wr_omega) (hplace _ j.2))
  have p2 : StrictAnti fun i => I.π (sel i) := by
    intro i j hij
    rw [Fin.lt_def, hπsel, hπsel, hsel, hsel]
    exact hanti _ _ (by have : i.1 < j.1 := hij; wr_omega) (hplace _ j.2)
  have p3 : 0 < (sel ⟨0, by wr_omega⟩).1 := by
    rw [hlo]; obtain ⟨h, -⟩ := g0; wr_omega
  have p4 : (sel ⟨r - 1, by wr_omega⟩).1 < u - 1 := by
    rw [hhi]; obtain ⟨h, -⟩ := gu; wr_omega
  have p5 : 0 < (I.π (sel ⟨r - 1, by wr_omega⟩)).1 := by
    rw [hπsel, hhi]; obtain ⟨-, h⟩ := gj0; rw [hπj0] at h; wr_omega
  have p6 : (I.π (sel ⟨0, by wr_omega⟩)).1 < u - 1 := by
    rw [hπsel, hlo]; obtain ⟨-, h⟩ := gju; rw [hπju] at h; wr_omega
  rcases hs : l108SoleM πw u (l108Lo rs r c) (l108Hi rs r c) with _ | m
  · -- no sole guard: the four extreme paths
    have hns : ∀ m < u, ¬ L108Sole πw (l108Lo rs r c) (l108Hi rs r c) m := by
      intro m hm hsole
      rw [l108SoleM, List.find?_eq_none] at hs
      exact hs m (List.mem_range.mpr hm) (decide_eq_true hsole)
    obtain ⟨f1, f2, f3, f4, f5, f6, f7, f8⟩ := l108_fallback hlohi hhiu hu2 hv hj0 hju hπj0 hπju
      hcr0 hcr1 ⟨g0, gu, gj0, gju⟩ hns
    refine ⟨⟨by wr_omega, sel, p1, p2, p3, p4, p5, p6,
      [⟨0, by wr_omega⟩, ⟨πw.idxOf (u - 1), hju⟩, ⟨πw.idxOf 0, hj0⟩, ⟨u - 1, by wr_omega⟩],
      Or.inr ⟨_, _, _, _, rfl, ?_⟩⟩, c, hc, rfl, ?_⟩
    · simp only [Fin.lt_def, hπfin, hlo, hhi]
      exact ⟨f1, f2, f3, f4, f5, f6, f7, f8⟩
    · show _ = l108GuardWords πw u _ _
      simp [l108GuardWords, hs]
  · -- a sole guard
    have hm : m < u := List.mem_range.mp (List.mem_of_find?_eq_some hs)
    have hsole : L108Sole πw (l108Lo rs r c) (l108Hi rs r c) m := by
      have hs' := hs
      rw [l108SoleM] at hs'
      have h1 := List.find?_some hs'
      simp only [decide_eq_true_eq] at h1
      exact h1
    refine ⟨⟨by wr_omega, sel, p1, p2, p3, p4, p5, p6, [⟨m, hm⟩], Or.inl ⟨_, rfl, ?_⟩⟩, c, hc, rfl,
      ?_⟩
    · simp only [Fin.lt_def, hπfin, hlo, hhi]
      exact hsole
    · show _ = l108GuardWords πw u _ _
      simp [l108GuardWords, hs]

end SplitInput

end

end MinorDecomp
