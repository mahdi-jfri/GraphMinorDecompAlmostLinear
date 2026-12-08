module

public import MinorDecomp.Grid.WallFlat
import MinorDecomp.Wram.FastArithHook

/-!
# Elementary wall reachability and cross-cut separation

Helper lemmas on the elementary `h × r`-wall (`elemWallAdj h r`) used to prove the two
`[KKR, Section 3]` flat-wall facts in `MinorDecomp/Wall/KKRFlatness.lean`:

* Reachability primitives (`reach_horiz`, `reach_c0_left`, `reach_c1_right`, `reach_c2_right`,
  `reach_c3_left`).
* Cross-cut separation (`HasElemCrossSep`, `HasElemCrossSepEither`, `elemWall_exists_crossSep`):
  for `3 ≤ h, 3 ≤ r`, any two edge/vertex carriers not both on the outer boundary and not in a
  common brick yield three pairwise disjoint connected sets realizing a cross over the four corners.
* `elemWallAdj_in_brick`: every edge of `elemWallAdj h r` lies in at least one brick.
-/

namespace MinorDecomp

/-! ## Section 1: Elementary wall reachability primitives -/

public lemma elemWallAdj_horiz {h r i j : ℕ} (hi : i < h) (hj : j + 1 < 2 * r)
    (hc1 : isElemWallCorner h r i j = false) (hc2 : isElemWallCorner h r i (j + 1) = false) :
    (elemWallAdj h r).Adj (gridVertex (2 * r) i j) (gridVertex (2 * r) i (j + 1)) :=
  ⟨i, j, i, j + 1, rfl, rfl, hi, by omega, hi, hj, hc1, hc2, Or.inl ⟨rfl, Or.inl rfl⟩⟩

public lemma elemWallAdj_vert {h r i j : ℕ} (hi : i + 1 < h) (hj : j < 2 * r)
    (hpar : i % 2 = j % 2)
    (hc1 : isElemWallCorner h r i j = false) (hc2 : isElemWallCorner h r (i + 1) j = false) :
    (elemWallAdj h r).Adj (gridVertex (2 * r) i j) (gridVertex (2 * r) (i + 1) j) :=
  ⟨i, j, i + 1, j, rfl, rfl, by omega, hj, hi, hj, hc1, hc2, Or.inr ⟨rfl, Or.inl ⟨rfl, hpar⟩⟩⟩

public lemma not_corner_of_inner_row {h r i j : ℕ} (hi1 : 0 < i) (hi2 : i + 1 < h) :
    isElemWallCorner h r i j = false := by
  rw [isElemWallCorner_eq_false_iff]; split_ifs <;> refine ⟨?_, ?_⟩ <;> intro ⟨_, _⟩ <;> omega

public lemma not_corner_of_inner_col {h r i j : ℕ} (hj1 : 0 < j) (hj2 : j + 1 < 2 * r) :
    isElemWallCorner h r i j = false := by
  rw [isElemWallCorner_eq_false_iff]; split_ifs <;> refine ⟨?_, ?_⟩ <;> intro ⟨_, _⟩ <;> omega

private lemma not_corner_not_last {h r i j : ℕ} (hi : i + 1 < h) (hj : j + 1 < 2 * r) :
    isElemWallCorner h r i j = false := by
  rw [isElemWallCorner_eq_false_iff]; split_ifs <;> refine ⟨?_, ?_⟩ <;> intro ⟨_, _⟩ <;> omega

private lemma not_corner_bot_even {h r j : ℕ} (hp : h % 2 = 0) (hj : j + 1 < 2 * r) :
    isElemWallCorner h r (h - 1) j = false := by
  rw [isElemWallCorner_eq_false_iff, ite_eq_left hp]; refine ⟨?_, ?_⟩ <;> intro ⟨_, _⟩ <;> omega

private lemma not_corner_bot_odd {h r j : ℕ} (hh : 2 ≤ h) (hp : h % 2 ≠ 0) (hj : 0 < j) :
    isElemWallCorner h r (h - 1) j = false := by
  rw [isElemWallCorner_eq_false_iff, ite_eq_right hp]; refine ⟨?_, ?_⟩ <;> intro ⟨_, _⟩ <;> omega

private lemma top_col_le_of_not_corner {h r j : ℕ} (hj : j < 2 * r)
    (hc : isElemWallCorner h r 0 j = false) : j ≤ 2 * r - 2 := by
  rw [isElemWallCorner_eq_false_iff] at hc; split_ifs at hc <;> omega

private lemma bot_even_col_le_of_not_corner {h r j : ℕ} (hp : h % 2 = 0) (hj : j < 2 * r)
    (hc : isElemWallCorner h r (h - 1) j = false) : j ≤ 2 * r - 2 := by
  rw [isElemWallCorner_eq_false_iff, ite_eq_left hp] at hc; omega

private lemma bot_odd_col_ge_of_not_corner {h r j : ℕ} (hp : h % 2 ≠ 0)
    (hc : isElemWallCorner h r (h - 1) j = false) : 1 ≤ j := by
  rw [isElemWallCorner_eq_false_iff, ite_eq_right hp] at hc; omega

private lemma not_corner_bot_step_right {h r i : ℕ} (hr : 2 ≤ r) (hi : i + 1 < h) :
    isElemWallCorner h r (i + 1) (2 * r - 2 + i % 2) = false := by
  rw [isElemWallCorner_eq_false_iff]; split_ifs <;> refine ⟨?_, ?_⟩ <;> intro ⟨_, _⟩ <;> omega

private lemma not_corner_bot_step_left {h r i : ℕ} (hr : 2 ≤ r) (hi : i + 1 < h) :
    isElemWallCorner h r (i + 1) (i % 2) = false := by
  rw [isElemWallCorner_eq_false_iff]; split_ifs <;> refine ⟨?_, ?_⟩ <;> intro ⟨_, _⟩ <;> omega

private lemma not_corner_top_step_right {h r i : ℕ} (hr : 2 ≤ r) (hi0 : 0 < i) (hi : i < h) :
    isElemWallCorner h r (i - 1) (2 * r - 2 + (i - 1) % 2) = false := by
  rw [isElemWallCorner_eq_false_iff]; split_ifs <;> refine ⟨?_, ?_⟩ <;> intro ⟨_, _⟩ <;> omega

private lemma not_corner_vert_up {h r a k : ℕ} (hr : 2 ≤ r) (ha0 : 0 < a) (ha : a < h)
    (hk1 : 1 ≤ k) (hk2 : k + 1 < 2 * r) (hpar : k % 2 = a % 2) :
    isElemWallCorner h r (a - 1) (k - 1) = false ∧ isElemWallCorner h r (a - 1) (k + 1) = false := by
  constructor <;> (rw [isElemWallCorner_eq_false_iff]; split_ifs <;> refine ⟨?_, ?_⟩ <;> intro ⟨_, _⟩ <;> omega)

private lemma not_corner_vert_down {h r a k : ℕ} (hr : 2 ≤ r) (ha : a + 2 < h)
    (hk1 : 1 ≤ k) (hk2 : k + 1 < 2 * r) (hpar : k % 2 = a % 2) :
    isElemWallCorner h r (a + 2) (k - 1) = false ∧ isElemWallCorner h r (a + 2) (k + 1) = false := by
  constructor <;> (rw [isElemWallCorner_eq_false_iff]; split_ifs <;> refine ⟨?_, ?_⟩ <;> intro ⟨_, _⟩ <;> omega)

private lemma not_corner_bot_row_between {h r j₁ j₂ j : ℕ} (hh : 2 ≤ h) (hr : 2 ≤ r)
    (hj₁ : j₁ < 2 * r) (hj₂ : j₂ < 2 * r)
    (hc₁ : isElemWallCorner h r (h - 1) j₁ = false) (hc₂ : isElemWallCorner h r (h - 1) j₂ = false)
    (h1 : min j₁ j₂ ≤ j) (h2 : j ≤ max j₁ j₂) : isElemWallCorner h r (h - 1) j = false := by
  by_cases hp : h % 2 = 0
  · have := bot_even_col_le_of_not_corner hp hj₁ hc₁
    have := bot_even_col_le_of_not_corner hp hj₂ hc₂
    exact not_corner_bot_even hp (by omega)
  · have := bot_odd_col_ge_of_not_corner hp hc₁
    have := bot_odd_col_ge_of_not_corner hp hc₂
    exact not_corner_bot_odd (by omega) hp (by omega)

private lemma brick_col_eq {r a lo : ℕ} (hmod : lo % 2 = a % 2) (hhi : lo + 2 < 2 * r) :
    (lo - a % 2) / 2 + 1 < r ∧ 2 * ((lo - a % 2) / 2) + a % 2 = lo := by omega

private lemma brick_col_prev_row {r a lo : ℕ} (ha : 0 < a) (hmod : lo % 2 ≠ a % 2) (hhi : lo + 2 < 2 * r) :
    (lo - (a - 1) % 2) / 2 + 1 < r ∧ 2 * ((lo - (a - 1) % 2) / 2) + (a - 1) % 2 = lo := by omega

private lemma brick_col_ne {r a lo : ℕ} (hmod : lo % 2 ≠ a % 2) (h1 : 1 ≤ lo) (hhi : lo + 1 < 2 * r) :
    (lo - 1 - a % 2) / 2 + 1 < r ∧ 2 * ((lo - 1 - a % 2) / 2) + a % 2 + 1 = lo := by omega

private lemma brick_col_sub2 {r a j : ℕ} (hmod : j % 2 = a % 2) (h2 : 2 ≤ j) (hhi : j < 2 * r) :
    (j - 2 - a % 2) / 2 + 1 < r ∧ 2 * ((j - 2 - a % 2) / 2) + a % 2 + 2 = j := by omega

private lemma brick_col_left {r a j : ℕ} (hmod : j % 2 = a % 2) (h2 : 2 ≤ j) (hhi : j < 2 * r) :
    ((j - a % 2) / 2 - 1) + 1 < r ∧ 2 * ((j - a % 2) / 2 - 1) + a % 2 + 2 = j := by omega

private lemma four_pts_pair_span {a b c d : ℕ}
    (hab : a = b ∨ a + 1 = b ∨ b + 1 = a) (hcd : c = d ∨ c + 1 = d ∨ d + 1 = c) :
    (min a c ≤ b ∧ b ≤ max a c ∧ min a c ≤ d ∧ d ≤ max a c) ∨
    (min a d ≤ b ∧ b ≤ max a d ∧ min a d ≤ c ∧ c ≤ max a d) ∨
    (min b c ≤ a ∧ a ≤ max b c ∧ min b c ≤ d ∧ d ≤ max b c) ∨
    (min b d ≤ a ∧ a ≤ max b d ∧ min b d ≤ c ∧ c ≤ max b d) := by
  have hord : ∀ {x y z w : ℕ}, x ≤ y → y ≤ x + 1 → z ≤ w → w ≤ z + 1 →
      (min x z ≤ y ∧ y ≤ max x z ∧ min x z ≤ w ∧ w ≤ max x z) ∨
      (min x w ≤ y ∧ y ≤ max x w ∧ min x w ≤ z ∧ z ≤ max x w) ∨
      (min y z ≤ x ∧ x ≤ max y z ∧ min y z ≤ w ∧ w ≤ max y z) := by
    intro x y z w hxy hxy1 hzw hzw1
    rcases le_total x z with h1 | h1 <;> rcases le_total y w with h2 | h2
    · exact Or.inr (Or.inl (by omega))
    · by_cases hz : z = x
      · exact Or.inr (Or.inr (by omega))
      · exact Or.inl (by omega)
    · by_cases hx : x = z
      · exact Or.inr (Or.inl (by omega))
      · exact Or.inl (by omega)
    · exact Or.inr (Or.inr (by omega))
  rcases le_total a b with h1 | h1 <;> rcases le_total c d with h2 | h2
  · rcases hord h1 (by omega) h2 (by omega) with h | h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inl h))
  · rcases hord h1 (by omega) h2 (by omega) with h | h | h
    · exact Or.inr (Or.inl h)
    · exact Or.inl h
    · exact Or.inr (Or.inr (Or.inr h))
  · rcases hord h1 (by omega) h2 (by omega) with h | h | h
    · exact Or.inr (Or.inr (Or.inl h))
    · exact Or.inr (Or.inr (Or.inr h))
    · exact Or.inl h
  · rcases hord h1 (by omega) h2 (by omega) with h | h | h
    · exact Or.inr (Or.inr (Or.inr h))
    · exact Or.inr (Or.inr (Or.inl h))
    · exact Or.inr (Or.inl h)

private lemma four_intervals_common {off B1 B2 B3 B4 x₁ x₂ y₁ y₂ : ℕ}
    (hx : x₁ = x₂ ∨ x₁ + 1 = x₂ ∨ x₂ + 1 = x₁) (hy : y₁ = y₂ ∨ y₁ + 1 = y₂ ∨ y₂ + 1 = y₁)
    (h1 : 2 * B1 + off ≤ x₁ ∧ x₁ ≤ 2 * B1 + off + 2 ∧ 2 * B1 + off ≤ y₁ ∧ y₁ ≤ 2 * B1 + off + 2)
    (h2 : 2 * B2 + off ≤ x₁ ∧ x₁ ≤ 2 * B2 + off + 2 ∧ 2 * B2 + off ≤ y₂ ∧ y₂ ≤ 2 * B2 + off + 2)
    (h3 : 2 * B3 + off ≤ x₂ ∧ x₂ ≤ 2 * B3 + off + 2 ∧ 2 * B3 + off ≤ y₁ ∧ y₁ ≤ 2 * B3 + off + 2)
    (h4 : 2 * B4 + off ≤ x₂ ∧ x₂ ≤ 2 * B4 + off + 2 ∧ 2 * B4 + off ≤ y₂ ∧ y₂ ≤ 2 * B4 + off + 2) :
    (2 * B1 + off ≤ x₂ ∧ x₂ ≤ 2 * B1 + off + 2 ∧ 2 * B1 + off ≤ y₂ ∧ y₂ ≤ 2 * B1 + off + 2) ∨
    (2 * B2 + off ≤ x₂ ∧ x₂ ≤ 2 * B2 + off + 2 ∧ 2 * B2 + off ≤ y₁ ∧ y₁ ≤ 2 * B2 + off + 2) ∨
    (2 * B3 + off ≤ x₁ ∧ x₁ ≤ 2 * B3 + off + 2 ∧ 2 * B3 + off ≤ y₂ ∧ y₂ ≤ 2 * B3 + off + 2) ∨
    (2 * B4 + off ≤ x₁ ∧ x₁ ≤ 2 * B4 + off + 2 ∧ 2 * B4 + off ≤ y₁ ∧ y₁ ≤ 2 * B4 + off + 2) := by
  rcases four_pts_pair_span hx hy with s | s | s | s
  · exact Or.inl ⟨le_trans (le_min h1.1 h1.2.2.1) s.1, le_trans s.2.1 (max_le h1.2.1 h1.2.2.2),
      le_trans (le_min h1.1 h1.2.2.1) s.2.2.1, le_trans s.2.2.2 (max_le h1.2.1 h1.2.2.2)⟩
  · exact Or.inr (Or.inl ⟨le_trans (le_min h2.1 h2.2.2.1) s.1, le_trans s.2.1 (max_le h2.2.1 h2.2.2.2),
      le_trans (le_min h2.1 h2.2.2.1) s.2.2.1, le_trans s.2.2.2 (max_le h2.2.1 h2.2.2.2)⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨le_trans (le_min h3.1 h3.2.2.1) s.1, le_trans s.2.1 (max_le h3.2.1 h3.2.2.2),
      le_trans (le_min h3.1 h3.2.2.1) s.2.2.1, le_trans s.2.2.2 (max_le h3.2.1 h3.2.2.2)⟩))
  · exact Or.inr (Or.inr (Or.inr ⟨le_trans (le_min h4.1 h4.2.2.1) s.1, le_trans s.2.1 (max_le h4.2.1 h4.2.2.2),
      le_trans (le_min h4.1 h4.2.2.1) s.2.2.1, le_trans s.2.2.2 (max_le h4.2.1 h4.2.2.2)⟩))

/-- Horizontal reachability in `(elemWallAdj h r).induce S` along row `i` between `j₁` and `j₂`. -/
public lemma reach_horiz {h r : ℕ} {S : Set ℕ} {i j₁ j₂ : ℕ}
    (hi : i < h) (hj₁ : j₁ < 2 * r) (hj₂ : j₂ < 2 * r)
    (hseg : ∀ j, min j₁ j₂ ≤ j → j ≤ max j₁ j₂ →
      isElemWallCorner h r i j = false ∧ gridVertex (2 * r) i j ∈ S) :
    ((elemWallAdj h r).induce S).Reachable
      ⟨gridVertex (2 * r) i j₁, (hseg j₁ (min_le_left _ _) (le_max_left _ _)).2⟩
      ⟨gridVertex (2 * r) i j₂, (hseg j₂ (min_le_right _ _) (le_max_right _ _)).2⟩ := by
  have hle : ∀ a b, (hab : a ≤ b) → (hb : b < 2 * r) →
      (hall : ∀ j, a ≤ j → j ≤ b → isElemWallCorner h r i j = false ∧ gridVertex (2 * r) i j ∈ S) →
      ((elemWallAdj h r).induce S).Reachable
        ⟨gridVertex (2 * r) i a, (hall a (le_refl a) hab).2⟩
        ⟨gridVertex (2 * r) i b, (hall b hab (le_refl b)).2⟩ := by
    intro a b hab hb hall
    induction b with
    | zero =>
      have : a = 0 := by omega
      subst this; exact SimpleGraph.Reachable.refl _
    | succ b ih =>
      by_cases heq : a = b + 1
      · subst heq; exact SimpleGraph.Reachable.refl _
      · have ih' := ih (by omega) (by omega) (fun j h1 h2 => hall j h1 (by omega))
        have hadj : ((elemWallAdj h r).induce S).Adj
            ⟨gridVertex (2 * r) i b, (hall b (by omega) (by omega)).2⟩
            ⟨gridVertex (2 * r) i (b + 1), (hall (b + 1) (by omega) (le_refl _)).2⟩ :=
          elemWallAdj_horiz hi hb (hall b (by omega) (by omega)).1
            (hall (b + 1) (by omega) (le_refl _)).1
        exact ih'.trans hadj.reachable
  by_cases h12 : j₁ ≤ j₂
  · exact hle j₁ j₂ h12 hj₂ (fun j h1 h2 => hseg j (by omega) (by omega))
  · exact (hle j₂ j₁ (by omega) hj₁ (fun j h1 h2 => hseg j (by omega) (by omega))).symm

/-- Reachability up the left strip `j ∈ {0, 1}` from `(i, j)` (`i < h - 1`, `j ≤ 1`) to `c₀ = (0, 0)`. -/
public lemma reach_c0_left {h r : ℕ} (hh : 2 ≤ h) (hr : 2 ≤ r) {S : Set ℕ} {i j : ℕ}
    (hi : i + 1 < h) (hj : j ≤ 1)
    (hS : ∀ i' j', i' ≤ i → j' ≤ 1 → gridVertex (2 * r) i' j' ∈ S) :
    ((elemWallAdj h r).induce S).Reachable
      ⟨gridVertex (2 * r) i j, hS i j (le_refl i) hj⟩
      ⟨elemWallCorner h r 0, hS 0 0 (Nat.zero_le i) (by omega)⟩ := by
  have hnc : ∀ i' j', i' < h - 1 → j' ≤ 1 → isElemWallCorner h r i' j' = false :=
    fun _ _ hi' hj' => not_corner_not_last (by omega) (by omega)
  induction i generalizing j with
  | zero =>
    exact reach_horiz (by omega) (by omega) (by omega)
      (fun j' h1 h2 => ⟨hnc 0 j' (by omega) (by omega), hS 0 j' (le_refl 0) (by omega)⟩)
  | succ i ih =>
    let jup := i % 2
    have hjup : jup ≤ 1 := by omega
    have hstep_h : ((elemWallAdj h r).induce S).Reachable
        ⟨gridVertex (2 * r) (i + 1) j, hS (i + 1) j (le_refl _) hj⟩
        ⟨gridVertex (2 * r) (i + 1) jup, hS (i + 1) jup (le_refl _) hjup⟩ :=
      reach_horiz (by omega) (by omega) (by omega)
        (fun j' h1 h2 => ⟨hnc (i + 1) j' (by omega) (by omega), hS (i + 1) j' (le_refl _) (by omega)⟩)
    have hstep_v : ((elemWallAdj h r).induce S).Adj
        ⟨gridVertex (2 * r) (i + 1) jup, hS (i + 1) jup (le_refl _) hjup⟩
        ⟨gridVertex (2 * r) i jup, hS i jup (by omega) hjup⟩ :=
      (elemWallAdj_vert (by omega) (by omega) (by omega : i % 2 = jup % 2)
        (hnc i jup (by omega) hjup) (hnc (i + 1) jup (by omega) hjup)).symm
    exact (hstep_h.trans hstep_v.reachable).trans
      (ih (by omega) hjup (fun i' j' hi' hj' => hS i' j' (by omega) hj'))

/-- Reachability up the right strip `j ∈ {2r - 2, 2r - 1}` from `(i, j)` (`i < h - 1`, `2r - 2 ≤ j`)
to `c₁ = (0, 2r - 2)`. -/
public lemma reach_c1_right {h r : ℕ} (hh : 2 ≤ h) (hr : 2 ≤ r) {S : Set ℕ} {i j : ℕ}
    (hi : i + 1 < h) (hj1 : 2 * r - 2 ≤ j) (hj2 : j < 2 * r)
    (hnc0 : isElemWallCorner h r i j = false)
    (hS : ∀ i' j', i' ≤ i → 2 * r - 2 ≤ j' → j' < 2 * r →
      isElemWallCorner h r i' j' = false → gridVertex (2 * r) i' j' ∈ S) :
    ((elemWallAdj h r).induce S).Reachable
      ⟨gridVertex (2 * r) i j, hS i j (le_refl i) hj1 hj2 hnc0⟩
      ⟨elemWallCorner h r 1, hS 0 (2 * r - 2) (Nat.zero_le i) (le_refl _) (by omega)
        (not_corner_of_inner_col (by omega) (by omega))⟩ := by
  have hnc_pos : ∀ i' j', 0 < i' → i' + 1 < h → isElemWallCorner h r i' j' = false :=
    fun _ _ h1 h2 => not_corner_of_inner_row h1 h2
  have hnc_ev : ∀ i', i' + 1 < h → isElemWallCorner h r i' (2 * r - 2) = false :=
    fun _ _ => not_corner_of_inner_col (by omega) (by omega)
  induction i generalizing j with
  | zero =>
    have hj_eq : j = 2 * r - 2 := by have := top_col_le_of_not_corner hj2 hnc0; omega
    subst hj_eq; exact SimpleGraph.Reachable.refl _
  | succ i ih =>
    let jup := 2 * r - 2 + i % 2
    have hjup1 : 2 * r - 2 ≤ jup := by omega
    have hjup2 : jup < 2 * r := by omega
    have hnc_i : isElemWallCorner h r i jup = false := by
      by_cases hi0 : i = 0
      · subst hi0; exact hnc_ev 0 (by omega)
      · exact hnc_pos i jup (by omega) (by omega)
    have hnc_i1 : isElemWallCorner h r (i + 1) jup = false := hnc_pos (i + 1) jup (by omega) hi
    have hstep_h : ((elemWallAdj h r).induce S).Reachable
        ⟨gridVertex (2 * r) (i + 1) j, hS (i + 1) j (le_refl _) hj1 hj2 hnc0⟩
        ⟨gridVertex (2 * r) (i + 1) jup, hS (i + 1) jup (le_refl _) hjup1 hjup2 hnc_i1⟩ :=
      reach_horiz (by omega) hj2 hjup2
        (fun j' h1 h2 => ⟨hnc_pos (i + 1) j' (by omega) hi,
          hS (i + 1) j' (le_refl _) (by omega) (by omega) (hnc_pos (i + 1) j' (by omega) hi)⟩)
    have hstep_v : ((elemWallAdj h r).induce S).Adj
        ⟨gridVertex (2 * r) (i + 1) jup, hS (i + 1) jup (le_refl _) hjup1 hjup2 hnc_i1⟩
        ⟨gridVertex (2 * r) i jup, hS i jup (by omega) hjup1 hjup2 hnc_i⟩ :=
      (elemWallAdj_vert (by omega) hjup2 (by omega : i % 2 = jup % 2) hnc_i hnc_i1).symm
    exact (hstep_h.trans hstep_v.reachable).trans
      (ih (by omega) hjup1 hjup2 hnc_i (fun i' j' hi' h1 h2 hc => hS i' j' (by omega) h1 h2 hc))

/-- Reachability down the right strip `j ∈ {2r - 2, 2r - 1}` from `(i, j)` (`0 < i`, `2r - 2 ≤ j`)
to `c₂`. -/
public lemma reach_c2_right {h r : ℕ} (hh : 2 ≤ h) (hr : 2 ≤ r) {S : Set ℕ} {i j : ℕ}
    (hi0 : 0 < i) (hi : i < h) (hj1 : 2 * r - 2 ≤ j) (hj2 : j < 2 * r)
    (hnc0 : isElemWallCorner h r i j = false)
    (hS : ∀ i' j', i ≤ i' → i' < h → 2 * r - 2 ≤ j' → j' < 2 * r →
      isElemWallCorner h r i' j' = false → gridVertex (2 * r) i' j' ∈ S) :
    ((elemWallAdj h r).induce S).Reachable
      ⟨gridVertex (2 * r) i j, hS i j (le_refl i) hi hj1 hj2 hnc0⟩
      ⟨elemWallCorner h r 2, by
        dsimp [elemWallCorner]; split_ifs with hp
        · exact hS (h - 1) (2 * r - 2) (by omega) (by omega) (le_refl _) (by omega)
            (not_corner_bot_even hp (by omega))
        · exact hS (h - 1) (2 * r - 1) (by omega) (by omega) (by omega) (by omega)
            (not_corner_bot_odd (by omega) hp (by omega))⟩ := by
  have hstep_ind : ∀ d, ∀ i j, d = h - 1 - i → 0 < i → (hi : i < h) → (hj1 : 2 * r - 2 ≤ j) → (hj2 : j < 2 * r) →
      (hnc : isElemWallCorner h r i j = false) →
      (hS' : ∀ i' j', i ≤ i' → i' < h → 2 * r - 2 ≤ j' → j' < 2 * r →
        isElemWallCorner h r i' j' = false → gridVertex (2 * r) i' j' ∈ S) →
      ((elemWallAdj h r).induce S).Reachable
        ⟨gridVertex (2 * r) i j, hS' i j (le_refl i) hi hj1 hj2 hnc⟩
        ⟨elemWallCorner h r 2, by
          dsimp [elemWallCorner]; split_ifs with hp
          · exact hS' (h - 1) (2 * r - 2) (by omega) (by omega) (le_refl _) (by omega)
              (not_corner_bot_even hp (by omega))
          · exact hS' (h - 1) (2 * r - 1) (by omega) (by omega) (by omega) (by omega)
              (not_corner_bot_odd (by omega) hp (by omega))⟩ := by
    intro d
    induction d with
    | zero =>
      intro i j hd hi0 hi hj1 hj2 hnc hS'
      have hil : i = h - 1 := by omega
      subst hil
      dsimp [elemWallCorner]
      split_ifs with hp
      · have hjeq : j = 2 * r - 2 := by have := bot_even_col_le_of_not_corner hp hj2 hnc; omega
        subst hjeq; exact SimpleGraph.Reachable.refl _
      · exact reach_horiz (by omega) hj2 (by omega) (fun j' h1 h2 =>
          ⟨not_corner_bot_odd (by omega) hp (by omega),
            hS' (h - 1) j' (le_refl _) (by omega) (by omega) (by omega) (not_corner_bot_odd (by omega) hp (by omega))⟩)
    | succ d ih =>
      intro i j hd hi0 hi hj1 hj2 hnc hS'
      have hilt : i + 1 < h := by omega
      let jdn := 2 * r - 2 + i % 2
      have hnc_i : isElemWallCorner h r i jdn = false := not_corner_of_inner_row hi0 hilt
      have hnc_i1 : isElemWallCorner h r (i + 1) jdn = false := not_corner_bot_step_right hr hilt
      have hstep_h : ((elemWallAdj h r).induce S).Reachable
          ⟨gridVertex (2 * r) i j, hS' i j (le_refl i) hi hj1 hj2 hnc⟩
          ⟨gridVertex (2 * r) i jdn, hS' i jdn (le_refl i) hi (by omega) (by omega) hnc_i⟩ :=
        reach_horiz hi hj2 (by omega) (fun j' h1 h2 =>
          ⟨not_corner_of_inner_row hi0 hilt,
            hS' i j' (le_refl i) hi (by omega) (by omega) (not_corner_of_inner_row hi0 hilt)⟩)
      have hstep_v : ((elemWallAdj h r).induce S).Adj
          ⟨gridVertex (2 * r) i jdn, hS' i jdn (le_refl i) hi (by omega) (by omega) hnc_i⟩
          ⟨gridVertex (2 * r) (i + 1) jdn, hS' (i + 1) jdn (by omega) hilt (by omega) (by omega) hnc_i1⟩ :=
        elemWallAdj_vert hilt (by omega) (by omega : i % 2 = jdn % 2) hnc_i hnc_i1
      exact (hstep_h.trans hstep_v.reachable).trans
        (ih (i + 1) jdn (by omega) (by omega) hilt (by omega) (by omega) hnc_i1
          (fun i' j' h1 h2 h3 h4 hc => hS' i' j' (by omega) h2 h3 h4 hc))
  exact hstep_ind (h - 1 - i) i j rfl hi0 hi hj1 hj2 hnc0 hS

/-- Reachability down the left strip `j ∈ {0, 1}` from `(i, j)` (`0 < i`, `j ≤ 1`) to `c₃`. -/
public lemma reach_c3_left {h r : ℕ} (hh : 2 ≤ h) (hr : 2 ≤ r) {S : Set ℕ} {i j : ℕ}
    (hi0 : 0 < i) (hi : i < h) (hj : j ≤ 1)
    (hnc0 : isElemWallCorner h r i j = false)
    (hS : ∀ i' j', i ≤ i' → i' < h → j' ≤ 1 →
      isElemWallCorner h r i' j' = false → gridVertex (2 * r) i' j' ∈ S) :
    ((elemWallAdj h r).induce S).Reachable
      ⟨gridVertex (2 * r) i j, hS i j (le_refl i) hi hj hnc0⟩
      ⟨elemWallCorner h r 3, by
        dsimp [elemWallCorner]; split_ifs with hp
        · exact hS (h - 1) 0 (by omega) (by omega) (by omega) (not_corner_bot_even hp (by omega))
        · exact hS (h - 1) 1 (by omega) (by omega) (by omega) (not_corner_bot_odd (by omega) hp (by omega))⟩ := by
  have hstep_ind : ∀ d, ∀ i j, d = h - 1 - i → 0 < i → (hi : i < h) → (hj : j ≤ 1) →
      (hnc : isElemWallCorner h r i j = false) →
      (hS' : ∀ i' j', i ≤ i' → i' < h → j' ≤ 1 →
        isElemWallCorner h r i' j' = false → gridVertex (2 * r) i' j' ∈ S) →
      ((elemWallAdj h r).induce S).Reachable
        ⟨gridVertex (2 * r) i j, hS' i j (le_refl i) hi hj hnc⟩
        ⟨elemWallCorner h r 3, by
          dsimp [elemWallCorner]; split_ifs with hp
          · exact hS' (h - 1) 0 (by omega) (by omega) (by omega) (not_corner_bot_even hp (by omega))
          · exact hS' (h - 1) 1 (by omega) (by omega) (by omega) (not_corner_bot_odd (by omega) hp (by omega))⟩ := by
    intro d
    induction d with
    | zero =>
      intro i j hd hi0 hi hj hnc hS'
      have hil : i = h - 1 := by omega
      subst hil
      dsimp [elemWallCorner]
      split_ifs with hp
      · exact reach_horiz (by omega) (by omega) (by omega) (fun j' h1 h2 =>
          ⟨not_corner_bot_even hp (by omega),
            hS' (h - 1) j' (le_refl _) (by omega) (by omega) (not_corner_bot_even hp (by omega))⟩)
      · have hjeq : j = 1 := by have := bot_odd_col_ge_of_not_corner hp hnc; omega
        subst hjeq; exact SimpleGraph.Reachable.refl _
    | succ d ih =>
      intro i j hd hi0 hi hj hnc hS'
      have hilt : i + 1 < h := by omega
      let jdn := i % 2
      have hnc_i : isElemWallCorner h r i jdn = false := not_corner_of_inner_row hi0 hilt
      have hnc_i1 : isElemWallCorner h r (i + 1) jdn = false := not_corner_bot_step_left hr hilt
      have hstep_h : ((elemWallAdj h r).induce S).Reachable
          ⟨gridVertex (2 * r) i j, hS' i j (le_refl i) hi hj hnc⟩
          ⟨gridVertex (2 * r) i jdn, hS' i jdn (le_refl i) hi (by omega) hnc_i⟩ :=
        reach_horiz hi (by omega) (by omega) (fun j' h1 h2 =>
          ⟨not_corner_of_inner_row hi0 hilt,
            hS' i j' (le_refl i) hi (by omega) (not_corner_of_inner_row hi0 hilt)⟩)
      have hstep_v : ((elemWallAdj h r).induce S).Adj
          ⟨gridVertex (2 * r) i jdn, hS' i jdn (le_refl i) hi (by omega) hnc_i⟩
          ⟨gridVertex (2 * r) (i + 1) jdn, hS' (i + 1) jdn (by omega) hilt (by omega) hnc_i1⟩ :=
        elemWallAdj_vert hilt (by omega) (by omega : i % 2 = jdn % 2) hnc_i hnc_i1
      exact (hstep_h.trans hstep_v.reachable).trans
        (ih (i + 1) jdn (by omega) (by omega) hilt (by omega) hnc_i1
          (fun i' j' h1 h2 h3 hc => hS' i' j' (by omega) h2 h3 hc))
  exact hstep_ind (h - 1 - i) i j rfl hi0 hi hj hnc0 hS

/-! ## Section 2: Elementary wall cross-cut theorem -/

/-- A 3-way vertex separation in `elemWallAdj h r` creating a cross via any jump between `p₁` and
`p₂`: three pairwise disjoint sets `S_A, S_B, S_Q` containing `(c_{s₀}, p₁)`, `(p₂, c_{s₂})`, and
`(c_{s₁}, c_{s₃})` respectively, with each pair connected inside its own set. -/
@[expose] public def HasElemCrossSep (h r : ℕ) (p₁ p₂ : ℕ) : Prop :=
  ∃ (s₀ s₁ s₂ s₃ : Fin 4),
    ((s₀ = 0 ∧ s₁ = 1 ∧ s₂ = 2 ∧ s₃ = 3) ∨ (s₀ = 1 ∧ s₁ = 2 ∧ s₂ = 3 ∧ s₃ = 0)) ∧
    ∃ (S_A S_B S_Q : Set ℕ),
      Disjoint S_A S_B ∧ Disjoint S_A S_Q ∧ Disjoint S_B S_Q ∧
      (∃ hc0 : elemWallCorner h r s₀ ∈ S_A, ∃ hp1 : p₁ ∈ S_A,
        ((elemWallAdj h r).induce S_A).Reachable ⟨elemWallCorner h r s₀, hc0⟩ ⟨p₁, hp1⟩) ∧
      (∃ hp2 : p₂ ∈ S_B, ∃ hc2 : elemWallCorner h r s₂ ∈ S_B,
        ((elemWallAdj h r).induce S_B).Reachable ⟨p₂, hp2⟩ ⟨elemWallCorner h r s₂, hc2⟩) ∧
      (∃ hc1 : elemWallCorner h r s₁ ∈ S_Q, ∃ hc3 : elemWallCorner h r s₃ ∈ S_Q,
        ((elemWallAdj h r).induce S_Q).Reachable ⟨elemWallCorner h r s₁, hc1⟩ ⟨elemWallCorner h r s₃, hc3⟩)

/-- Symmetric version: either `(p₁, p₂)` or `(p₂, p₁)` admits an elementary cross separation. -/
@[expose] public def HasElemCrossSepEither (h r p₁ p₂ : ℕ) : Prop :=
  HasElemCrossSep h r p₁ p₂ ∨ HasElemCrossSep h r p₂ p₁

/-- Horizontal row separator Type I (`0 < k < h - 1`): separates any `(i₁, j₁)` with
`i₁ < k ∧ j₁ < 2r - 2` from any `(i₂, j₂)` with `k < i₂ ∧ 2 ≤ j₂`. -/
private lemma rowCutI {h r k i₁ j₁ i₂ j₂ : ℕ} (hh : 3 ≤ h) (hr : 3 ≤ r)
    (hk1 : 0 < k) (hk2 : k + 1 < h)
    (hi₁ : i₁ < k) (hj₁ : j₁ < 2 * r - 2) (_hc₁ : isElemWallCorner h r i₁ j₁ = false)
    (hi₂ : k < i₂) (hi₂h : i₂ < h) (hj₂1 : 2 ≤ j₂) (hj₂2 : j₂ < 2 * r)
    (hc₂ : isElemWallCorner h r i₂ j₂ = false) :
    HasElemCrossSep h r (gridVertex (2 * r) i₁ j₁) (gridVertex (2 * r) i₂ j₂) := by
  let S_A : Set ℕ := {v | ∃ i j, v = gridVertex (2 * r) i j ∧ i < k ∧ j < 2 * r - 2}
  let S_B : Set ℕ := {v | ∃ i j, v = gridVertex (2 * r) i j ∧ k < i ∧ i < h ∧ 2 ≤ j ∧ j < 2 * r}
  let S_Q : Set ℕ := {v | ∃ i j, v = gridVertex (2 * r) i j ∧ i < h ∧ j < 2 * r ∧
    ((i < k ∧ 2 * r - 2 ≤ j) ∨ i = k ∨ (k < i ∧ j ≤ 1))}
  have hAB : Disjoint S_A S_B := by
    rw [Set.disjoint_left]; rintro _ ⟨a, b, rfl, ha, hb⟩ ⟨c, d, heq, hc, _, _, hd⟩
    have := gridVertex_inj (by omega) hd heq; omega
  have hAQ : Disjoint S_A S_Q := by
    rw [Set.disjoint_left]; rintro _ ⟨a, b, rfl, ha, hb⟩ ⟨c, d, heq, _, hd, hq⟩
    have := gridVertex_inj (by omega) hd heq; omega
  have hBQ : Disjoint S_B S_Q := by
    rw [Set.disjoint_left]; rintro _ ⟨a, b, rfl, ha, _, hb1, hb2⟩ ⟨c, d, heq, _, hd, hq⟩
    have := gridVertex_inj hb2 hd heq; omega
  refine ⟨0, 1, 2, 3, Or.inl ⟨rfl, rfl, rfl, rfl⟩, S_A, S_B, S_Q, hAB, hAQ, hBQ, ?_, ?_, ?_⟩
  · -- `c₀ = (0, 0)` reaches `(i₁, j₁)` in `S_A`
    have hc0 : elemWallCorner h r 0 ∈ S_A := ⟨0, 0, rfl, hk1, by omega⟩
    have hp1 : gridVertex (2 * r) i₁ j₁ ∈ S_A := ⟨i₁, j₁, rfl, hi₁, hj₁⟩
    refine ⟨hc0, hp1, ?_⟩
    have hto0 : ((elemWallAdj h r).induce S_A).Reachable ⟨gridVertex (2 * r) i₁ j₁, hp1⟩
        ⟨gridVertex (2 * r) i₁ 0, ⟨i₁, 0, rfl, hi₁, by omega⟩⟩ :=
      reach_horiz (by omega) (by omega) (by omega) (fun j h1 h2 =>
        ⟨not_corner_not_last (by omega) (by omega),
          show gridVertex (2 * r) i₁ j ∈ S_A from ⟨i₁, j, rfl, hi₁, by omega⟩⟩)
    have hup : ((elemWallAdj h r).induce S_A).Reachable
        ⟨gridVertex (2 * r) i₁ 0, ⟨i₁, 0, rfl, hi₁, by omega⟩⟩
        ⟨elemWallCorner h r 0, hc0⟩ :=
      reach_c0_left (by omega) (by omega) (by omega) (by omega)
        (fun i' j' hi' hj' => show gridVertex (2 * r) i' j' ∈ S_A from ⟨i', j', rfl, by omega, by omega⟩)
    exact (hto0.trans hup).symm
  · -- `(i₂, j₂)` reaches `c₂` in `S_B`
    have hp2 : gridVertex (2 * r) i₂ j₂ ∈ S_B := ⟨i₂, j₂, rfl, hi₂, hi₂h, hj₂1, hj₂2⟩
    have hc2 : elemWallCorner h r 2 ∈ S_B := by
      dsimp [elemWallCorner]; split_ifs
      · exact ⟨h - 1, 2 * r - 2, rfl, by omega, by omega, by omega, by omega⟩
      · exact ⟨h - 1, 2 * r - 1, rfl, by omega, by omega, by omega, by omega⟩
    refine ⟨hp2, hc2, ?_⟩
    have htor : ((elemWallAdj h r).induce S_B).Reachable ⟨gridVertex (2 * r) i₂ j₂, hp2⟩
        ⟨gridVertex (2 * r) i₂ (2 * r - 2), ⟨i₂, 2 * r - 2, rfl, hi₂, hi₂h, by omega, by omega⟩⟩ :=
      reach_horiz hi₂h hj₂2 (by omega) (fun j h1 h2 => by
        have hnc : isElemWallCorner h r i₂ j = false := by
          by_cases hlast : i₂ = h - 1
          · subst hlast
            exact not_corner_bot_row_between (by omega) (by omega) hj₂2 (by omega) hc₂
              (not_corner_of_inner_col (by omega) (by omega)) h1 h2
          · exact not_corner_of_inner_row (by omega) (by omega)
        exact ⟨hnc, ⟨i₂, j, rfl, hi₂, hi₂h, by omega, by omega⟩⟩)
    have hnc_ev : isElemWallCorner h r i₂ (2 * r - 2) = false :=
      not_corner_of_inner_col (by omega) (by omega)
    have hdn := reach_c2_right (by omega) (by omega) (S := S_B) (i := i₂) (j := 2 * r - 2)
      (by omega) hi₂h (le_refl _) (by omega) hnc_ev
      (fun i' j' h1 h2 h3 h4 _ => ⟨i', j', rfl, by omega, h2, by omega, h4⟩)
    exact htor.trans hdn
  · -- `c₁` reaches `c₃` in `S_Q`
    have hc1 : elemWallCorner h r 1 ∈ S_Q :=
      ⟨0, 2 * r - 2, rfl, by omega, by omega, Or.inl ⟨hk1, le_refl _⟩⟩
    have hc3 : elemWallCorner h r 3 ∈ S_Q := by
      dsimp [elemWallCorner]; split_ifs
      · exact ⟨h - 1, 0, rfl, by omega, by omega, Or.inr (Or.inr ⟨by omega, by omega⟩)⟩
      · exact ⟨h - 1, 1, rfl, by omega, by omega, Or.inr (Or.inr ⟨by omega, by omega⟩)⟩
    refine ⟨hc1, hc3, ?_⟩
    have h1 := (reach_c1_right (by omega) (by omega) (S := S_Q) (i := k) (j := 2 * r - 2)
      hk2 (le_refl _) (by omega) (not_corner_of_inner_row hk1 hk2)
      (fun i' j' hi' hj1 hj2 _ => ⟨i', j', rfl, by omega, hj2,
        if hlt : i' < k then Or.inl ⟨hlt, hj1⟩ else Or.inr (Or.inl (by omega))⟩)).symm
    have h2 : ((elemWallAdj h r).induce S_Q).Reachable
        ⟨gridVertex (2 * r) k (2 * r - 2), ⟨k, 2 * r - 2, rfl, by omega, by omega, Or.inr (Or.inl rfl)⟩⟩
        ⟨gridVertex (2 * r) k 0, ⟨k, 0, rfl, by omega, by omega, Or.inr (Or.inl rfl)⟩⟩ :=
      reach_horiz (by omega) (by omega) (by omega) (fun j h1 h2 =>
        ⟨not_corner_of_inner_row hk1 hk2,
          show gridVertex (2 * r) k j ∈ S_Q from ⟨k, j, rfl, by omega, by omega, Or.inr (Or.inl rfl)⟩⟩)
    have h3 := reach_c3_left (by omega) (by omega) (S := S_Q) (i := k) (j := 0)
      hk1 (by omega) (by omega) (not_corner_of_inner_row hk1 hk2)
      (fun i' j' hi' hi'h hj' _ => ⟨i', j', rfl, hi'h, by omega,
        if hgt : k < i' then Or.inr (Or.inr ⟨hgt, hj'⟩) else Or.inr (Or.inl (by omega))⟩)
    exact (h1.trans h2).trans h3

/-- Horizontal row separator Type II (`0 < k < h - 1`): separates any `(i₁, j₁)` with
`i₁ < k ∧ 2 ≤ j₁` from any `(i₂, j₂)` with `k < i₂ ∧ j₂ < 2r - 2`. -/
private lemma rowCutII {h r k i₁ j₁ i₂ j₂ : ℕ} (hh : 3 ≤ h) (hr : 3 ≤ r)
    (hk1 : 0 < k) (hk2 : k + 1 < h)
    (hi₁ : i₁ < k) (hj₁1 : 2 ≤ j₁) (hj₁2 : j₁ < 2 * r) (hc₁ : isElemWallCorner h r i₁ j₁ = false)
    (hi₂ : k < i₂) (hi₂h : i₂ < h) (hj₂ : j₂ < 2 * r - 2) (hc₂ : isElemWallCorner h r i₂ j₂ = false) :
    HasElemCrossSep h r (gridVertex (2 * r) i₁ j₁) (gridVertex (2 * r) i₂ j₂) := by
  let S_A : Set ℕ := {v | ∃ i j, v = gridVertex (2 * r) i j ∧ i < k ∧ 2 ≤ j ∧ j < 2 * r}
  let S_B : Set ℕ := {v | ∃ i j, v = gridVertex (2 * r) i j ∧ k < i ∧ i < h ∧ j < 2 * r - 2}
  let S_Q : Set ℕ := {v | ∃ i j, v = gridVertex (2 * r) i j ∧ i < h ∧ j < 2 * r ∧
    ((i < k ∧ j ≤ 1) ∨ i = k ∨ (k < i ∧ 2 * r - 2 ≤ j))}
  have hAB : Disjoint S_A S_B := by
    rw [Set.disjoint_left]; rintro _ ⟨a, b, rfl, ha, _, hb⟩ ⟨c, d, heq, hc, _, hd⟩
    have := gridVertex_inj hb (by omega) heq; omega
  have hAQ : Disjoint S_A S_Q := by
    rw [Set.disjoint_left]; rintro _ ⟨a, b, rfl, ha, hb1, hb2⟩ ⟨c, d, heq, _, hd, hq⟩
    have := gridVertex_inj hb2 hd heq; omega
  have hBQ : Disjoint S_B S_Q := by
    rw [Set.disjoint_left]; rintro _ ⟨a, b, rfl, ha, _, hb⟩ ⟨c, d, heq, _, hd, hq⟩
    have := gridVertex_inj (by omega) hd heq; omega
  refine ⟨1, 2, 3, 0, Or.inr ⟨rfl, rfl, rfl, rfl⟩, S_A, S_B, S_Q, hAB, hAQ, hBQ, ?_, ?_, ?_⟩
  · -- `c₁` reaches `(i₁, j₁)` in `S_A`
    have hc1 : elemWallCorner h r 1 ∈ S_A := ⟨0, 2 * r - 2, rfl, hk1, by omega, by omega⟩
    have hp1 : gridVertex (2 * r) i₁ j₁ ∈ S_A := ⟨i₁, j₁, rfl, hi₁, hj₁1, hj₁2⟩
    refine ⟨hc1, hp1, ?_⟩
    have htor : ((elemWallAdj h r).induce S_A).Reachable ⟨gridVertex (2 * r) i₁ j₁, hp1⟩
        ⟨gridVertex (2 * r) i₁ (2 * r - 2), ⟨i₁, 2 * r - 2, rfl, hi₁, by omega, by omega⟩⟩ :=
      reach_horiz (by omega) hj₁2 (by omega) (fun j h1 h2 => by
        have hnc : isElemWallCorner h r i₁ j = false := by
          by_cases h0 : i₁ = 0
          · subst h0; have := top_col_le_of_not_corner hj₁2 hc₁
            exact not_corner_not_last (by omega) (by omega)
          · exact not_corner_of_inner_row (by omega) (by omega)
        exact ⟨hnc, ⟨i₁, j, rfl, hi₁, by omega, by omega⟩⟩)
    have hnc_ev : isElemWallCorner h r i₁ (2 * r - 2) = false :=
      not_corner_of_inner_col (by omega) (by omega)
    have hup := reach_c1_right (by omega) (by omega) (S := S_A) (i := i₁) (j := 2 * r - 2)
      (by omega) (le_refl _) (by omega) hnc_ev
      (fun i' j' hi' h1 h2 _ => ⟨i', j', rfl, by omega, by omega, h2⟩)
    exact (htor.trans hup).symm
  · -- `(i₂, j₂)` reaches `c₃` in `S_B`
    have hp2 : gridVertex (2 * r) i₂ j₂ ∈ S_B := ⟨i₂, j₂, rfl, hi₂, hi₂h, hj₂⟩
    have hc3 : elemWallCorner h r 3 ∈ S_B := by
      dsimp [elemWallCorner]; split_ifs
      · exact ⟨h - 1, 0, rfl, by omega, by omega, by omega⟩
      · exact ⟨h - 1, 1, rfl, by omega, by omega, by omega⟩
    refine ⟨hp2, hc3, ?_⟩
    have htol : ((elemWallAdj h r).induce S_B).Reachable ⟨gridVertex (2 * r) i₂ j₂, hp2⟩
        ⟨gridVertex (2 * r) i₂ 1, ⟨i₂, 1, rfl, hi₂, hi₂h, by omega⟩⟩ :=
      reach_horiz hi₂h (by omega) (by omega) (fun j h1 h2 => by
        have hnc : isElemWallCorner h r i₂ j = false := by
          by_cases hlast : i₂ = h - 1
          · subst hlast
            exact not_corner_bot_row_between (by omega) (by omega) (by omega) (by omega) hc₂
              (not_corner_of_inner_col (by omega) (by omega)) h1 h2
          · exact not_corner_of_inner_row (by omega) (by omega)
        exact ⟨hnc, ⟨i₂, j, rfl, hi₂, hi₂h, by omega⟩⟩)
    have hnc1 : isElemWallCorner h r i₂ 1 = false := not_corner_of_inner_col (by omega) (by omega)
    have hdn := reach_c3_left (by omega) (by omega) (S := S_B) (i := i₂) (j := 1)
      (by omega) hi₂h (by omega) hnc1
      (fun i' j' h1 h2 h3 _ => ⟨i', j', rfl, by omega, h2, by omega⟩)
    exact htol.trans hdn
  · -- `c₂` reaches `c₀` in `S_Q`
    have hc2 : elemWallCorner h r 2 ∈ S_Q := by
      dsimp [elemWallCorner]; split_ifs
      · exact ⟨h - 1, 2 * r - 2, rfl, by omega, by omega, Or.inr (Or.inr ⟨by omega, le_refl _⟩)⟩
      · exact ⟨h - 1, 2 * r - 1, rfl, by omega, by omega, Or.inr (Or.inr ⟨by omega, by omega⟩)⟩
    have hc0 : elemWallCorner h r 0 ∈ S_Q :=
      ⟨0, 0, rfl, by omega, by omega, Or.inl ⟨hk1, by omega⟩⟩
    refine ⟨hc2, hc0, ?_⟩
    have h1 := (reach_c2_right (by omega) (by omega) (S := S_Q) (i := k) (j := 2 * r - 2)
      hk1 (by omega) (le_refl _) (by omega) (not_corner_of_inner_row hk1 hk2)
      (fun i' j' h1 h2 h3 h4 _ => ⟨i', j', rfl, h2, h4,
        if hgt : k < i' then Or.inr (Or.inr ⟨hgt, h3⟩) else Or.inr (Or.inl (by omega))⟩)).symm
    have h2 : ((elemWallAdj h r).induce S_Q).Reachable
        ⟨gridVertex (2 * r) k (2 * r - 2), ⟨k, 2 * r - 2, rfl, by omega, by omega, Or.inr (Or.inl rfl)⟩⟩
        ⟨gridVertex (2 * r) k 0, ⟨k, 0, rfl, by omega, by omega, Or.inr (Or.inl rfl)⟩⟩ :=
      reach_horiz (by omega) (by omega) (by omega) (fun j h1 h2 =>
        ⟨not_corner_of_inner_row hk1 hk2,
          show gridVertex (2 * r) k j ∈ S_Q from ⟨k, j, rfl, by omega, by omega, Or.inr (Or.inl rfl)⟩⟩)
    have h3 := reach_c0_left (by omega) (by omega) (S := S_Q) (i := k) (j := 0) hk2 (by omega)
      (fun i' j' hi' hj' => ⟨i', j', rfl, by omega, by omega,
        if hlt : i' < k then Or.inl ⟨hlt, hj'⟩ else Or.inr (Or.inl (by omega))⟩)
    exact (h1.trans h2).trans h3

/-- Vertical switching separator Type I (`a + 1 < h`, `1 ≤ k ≤ 2r - 2`, `k % 2 = a % 2`):
separates any `(i₁, j₁)` on the top-left of `(a, k)—(a + 1, k)` (`(i₁ = a ∧ j₁ < k)` or
`(a + 1 < h - 1 ∧ i₁ = a + 1 ∧ j₁ + 1 < k)`) from any `(i₂, j₂)` on the bottom-right
(`(i₂ = a + 1 ∧ k < j₂)` or `(0 < a ∧ i₂ = a ∧ k + 1 < j₂)`). -/
private lemma vertCutI {h r a k i₁ j₁ i₂ j₂ : ℕ} (hh : 3 ≤ h) (hr : 3 ≤ r)
    (ha : a + 1 < h) (hk1 : 1 ≤ k) (hk2 : k ≤ 2 * r - 2) (hpar : k % 2 = a % 2)
    (hi₁ : (i₁ = a ∧ j₁ < k) ∨ (a + 1 < h - 1 ∧ i₁ = a + 1 ∧ j₁ + 1 < k))
    (hc₁ : isElemWallCorner h r i₁ j₁ = false)
    (hi₂ : (i₂ = a + 1 ∧ k < j₂ ∧ j₂ < 2 * r) ∨ (0 < a ∧ i₂ = a ∧ k + 1 < j₂ ∧ j₂ < 2 * r))
    (hc₂ : isElemWallCorner h r i₂ j₂ = false) :
    HasElemCrossSep h r (gridVertex (2 * r) i₁ j₁) (gridVertex (2 * r) i₂ j₂) := by
  let S_A : Set ℕ := {v | ∃ i j, v = gridVertex (2 * r) i j ∧ i < h ∧ j < 2 * r ∧
    ((i < a ∧ j ≤ 1) ∨ (i = a ∧ j < k) ∨ (a + 1 < h - 1 ∧ i = a + 1 ∧ j + 1 < k))}
  let S_B : Set ℕ := {v | ∃ i j, v = gridVertex (2 * r) i j ∧ i < h ∧ j < 2 * r ∧
    ((a + 1 < i ∧ 2 * r - 2 ≤ j) ∨ (i = a + 1 ∧ k < j) ∨ (0 < a ∧ i = a ∧ k + 1 < j))}
  let S_Q : Set ℕ := {v | v ∈ elemWallVerts h r ∧ v ∉ S_A ∧ v ∉ S_B}
  have hAB : Disjoint S_A S_B := by
    clear hpar hi₁ hi₂ hc₁ hc₂; rw [Set.disjoint_left]; rintro _ ⟨i, j, rfl, _, hj, hA⟩ ⟨i', j', heq, _, hj', hB⟩
    obtain ⟨rfl, rfl⟩ := gridVertex_inj hj hj' heq; omega
  have hAQ : Disjoint S_A S_Q := Set.disjoint_left.mpr fun _ hA hQ => hQ.2.1 hA
  have hBQ : Disjoint S_B S_Q := Set.disjoint_left.mpr fun _ hB hQ => hQ.2.2 hB
  -- Helper: any `(i, j) ∈ elemWallVerts h r` with `i < a ∧ 2 ≤ j` lies in `S_Q`.
  have hQ_above : ∀ i j, i < a → 2 ≤ j → j < 2 * r → isElemWallCorner h r i j = false →
      gridVertex (2 * r) i j ∈ S_Q := by
    clear hpar hi₁ hi₂ hc₁ hc₂; intro i j hi hj1 hj2 hnc
    refine ⟨gridVertex_mem_elemWallVerts (by omega) hj2 hnc, ?_, ?_⟩
    · rintro ⟨i', j', heq, _, hj', hA⟩; obtain ⟨rfl, rfl⟩ := gridVertex_inj hj2 hj' heq; omega
    · rintro ⟨i', j', heq, _, hj', hB⟩; obtain ⟨rfl, rfl⟩ := gridVertex_inj hj2 hj' heq; omega
  have hQ_below : ∀ i j, a + 1 < i → i < h → j < 2 * r - 2 → isElemWallCorner h r i j = false →
      gridVertex (2 * r) i j ∈ S_Q := by
    clear hpar hi₁ hi₂ hc₁ hc₂; intro i j hi hih hj hnc
    refine ⟨gridVertex_mem_elemWallVerts hih (by omega) hnc, ?_, ?_⟩
    · rintro ⟨i', j', heq, _, hj', hA⟩; obtain ⟨rfl, rfl⟩ := gridVertex_inj (by omega) hj' heq; omega
    · rintro ⟨i', j', heq, _, hj', hB⟩; obtain ⟨rfl, rfl⟩ := gridVertex_inj (by omega) hj' heq; omega
  have hQ_ak : gridVertex (2 * r) a k ∈ S_Q := by
    clear hpar hi₁ hi₂ hc₁ hc₂; have hnc : isElemWallCorner h r a k = false := not_corner_of_inner_col hk1 (by omega)
    refine ⟨gridVertex_mem_elemWallVerts (by omega) (by omega) hnc, ?_, ?_⟩
    · rintro ⟨i', j', heq, _, hj', hA⟩; obtain ⟨rfl, rfl⟩ := gridVertex_inj (by omega) hj' heq; omega
    · rintro ⟨i', j', heq, _, hj', hB⟩; obtain ⟨rfl, rfl⟩ := gridVertex_inj (by omega) hj' heq; omega
  have hQ_a1k : gridVertex (2 * r) (a + 1) k ∈ S_Q := by
    clear hpar hi₁ hi₂ hc₁ hc₂; have hnc : isElemWallCorner h r (a + 1) k = false := not_corner_of_inner_col hk1 (by omega)
    refine ⟨gridVertex_mem_elemWallVerts ha (by omega) hnc, ?_, ?_⟩
    · rintro ⟨i', j', heq, _, hj', hA⟩; obtain ⟨rfl, rfl⟩ := gridVertex_inj (by omega) hj' heq; omega
    · rintro ⟨i', j', heq, _, hj', hB⟩; obtain ⟨rfl, rfl⟩ := gridVertex_inj (by omega) hj' heq; omega
  refine ⟨0, 1, 2, 3, Or.inl ⟨rfl, rfl, rfl, rfl⟩, S_A, S_B, S_Q, hAB, hAQ, hBQ, ?_, ?_, ?_⟩
  · -- `c₀ = (0, 0)` reaches `(i₁, j₁)` in `S_A`
    clear hi₂ hc₂ hAB hAQ hBQ hQ_above hQ_below hQ_ak hQ_a1k
    have hc0 : elemWallCorner h r 0 ∈ S_A := by
      clear hpar
      exact ⟨0, 0, rfl, by omega, by omega, if ha0 : 0 < a then Or.inl ⟨ha0, by omega⟩ else Or.inr (Or.inl ⟨by omega, by omega⟩)⟩
    have hp1 : gridVertex (2 * r) i₁ j₁ ∈ S_A := by
      clear hpar; rcases hi₁ with ⟨hi1, hj⟩ | ⟨ha1, hi1, hj⟩
      · exact ⟨a, j₁, by rw [hi1], by omega, by omega, Or.inr (Or.inl ⟨rfl, hj⟩)⟩
      · exact ⟨a + 1, j₁, by rw [hi1], ha, by omega, Or.inr (Or.inr ⟨ha1, rfl, hj⟩)⟩
    refine ⟨hc0, hp1, ?_⟩
    -- Helper: any `(a, j)` with `j < k` reaches `c₀` in `S_A`.
    have hrowA : ∀ j, (hj : j < k) →
        ((elemWallAdj h r).induce S_A).Reachable
          ⟨gridVertex (2 * r) a j, ⟨a, j, rfl, by omega, by omega, Or.inr (Or.inl ⟨rfl, hj⟩)⟩⟩
          ⟨elemWallCorner h r 0, hc0⟩ := by
      intro j hj
      by_cases ha0 : a = 0
      · subst ha0
        exact reach_horiz (by omega) (by omega) (by omega) (fun j' h1 h2 =>
          ⟨not_corner_not_last (by omega) (by omega),
            show gridVertex (2 * r) 0 j' ∈ S_A from ⟨0, j', rfl, by omega, by omega, Or.inr (Or.inl ⟨rfl, by omega⟩)⟩⟩)
      · let jup := (a - 1) % 2
        have hjup_le : jup ≤ 1 := by dsimp [jup]; clear hpar; omega
        have hjup_lt : jup < k := by dsimp [jup]; omega
        have hpar_up : (a - 1) % 2 = jup % 2 := by dsimp [jup]; clear hpar; omega
        have hnc_a : ∀ j', j' < k → isElemWallCorner h r a j' = false := fun j' hj' =>
          not_corner_of_inner_row (by omega) ha
        have h1 : ((elemWallAdj h r).induce S_A).Reachable
            ⟨gridVertex (2 * r) a j, ⟨a, j, rfl, by omega, by omega, Or.inr (Or.inl ⟨rfl, hj⟩)⟩⟩
            ⟨gridVertex (2 * r) a jup, ⟨a, jup, rfl, by omega, by omega, Or.inr (Or.inl ⟨rfl, hjup_lt⟩)⟩⟩ :=
          reach_horiz (by omega) (by omega) (by omega)
            (fun j' h1 h2 => ⟨hnc_a j' (by omega),
              show gridVertex (2 * r) a j' ∈ S_A from ⟨a, j', rfl, by omega, by omega, Or.inr (Or.inl ⟨rfl, by omega⟩)⟩⟩)
        have hnc_up : isElemWallCorner h r (a - 1) jup = false :=
          not_corner_not_last (by omega) (by omega)
        have h2 : ((elemWallAdj h r).induce S_A).Adj
            ⟨gridVertex (2 * r) a jup, ⟨a, jup, rfl, by omega, by omega, Or.inr (Or.inl ⟨rfl, hjup_lt⟩)⟩⟩
            ⟨gridVertex (2 * r) (a - 1) jup, ⟨a - 1, jup, rfl, by omega, by omega, Or.inl ⟨by omega, hjup_le⟩⟩⟩ := by
          have := (elemWallAdj_vert (h := h) (r := r) (i := a - 1) (j := jup) (by omega) (by omega) hpar_up
            hnc_up (by simpa [show a - 1 + 1 = a by omega] using hnc_a jup hjup_lt)).symm
          simpa [show a - 1 + 1 = a by omega] using this
        have h3 := reach_c0_left (h := h) (r := r) (by omega) (by omega) (S := S_A) (i := a - 1) (j := jup)
          (by omega) hjup_le
          (fun i' j' hi' hj' => ⟨i', j', rfl, by omega, by omega, Or.inl ⟨by omega, hj'⟩⟩)
        exact (h1.trans h2.reachable).trans h3
    rcases hi₁ with ⟨hi1, hj⟩ | ⟨ha1, hi1, hj⟩
    · subst hi1; exact (hrowA j₁ hj).symm
    · subst hi1
      -- Step from `(a + 1, j₁)` up to row `a` at `jup := a % 2 < k - 1`!
      let jup := a % 2
      have hjup_lt : jup + 1 < k := by dsimp [jup]; omega
      have hpar_up : a % 2 = jup % 2 := by dsimp [jup]; omega
      have h1 : ((elemWallAdj h r).induce S_A).Reachable
          ⟨gridVertex (2 * r) (a + 1) j₁, hp1⟩
          ⟨gridVertex (2 * r) (a + 1) jup, ⟨a + 1, jup, rfl, ha, by omega, Or.inr (Or.inr ⟨ha1, rfl, hjup_lt⟩)⟩⟩ :=
        reach_horiz ha (by omega) (by omega) (fun j' h1 h2 =>
          ⟨not_corner_of_inner_row (by omega) (by omega),
            show gridVertex (2 * r) (a + 1) j' ∈ S_A from ⟨a + 1, j', rfl, ha, by omega, Or.inr (Or.inr ⟨ha1, rfl, by omega⟩)⟩⟩)
      have hnc_a : isElemWallCorner h r a jup = false :=
        not_corner_not_last ha (by omega)
      have h2 : ((elemWallAdj h r).induce S_A).Adj
          ⟨gridVertex (2 * r) (a + 1) jup, ⟨a + 1, jup, rfl, ha, by omega, Or.inr (Or.inr ⟨ha1, rfl, hjup_lt⟩)⟩⟩
          ⟨gridVertex (2 * r) a jup, ⟨a, jup, rfl, by omega, by omega, Or.inr (Or.inl ⟨rfl, by omega⟩)⟩⟩ :=
        (elemWallAdj_vert ha (by omega) hpar_up hnc_a (not_corner_of_inner_row (by omega) (by omega))).symm
      exact ((h1.trans h2.reachable).trans (hrowA jup (by omega))).symm
  · -- `(i₂, j₂)` reaches `c₂` in `S_B`
    clear hi₁ hc₁ hAB hAQ hBQ hQ_above hQ_below hQ_ak hQ_a1k
    have hp2 : gridVertex (2 * r) i₂ j₂ ∈ S_B := by
      clear hpar; rcases hi₂ with ⟨hi2, hj1, hj2⟩ | ⟨ha0, hi2, hj1, hj2⟩
      · exact ⟨a + 1, j₂, by rw [hi2], ha, hj2, Or.inr (Or.inl ⟨rfl, hj1⟩)⟩
      · exact ⟨a, j₂, by rw [hi2], by omega, hj2, Or.inr (Or.inr ⟨ha0, rfl, hj1⟩)⟩
    have hc2 : elemWallCorner h r 2 ∈ S_B := by
      clear hpar; dsimp [elemWallCorner]; split_ifs with hp
      · refine ⟨h - 1, 2 * r - 2, rfl, by omega, by omega, ?_⟩
        by_cases hlt : a + 1 < h - 1
        · exact Or.inl ⟨hlt, le_refl _⟩
        · have hal : a + 1 = h - 1 := by omega
          have hk_lt : k < 2 * r - 2 := by
            rcases hi₂ with ⟨hi2, hj1, hj2⟩ | ⟨_, _, hj1, hj2⟩
            · rw [hi2, hal] at hc₂; have := bot_even_col_le_of_not_corner hp hj2 hc₂; omega
            · omega
          exact Or.inr (Or.inl ⟨hal.symm, hk_lt⟩)
      · exact ⟨h - 1, 2 * r - 1, rfl, by omega, by omega,
          if hlt : a + 1 < h - 1 then Or.inl ⟨hlt, by omega⟩
          else Or.inr (Or.inl ⟨by omega, by omega⟩)⟩
    refine ⟨hp2, hc2, ?_⟩
    have hrowB : ∀ j, (hj1 : k < j) → (hj2 : j < 2 * r) → isElemWallCorner h r (a + 1) j = false →
        ((elemWallAdj h r).induce S_B).Reachable
          ⟨gridVertex (2 * r) (a + 1) j, ⟨a + 1, j, rfl, ha, hj2, Or.inr (Or.inl ⟨rfl, hj1⟩)⟩⟩
          ⟨elemWallCorner h r 2, hc2⟩ := by
      intro j hj1 hj2 hncj
      by_cases hal : a + 1 = h - 1
      · clear hpar; dsimp [elemWallCorner]
        split_ifs with hp
        · have hj_le : j ≤ 2 * r - 2 := bot_even_col_le_of_not_corner hp hj2 (hal ▸ hncj)
          have h1 := reach_horiz (j₁ := j) (j₂ := 2 * r - 2) ha hj2 (by omega) (S := S_B)
            (fun j' h1 h2 =>
              ⟨hal.symm ▸ not_corner_bot_even hp (by omega),
                ⟨a + 1, j', rfl, ha, by omega, Or.inr (Or.inl ⟨rfl, by omega⟩)⟩⟩)
          simpa [hal] using h1
        · have h1 := reach_horiz (j₁ := j) (j₂ := 2 * r - 1) ha hj2 (by omega) (S := S_B)
            (fun j' h1 h2 =>
              ⟨hal.symm ▸ not_corner_bot_odd (by omega) hp (by omega),
                ⟨a + 1, j', rfl, ha, by omega, Or.inr (Or.inl ⟨rfl, by omega⟩)⟩⟩)
          simpa [hal] using h1
      · let jdn := 2 * r - 2 + (a + 1) % 2
        have hjdn_gt : k < jdn := by dsimp [jdn]; omega
        have hjdn1 : 2 * r - 2 ≤ jdn := by dsimp [jdn]; clear hpar; omega
        have hjdn2 : jdn < 2 * r := by dsimp [jdn]; clear hpar; omega
        have hpar_dn : (a + 1) % 2 = jdn % 2 := by dsimp [jdn]; clear hpar; omega
        have hnc_dn : isElemWallCorner h r (a + 2) jdn = false := not_corner_bot_step_right (by omega) (by omega)
        clear hpar
        have hnc_a1 : ∀ j', k < j' → j' < 2 * r → isElemWallCorner h r (a + 1) j' = false :=
          fun j' _ _ => not_corner_of_inner_row (by omega) (by omega)
        have h1 : ((elemWallAdj h r).induce S_B).Reachable
            ⟨gridVertex (2 * r) (a + 1) j, ⟨a + 1, j, rfl, ha, hj2, Or.inr (Or.inl ⟨rfl, hj1⟩)⟩⟩
            ⟨gridVertex (2 * r) (a + 1) jdn, ⟨a + 1, jdn, rfl, ha, hjdn2, Or.inr (Or.inl ⟨rfl, hjdn_gt⟩)⟩⟩ :=
          reach_horiz ha hj2 hjdn2
            (fun j' h1 h2 => ⟨hnc_a1 j' (by omega) (by omega),
              show gridVertex (2 * r) (a + 1) j' ∈ S_B from ⟨a + 1, j', rfl, ha, by omega, Or.inr (Or.inl ⟨rfl, by omega⟩)⟩⟩)
        have h2 : ((elemWallAdj h r).induce S_B).Adj
            ⟨gridVertex (2 * r) (a + 1) jdn, ⟨a + 1, jdn, rfl, ha, hjdn2, Or.inr (Or.inl ⟨rfl, hjdn_gt⟩)⟩⟩
            ⟨gridVertex (2 * r) (a + 2) jdn, ⟨a + 2, jdn, rfl, by omega, hjdn2, Or.inl ⟨by omega, hjdn1⟩⟩⟩ :=
          elemWallAdj_vert (by omega) hjdn2 hpar_dn (hnc_a1 jdn hjdn_gt hjdn2) hnc_dn
        have h3 := reach_c2_right (h := h) (r := r) (by omega) (by omega) (S := S_B) (i := a + 2) (j := jdn)
          (by omega) (by omega) hjdn1 hjdn2 hnc_dn
          (fun i' j' h1 h2 h3 h4 _ => ⟨i', j', rfl, h2, h4, Or.inl ⟨by omega, h3⟩⟩)
        exact (h1.trans h2.reachable).trans h3
    rcases hi₂ with ⟨hi2, hj1, hj2⟩ | ⟨ha0, hi2, hj1, hj2⟩
    · subst i₂; exact hrowB j₂ hj1 hj2 hc₂
    · subst i₂
      let jdn := 2 * r - 2 + a % 2
      have hjdn_gt : k + 1 < jdn := by dsimp [jdn]; omega
      have hjdn2 : jdn < 2 * r := by dsimp [jdn]; clear hpar; omega
      have hpar_dn : a % 2 = jdn % 2 := by dsimp [jdn]; clear hpar; omega
      have hnc_a1 : isElemWallCorner h r (a + 1) jdn = false := not_corner_bot_step_right (by omega) ha
      clear hpar
      have h1 : ((elemWallAdj h r).induce S_B).Reachable
          ⟨gridVertex (2 * r) a j₂, hp2⟩
          ⟨gridVertex (2 * r) a jdn, ⟨a, jdn, rfl, by omega, hjdn2, Or.inr (Or.inr ⟨ha0, rfl, hjdn_gt⟩)⟩⟩ :=
        reach_horiz (by omega) hj2 hjdn2 (fun j' h1 h2 =>
          ⟨not_corner_of_inner_row ha0 ha,
            show gridVertex (2 * r) a j' ∈ S_B from ⟨a, j', rfl, by omega, by omega, Or.inr (Or.inr ⟨ha0, rfl, by omega⟩)⟩⟩)
      have h2 : ((elemWallAdj h r).induce S_B).Adj
          ⟨gridVertex (2 * r) a jdn, ⟨a, jdn, rfl, by omega, hjdn2, Or.inr (Or.inr ⟨ha0, rfl, hjdn_gt⟩)⟩⟩
          ⟨gridVertex (2 * r) (a + 1) jdn, ⟨a + 1, jdn, rfl, ha, hjdn2, Or.inr (Or.inl ⟨rfl, by omega⟩)⟩⟩ :=
        elemWallAdj_vert ha hjdn2 hpar_dn (not_corner_of_inner_row ha0 ha) hnc_a1
      exact (h1.trans h2.reachable).trans (hrowB jdn (by omega) hjdn2 hnc_a1)
  · -- `c₁` reaches `c₃` in `S_Q` through `(a, k)—(a + 1, k)`!
    clear hi₁ hi₂ hc₁ hc₂ hAB hAQ hBQ
    have hc1 : elemWallCorner h r 1 ∈ S_Q := by
      clear hpar; refine ⟨elemWallCorner_mem_verts (by omega) (by omega) 1, ?_, ?_⟩
      · rintro ⟨i', j', heq, _, hj', hA⟩; obtain ⟨rfl, rfl⟩ := gridVertex_inj (by omega) hj' heq; omega
      · rintro ⟨i', j', heq, _, hj', hB⟩; obtain ⟨rfl, rfl⟩ := gridVertex_inj (by omega) hj' heq; omega
    have hc3 : elemWallCorner h r 3 ∈ S_Q := by
      clear hpar; refine ⟨elemWallCorner_mem_verts (by omega) (by omega) 3, ?_, ?_⟩
      · rintro ⟨i', j', heq, _, hj', hA⟩
        dsimp [elemWallCorner] at heq; split_ifs at heq <;>
        · obtain ⟨rfl, rfl⟩ := gridVertex_inj (by omega) hj' heq; omega
      · rintro ⟨i', j', heq, _, hj', hB⟩
        dsimp [elemWallCorner] at heq; split_ifs at heq <;>
        · obtain ⟨rfl, rfl⟩ := gridVertex_inj (by omega) hj' heq; omega
    refine ⟨hc1, hc3, ?_⟩
    -- Part 1: `c₁` to `(a, k)` in `S_Q`
    have htop : ((elemWallAdj h r).induce S_Q).Reachable
        ⟨elemWallCorner h r 1, hc1⟩ ⟨gridVertex (2 * r) a k, hQ_ak⟩ := by
      by_cases ha0 : a = 0
      · clear hpar; subst ha0
        exact reach_horiz (by omega) (by omega) (by omega) (fun j h1 h2 => by
          have hnc : isElemWallCorner h r 0 j = false := not_corner_not_last (by omega) (by omega)
          refine ⟨hnc, gridVertex_mem_elemWallVerts (by omega) (by omega) hnc, ?_, ?_⟩
          · rintro ⟨i', j', heq, _, hj', hA⟩; obtain ⟨rfl, rfl⟩ := gridVertex_inj (by omega) hj' heq; omega
          · rintro ⟨i', j', heq, _, hj', hB⟩; obtain ⟨rfl, rfl⟩ := gridVertex_inj (by omega) hj' heq; omega)
      · have hpar_up : (a - 1) % 2 = (k + 1) % 2 := by omega
        have hnc_up : isElemWallCorner h r (a - 1) (k + 1) = false :=
          (not_corner_vert_up (by omega) (by omega) (by omega) hk1 (by omega) hpar).2
        clear hpar
        have hQ_ak1 : gridVertex (2 * r) a (k + 1) ∈ S_Q := by
          have hnc : isElemWallCorner h r a (k + 1) = false := not_corner_of_inner_row (by omega) ha
          refine ⟨gridVertex_mem_elemWallVerts (by omega) (by omega) hnc, ?_, ?_⟩
          · rintro ⟨i', j', heq, _, hj', hA⟩; obtain ⟨rfl, rfl⟩ := gridVertex_inj (by omega) hj' heq; omega
          · rintro ⟨i', j', heq, _, hj', hB⟩; obtain ⟨rfl, rfl⟩ := gridVertex_inj (by omega) hj' heq; omega
        have hQ_up : gridVertex (2 * r) (a - 1) (k + 1) ∈ S_Q :=
          hQ_above (a - 1) (k + 1) (by omega) (by omega) (by omega) hnc_up
        have h1 : ((elemWallAdj h r).induce S_Q).Reachable
            ⟨gridVertex (2 * r) (a - 1) (k + 1), hQ_up⟩
            ⟨gridVertex (2 * r) (a - 1) (2 * r - 2), hQ_above (a - 1) (2 * r - 2) (by omega) (by omega) (by omega)
              (not_corner_of_inner_col (by omega) (by omega))⟩ :=
          reach_horiz (by omega) (by omega) (by omega) (fun j h1 h2 => by
            have hnc' : isElemWallCorner h r (a - 1) j = false := by
              by_cases hj' : j = 2 * r - 1
              · have : j = k + 1 := by omega
                exact this ▸ hnc_up
              · exact not_corner_not_last (by omega) (by omega)
            exact ⟨hnc', hQ_above (a - 1) j (by omega) (by omega) (by omega) hnc'⟩)
        have h2 := reach_c1_right (by omega) (by omega) (S := S_Q) (i := a - 1) (j := 2 * r - 2)
          (by omega) (le_refl _) (by omega) (not_corner_of_inner_col (by omega) (by omega))
          (fun i' j' hi' h1 h2 hc => hQ_above i' j' (by omega) (by omega) h2 hc)
        have h3 : ((elemWallAdj h r).induce S_Q).Adj
            ⟨gridVertex (2 * r) (a - 1) (k + 1), hQ_up⟩
            ⟨gridVertex (2 * r) a (k + 1), hQ_ak1⟩ := by
          have := elemWallAdj_vert (i := a - 1) (j := k + 1) (by omega) (by omega) hpar_up
            hnc_up (by simpa [show a - 1 + 1 = a by omega] using not_corner_of_inner_row (by omega : 0 < a) ha)
          simpa [show a - 1 + 1 = a by omega] using this
        have h4 : ((elemWallAdj h r).induce S_Q).Adj
            ⟨gridVertex (2 * r) a (k + 1), hQ_ak1⟩
            ⟨gridVertex (2 * r) a k, hQ_ak⟩ :=
          (elemWallAdj_horiz (by omega) (by omega)
            (not_corner_of_inner_row (by omega) ha) (not_corner_of_inner_row (by omega) ha)).symm
        exact ((h1.trans h2).symm.trans h3.reachable).trans h4.reachable
    -- Part 2: `(a, k)` to `(a + 1, k)` in `S_Q`
    have hmid : ((elemWallAdj h r).induce S_Q).Adj
        ⟨gridVertex (2 * r) a k, hQ_ak⟩ ⟨gridVertex (2 * r) (a + 1) k, hQ_a1k⟩ :=
      elemWallAdj_vert ha (by omega) hpar.symm
        (not_corner_of_inner_col hk1 (by omega)) (not_corner_of_inner_col hk1 (by omega))
    -- Part 3: `(a + 1, k)` to `c₃` in `S_Q`
    have hbot : ((elemWallAdj h r).induce S_Q).Reachable
        ⟨gridVertex (2 * r) (a + 1) k, hQ_a1k⟩ ⟨elemWallCorner h r 3, hc3⟩ := by
      by_cases hal : a + 1 = h - 1
      · clear hpar; dsimp [elemWallCorner]
        split_ifs with hp
        · have h1 := reach_horiz (h := h) (r := r) (j₁ := k) (j₂ := 0) ha (by omega) (by omega) (S := S_Q)
            (fun j h1 h2 => by
              have hnc : isElemWallCorner h r (a + 1) j = false := hal.symm ▸ not_corner_bot_even hp (by omega)
              refine ⟨hnc, gridVertex_mem_elemWallVerts ha (by omega) hnc, ?_, ?_⟩
              · rintro ⟨i', j', heq, _, hj', hA⟩; obtain ⟨hi', hj'e⟩ := gridVertex_inj (by omega) hj' heq; omega
              · rintro ⟨i', j', heq, _, hj', hB⟩; obtain ⟨hi', hj'e⟩ := gridVertex_inj (by omega) hj' heq; omega)
          simpa [hal] using h1
        · have h1 := reach_horiz (h := h) (r := r) (j₁ := k) (j₂ := 1) ha (by omega) (by omega) (S := S_Q)
            (fun j h1 h2 => by
              have hnc : isElemWallCorner h r (a + 1) j = false := hal.symm ▸ not_corner_bot_odd (by omega) hp (by omega)
              refine ⟨hnc, gridVertex_mem_elemWallVerts ha (by omega) hnc, ?_, ?_⟩
              · rintro ⟨i', j', heq, _, hj', hA⟩; obtain ⟨hi', hj'e⟩ := gridVertex_inj (by omega) hj' heq; omega
              · rintro ⟨i', j', heq, _, hj', hB⟩; obtain ⟨hi', hj'e⟩ := gridVertex_inj (by omega) hj' heq; omega)
          simpa [hal] using h1
      · have hpar_dn : (a + 1) % 2 = (k - 1) % 2 := by omega
        have hnc_dn : isElemWallCorner h r (a + 2) (k - 1) = false :=
          (not_corner_vert_down (by omega) (by omega) hk1 (by omega) hpar).1
        clear hpar
        have hQ_a1k1 : gridVertex (2 * r) (a + 1) (k - 1) ∈ S_Q := by
          have hnc := not_corner_of_inner_row (h := h) (r := r) (i := a + 1) (j := k - 1) (by omega) (by omega)
          refine ⟨gridVertex_mem_elemWallVerts ha (by omega) hnc, ?_, ?_⟩
          · rintro ⟨i', j', heq, _, hj', hA⟩; obtain ⟨hi', hj'e⟩ := gridVertex_inj (by omega) hj' heq; omega
          · rintro ⟨i', j', heq, _, hj', hB⟩; obtain ⟨hi', hj'e⟩ := gridVertex_inj (by omega) hj' heq; omega
        have hQ_dn : gridVertex (2 * r) (a + 2) (k - 1) ∈ S_Q :=
          hQ_below (a + 2) (k - 1) (by omega) (by omega) (by omega) hnc_dn
        have h1 : ((elemWallAdj h r).induce S_Q).Adj
            ⟨gridVertex (2 * r) (a + 1) k, hQ_a1k⟩
            ⟨gridVertex (2 * r) (a + 1) (k - 1), hQ_a1k1⟩ := by
          have := (elemWallAdj_horiz (h := h) (r := r) (i := a + 1) (j := k - 1) ha (by omega)
            (not_corner_of_inner_row (by omega) (by omega))
            (not_corner_of_inner_row (by omega) (by omega))).symm
          simpa [show k - 1 + 1 = k by omega] using this
        have h2 : ((elemWallAdj h r).induce S_Q).Adj
            ⟨gridVertex (2 * r) (a + 1) (k - 1), hQ_a1k1⟩
            ⟨gridVertex (2 * r) (a + 2) (k - 1), hQ_dn⟩ :=
          elemWallAdj_vert (by omega) (by omega) hpar_dn
            (not_corner_of_inner_row (by omega) (by omega)) hnc_dn
        have h3 : ((elemWallAdj h r).induce S_Q).Reachable
            ⟨gridVertex (2 * r) (a + 2) (k - 1), hQ_dn⟩
            ⟨gridVertex (2 * r) (a + 2) 1, hQ_below (a + 2) 1 (by omega) (by omega) (by omega)
              (not_corner_of_inner_col (by omega) (by omega))⟩ :=
          reach_horiz (by omega) (by omega) (by omega) (fun j h1 h2 => by
            have hnc' : isElemWallCorner h r (a + 2) j = false := by
              by_cases hj0 : j = 0
              · have : j = k - 1 := by omega
                exact this ▸ hnc_dn
              · exact not_corner_of_inner_col (by omega) (by omega)
            exact ⟨hnc', hQ_below (a + 2) j (by omega) (by omega) (by omega) hnc'⟩)
        have h4 := reach_c3_left (by omega) (by omega) (S := S_Q) (i := a + 2) (j := 1)
          (by omega) (by omega) (by omega) (not_corner_of_inner_col (by omega) (by omega))
          (fun i' j' h1 h2 h3 hc => hQ_below i' j' (by omega) h2 (by omega) hc)
        exact ((h1.reachable.trans h2.reachable).trans h3).trans h4
    exact (htop.trans hmid.reachable).trans hbot

/-- Vertical switching separator Type II (`a + 1 < h`, `1 ≤ k ≤ 2r - 2`, `k % 2 = a % 2`):
separates any `(i₁, j₁)` on the top-right (`i₁ = a ∧ k < j₁`) from any `(i₂, j₂)` on the
bottom-left (`i₂ = a + 1 ∧ j₂ < k`). -/
private lemma vertCutII {h r a k j₁ j₂ : ℕ} (hh : 3 ≤ h) (hr : 3 ≤ r)
    (ha : a + 1 < h) (hk1 : 1 ≤ k) (hk2 : k ≤ 2 * r - 2) (hpar : k % 2 = a % 2)
    (hj₁1 : k < j₁) (hj₁2 : j₁ < 2 * r) (hc₁ : isElemWallCorner h r a j₁ = false)
    (hj₂ : j₂ < k) (hc₂ : isElemWallCorner h r (a + 1) j₂ = false) :
    HasElemCrossSep h r (gridVertex (2 * r) a j₁) (gridVertex (2 * r) (a + 1) j₂) := by
  let S_A : Set ℕ := {v | ∃ i j, v = gridVertex (2 * r) i j ∧ i < h ∧ j < 2 * r ∧
    ((i < a ∧ 2 * r - 2 ≤ j) ∨ (i = a ∧ k < j))}
  let S_B : Set ℕ := {v | ∃ i j, v = gridVertex (2 * r) i j ∧ i < h ∧ j < 2 * r ∧
    ((a + 1 < i ∧ j ≤ 1) ∨ (i = a + 1 ∧ j < k))}
  let S_Q : Set ℕ := {v | v ∈ elemWallVerts h r ∧ v ∉ S_A ∧ v ∉ S_B}
  have hAB : Disjoint S_A S_B := by
    clear hpar; rw [Set.disjoint_left]; rintro _ ⟨i, j, rfl, _, hj, hA⟩ ⟨i', j', heq, _, hj', hB⟩
    obtain ⟨rfl, rfl⟩ := gridVertex_inj hj hj' heq; omega
  have hAQ : Disjoint S_A S_Q := Set.disjoint_left.mpr fun _ hA hQ => hQ.2.1 hA
  have hBQ : Disjoint S_B S_Q := Set.disjoint_left.mpr fun _ hB hQ => hQ.2.2 hB
  have hQ_above : ∀ i j, i < a → j < 2 * r - 2 → isElemWallCorner h r i j = false →
      gridVertex (2 * r) i j ∈ S_Q := by
    clear hpar; intro i j hi hj hnc
    refine ⟨gridVertex_mem_elemWallVerts (by omega) (by omega) hnc, ?_, ?_⟩
    · rintro ⟨i', j', heq, _, hj', hA⟩; obtain ⟨rfl, rfl⟩ := gridVertex_inj (by omega) hj' heq; omega
    · rintro ⟨i', j', heq, _, hj', hB⟩; obtain ⟨rfl, rfl⟩ := gridVertex_inj (by omega) hj' heq; omega
  have hQ_below : ∀ i j, a + 1 < i → i < h → 2 ≤ j → j < 2 * r → isElemWallCorner h r i j = false →
      gridVertex (2 * r) i j ∈ S_Q := by
    clear hpar; intro i j hi hih hj1 hj2 hnc
    refine ⟨gridVertex_mem_elemWallVerts hih hj2 hnc, ?_, ?_⟩
    · rintro ⟨i', j', heq, _, hj', hA⟩; obtain ⟨rfl, rfl⟩ := gridVertex_inj hj2 hj' heq; omega
    · rintro ⟨i', j', heq, _, hj', hB⟩; obtain ⟨rfl, rfl⟩ := gridVertex_inj hj2 hj' heq; omega
  have hQ_ak : gridVertex (2 * r) a k ∈ S_Q := by
    clear hpar; have hnc : isElemWallCorner h r a k = false := not_corner_of_inner_col hk1 (by omega)
    refine ⟨gridVertex_mem_elemWallVerts (by omega) (by omega) hnc, ?_, ?_⟩
    · rintro ⟨i', j', heq, _, hj', hA⟩; obtain ⟨rfl, rfl⟩ := gridVertex_inj (by omega) hj' heq; omega
    · rintro ⟨i', j', heq, _, hj', hB⟩; obtain ⟨rfl, rfl⟩ := gridVertex_inj (by omega) hj' heq; omega
  have hQ_a1k : gridVertex (2 * r) (a + 1) k ∈ S_Q := by
    clear hpar; have hnc : isElemWallCorner h r (a + 1) k = false := not_corner_of_inner_col hk1 (by omega)
    refine ⟨gridVertex_mem_elemWallVerts ha (by omega) hnc, ?_, ?_⟩
    · rintro ⟨i', j', heq, _, hj', hA⟩; obtain ⟨rfl, rfl⟩ := gridVertex_inj (by omega) hj' heq; omega
    · rintro ⟨i', j', heq, _, hj', hB⟩; obtain ⟨rfl, rfl⟩ := gridVertex_inj (by omega) hj' heq; omega
  refine ⟨1, 2, 3, 0, Or.inr ⟨rfl, rfl, rfl, rfl⟩, S_A, S_B, S_Q, hAB, hAQ, hBQ, ?_, ?_, ?_⟩
  · -- `c₁` reaches `(a, j₁)` in `S_A`
    clear hj₂ hc₂ hAB hAQ hBQ hQ_above hQ_below hQ_ak hQ_a1k
    have hc1 : elemWallCorner h r 1 ∈ S_A := by
      clear hpar; refine ⟨0, 2 * r - 2, rfl, by omega, by omega, ?_⟩
      by_cases ha0 : 0 < a
      · exact Or.inl ⟨ha0, le_refl _⟩
      · have hae : a = 0 := by omega
        have hk_lt : k < 2 * r - 2 := by have := top_col_le_of_not_corner hj₁2 (hae ▸ hc₁); omega
        exact Or.inr ⟨hae.symm, hk_lt⟩
    have hp1 : gridVertex (2 * r) a j₁ ∈ S_A := ⟨a, j₁, rfl, by omega, hj₁2, Or.inr ⟨rfl, hj₁1⟩⟩
    refine ⟨hc1, hp1, ?_⟩
    by_cases ha0 : a = 0
    · clear hpar; subst ha0
      have hj1_le : j₁ ≤ 2 * r - 2 := top_col_le_of_not_corner hj₁2 hc₁
      exact (reach_horiz (j₁ := j₁) (j₂ := 2 * r - 2) (by omega) hj₁2 (by omega) (S := S_A)
        (fun j h1 h2 =>
          ⟨not_corner_not_last (by omega) (by omega),
            ⟨0, j, rfl, by omega, by omega, Or.inr ⟨rfl, by omega⟩⟩⟩)).symm
    · let jup := 2 * r - 2 + (a - 1) % 2
      have hjup_gt : k < jup := by dsimp [jup]; omega
      have hjup1 : 2 * r - 2 ≤ jup := by dsimp [jup]; clear hpar; omega
      have hjup2 : jup < 2 * r := by dsimp [jup]; clear hpar; omega
      have hpar_up : (a - 1) % 2 = jup % 2 := by dsimp [jup]; clear hpar; omega
      have hnc_up : isElemWallCorner h r (a - 1) jup = false := not_corner_top_step_right (by omega) (by omega) (by omega)
      clear hpar
      have h1 : ((elemWallAdj h r).induce S_A).Reachable
          ⟨gridVertex (2 * r) a j₁, hp1⟩
          ⟨gridVertex (2 * r) a jup, ⟨a, jup, rfl, by omega, hjup2, Or.inr ⟨rfl, hjup_gt⟩⟩⟩ :=
        reach_horiz (by omega) hj₁2 hjup2 (fun j h1 h2 =>
          ⟨not_corner_of_inner_row (by omega) ha,
            show gridVertex (2 * r) a j ∈ S_A from ⟨a, j, rfl, by omega, by omega, Or.inr ⟨rfl, by omega⟩⟩⟩)
      have h2 : ((elemWallAdj h r).induce S_A).Adj
          ⟨gridVertex (2 * r) a jup, ⟨a, jup, rfl, by omega, hjup2, Or.inr ⟨rfl, hjup_gt⟩⟩⟩
          ⟨gridVertex (2 * r) (a - 1) jup, ⟨a - 1, jup, rfl, by omega, hjup2, Or.inl ⟨by omega, hjup1⟩⟩⟩ := by
        have := (elemWallAdj_vert (h := h) (r := r) (i := a - 1) (j := jup) (by omega) hjup2 hpar_up
          hnc_up (by simpa [show a - 1 + 1 = a by omega] using not_corner_of_inner_row (by omega : 0 < a) ha)).symm
        simpa [show a - 1 + 1 = a by omega] using this
      have h3 := reach_c1_right (h := h) (r := r) (by omega) (by omega) (S := S_A) (i := a - 1) (j := jup)
        (by omega) hjup1 hjup2 hnc_up
        (fun i' j' hi' h1 h2 _ => ⟨i', j', rfl, by omega, h2, Or.inl ⟨by omega, h1⟩⟩)
      exact ((h1.trans h2.reachable).trans h3).symm
  · -- `(a + 1, j₂)` reaches `c₃` in `S_B`
    clear hj₁1 hj₁2 hc₁ hAB hAQ hBQ hQ_above hQ_below hQ_ak hQ_a1k
    have hp2 : gridVertex (2 * r) (a + 1) j₂ ∈ S_B := by
      clear hpar; exact ⟨a + 1, j₂, rfl, ha, by omega, Or.inr ⟨rfl, hj₂⟩⟩
    have hc3 : elemWallCorner h r 3 ∈ S_B := by
      clear hpar; dsimp [elemWallCorner]; split_ifs with hp
      · exact ⟨h - 1, 0, rfl, by omega, by omega,
          if hlt : a + 1 < h - 1 then Or.inl ⟨hlt, by omega⟩ else Or.inr ⟨by omega, by omega⟩⟩
      · refine ⟨h - 1, 1, rfl, by omega, by omega, ?_⟩
        by_cases hlt : a + 1 < h - 1
        · exact Or.inl ⟨hlt, by omega⟩
        · have hal : a + 1 = h - 1 := by omega
          have hk_gt : 1 < k := by have := bot_odd_col_ge_of_not_corner hp (hal ▸ hc₂); omega
          exact Or.inr ⟨hal.symm, hk_gt⟩
    refine ⟨hp2, hc3, ?_⟩
    by_cases hal : a + 1 = h - 1
    · clear hpar; dsimp [elemWallCorner]; split_ifs with hp
      · have h1 := reach_horiz (h := h) (r := r) (j₁ := j₂) (j₂ := 0) ha (by omega) (by omega) (S := S_B)
          (fun j h1 h2 =>
            ⟨hal.symm ▸ not_corner_bot_even hp (by omega),
              ⟨a + 1, j, rfl, ha, by omega, Or.inr ⟨rfl, by omega⟩⟩⟩)
        simpa [hal] using h1
      · have hj2_ge : 1 ≤ j₂ := bot_odd_col_ge_of_not_corner hp (hal ▸ hc₂)
        have h1 := reach_horiz (h := h) (r := r) (j₁ := j₂) (j₂ := 1) ha (by omega) (by omega) (S := S_B)
          (fun j h1 h2 =>
            ⟨hal.symm ▸ not_corner_bot_odd (by omega) hp (by omega),
              ⟨a + 1, j, rfl, ha, by omega, Or.inr ⟨rfl, by omega⟩⟩⟩)
        simpa [hal] using h1
    · let jdn := (a + 1) % 2
      have hjdn_lt : jdn < k := by dsimp [jdn]; omega
      have hjdn_le : jdn ≤ 1 := by dsimp [jdn]; clear hpar; omega
      have hpar_dn : (a + 1) % 2 = jdn % 2 := by dsimp [jdn]; clear hpar; omega
      have hnc_dn : isElemWallCorner h r (a + 2) jdn = false := not_corner_bot_step_left (by omega) (by omega)
      clear hpar
      have h1 : ((elemWallAdj h r).induce S_B).Reachable
          ⟨gridVertex (2 * r) (a + 1) j₂, hp2⟩
          ⟨gridVertex (2 * r) (a + 1) jdn, ⟨a + 1, jdn, rfl, ha, by omega, Or.inr ⟨rfl, hjdn_lt⟩⟩⟩ :=
        reach_horiz ha (by omega) (by omega) (fun j h1 h2 =>
          ⟨not_corner_of_inner_row (by omega) (by omega),
            show gridVertex (2 * r) (a + 1) j ∈ S_B from ⟨a + 1, j, rfl, ha, by omega, Or.inr ⟨rfl, by omega⟩⟩⟩)
      have h2 : ((elemWallAdj h r).induce S_B).Adj
          ⟨gridVertex (2 * r) (a + 1) jdn, ⟨a + 1, jdn, rfl, ha, by omega, Or.inr ⟨rfl, hjdn_lt⟩⟩⟩
          ⟨gridVertex (2 * r) (a + 2) jdn, ⟨a + 2, jdn, rfl, by omega, by omega, Or.inl ⟨by omega, hjdn_le⟩⟩⟩ :=
        elemWallAdj_vert (by omega) (by omega) hpar_dn (not_corner_of_inner_row (by omega) (by omega)) hnc_dn
      have h3 := reach_c3_left (h := h) (r := r) (by omega) (by omega) (S := S_B) (i := a + 2) (j := jdn)
        (by omega) (by omega) hjdn_le hnc_dn
        (fun i' j' h1 h2 h3 _ => ⟨i', j', rfl, h2, by omega, Or.inl ⟨by omega, h3⟩⟩)
      exact (h1.trans h2.reachable).trans h3
  · -- `c₂` reaches `c₀` in `S_Q` through `(a + 1, k)—(a, k)`!
    clear hj₁1 hj₁2 hc₁ hj₂ hc₂ hAB hAQ hBQ
    have hc2 : elemWallCorner h r 2 ∈ S_Q := by
      clear hpar; refine ⟨elemWallCorner_mem_verts (by omega) (by omega) 2, ?_, ?_⟩
      · rintro ⟨i', j', heq, _, hj', hA⟩
        dsimp [elemWallCorner] at heq; split_ifs at heq <;>
        · obtain ⟨rfl, rfl⟩ := gridVertex_inj (by omega) hj' heq; omega
      · rintro ⟨i', j', heq, _, hj', hB⟩
        dsimp [elemWallCorner] at heq; split_ifs at heq <;>
        · obtain ⟨rfl, rfl⟩ := gridVertex_inj (by omega) hj' heq; omega
    have hc0 : elemWallCorner h r 0 ∈ S_Q := by
      clear hpar; refine ⟨elemWallCorner_mem_verts (by omega) (by omega) 0, ?_, ?_⟩
      · rintro ⟨i', j', heq, _, hj', hA⟩; obtain ⟨rfl, rfl⟩ := gridVertex_inj (by omega) hj' heq; omega
      · rintro ⟨i', j', heq, _, hj', hB⟩; obtain ⟨rfl, rfl⟩ := gridVertex_inj (by omega) hj' heq; omega
    refine ⟨hc2, hc0, ?_⟩
    -- `(a, k)` to `c₀` in `S_Q`
    have htop : ((elemWallAdj h r).induce S_Q).Reachable
        ⟨gridVertex (2 * r) a k, hQ_ak⟩ ⟨elemWallCorner h r 0, hc0⟩ := by
      by_cases ha0 : a = 0
      · clear hpar; subst ha0
        exact reach_horiz (by omega) (by omega) (by omega) (fun j h1 h2 => by
          have hnc : isElemWallCorner h r 0 j = false := not_corner_not_last (by omega) (by omega)
          refine ⟨hnc, gridVertex_mem_elemWallVerts (by omega) (by omega) hnc, ?_, ?_⟩
          · rintro ⟨i', j', heq, _, hj', hA⟩; obtain ⟨rfl, rfl⟩ := gridVertex_inj (by omega) hj' heq; omega
          · rintro ⟨i', j', heq, _, hj', hB⟩; obtain ⟨rfl, rfl⟩ := gridVertex_inj (by omega) hj' heq; omega)
      · have hpar_up : (a - 1) % 2 = (k - 1) % 2 := by omega
        have hnc_up : isElemWallCorner h r (a - 1) (k - 1) = false :=
          (not_corner_vert_up (by omega) (by omega) (by omega) hk1 (by omega) hpar).1
        clear hpar
        have hQ_ak1 : gridVertex (2 * r) a (k - 1) ∈ S_Q := by
          have hnc : isElemWallCorner h r a (k - 1) = false := not_corner_of_inner_row (by omega) ha
          refine ⟨gridVertex_mem_elemWallVerts (by omega) (by omega) hnc, ?_, ?_⟩
          · rintro ⟨i', j', heq, _, hj', hA⟩; obtain ⟨rfl, rfl⟩ := gridVertex_inj (by omega) hj' heq; omega
          · rintro ⟨i', j', heq, _, hj', hB⟩; obtain ⟨rfl, rfl⟩ := gridVertex_inj (by omega) hj' heq; omega
        have hQ_up : gridVertex (2 * r) (a - 1) (k - 1) ∈ S_Q :=
          hQ_above (a - 1) (k - 1) (by omega) (by omega) hnc_up
        have h1 : ((elemWallAdj h r).induce S_Q).Adj
            ⟨gridVertex (2 * r) a k, hQ_ak⟩ ⟨gridVertex (2 * r) a (k - 1), hQ_ak1⟩ := by
          have := (elemWallAdj_horiz (h := h) (r := r) (i := a) (j := k - 1) (by omega) (by omega)
            (not_corner_of_inner_row (by omega) ha) (not_corner_of_inner_row (by omega) ha)).symm
          simpa [show k - 1 + 1 = k by omega] using this
        have h2 : ((elemWallAdj h r).induce S_Q).Adj
            ⟨gridVertex (2 * r) a (k - 1), hQ_ak1⟩ ⟨gridVertex (2 * r) (a - 1) (k - 1), hQ_up⟩ := by
          have := (elemWallAdj_vert (h := h) (r := r) (i := a - 1) (j := k - 1) (by omega) (by omega) hpar_up
            hnc_up (by simpa [show a - 1 + 1 = a by omega] using not_corner_of_inner_row (by omega : 0 < a) ha)).symm
          simpa [show a - 1 + 1 = a by omega] using this
        have h3 : ((elemWallAdj h r).induce S_Q).Reachable
            ⟨gridVertex (2 * r) (a - 1) (k - 1), hQ_up⟩
            ⟨gridVertex (2 * r) (a - 1) 0, hQ_above (a - 1) 0 (by omega) (by omega)
              (not_corner_not_last (by omega) (by omega))⟩ :=
          reach_horiz (by omega) (by omega) (by omega) (fun j h1 h2 =>
            ⟨not_corner_not_last (by omega) (by omega),
              hQ_above (a - 1) j (by omega) (by omega) (not_corner_not_last (by omega) (by omega))⟩)
        have h4 := reach_c0_left (h := h) (r := r) (by omega) (by omega) (S := S_Q) (i := a - 1) (j := 0)
          (by omega) (by omega)
          (fun i' j' hi' hj' => hQ_above i' j' (by omega) (by omega) (not_corner_not_last (by omega) (by omega)))
        exact ((h1.reachable.trans h2.reachable).trans h3).trans h4
    have hmid : ((elemWallAdj h r).induce S_Q).Adj
        ⟨gridVertex (2 * r) (a + 1) k, hQ_a1k⟩ ⟨gridVertex (2 * r) a k, hQ_ak⟩ :=
      (elemWallAdj_vert ha (by omega) hpar.symm
        (not_corner_of_inner_col hk1 (by omega)) (not_corner_of_inner_col hk1 (by omega))).symm
    -- `(a + 1, k)` to `c₂` in `S_Q`
    have hbot : ((elemWallAdj h r).induce S_Q).Reachable
        ⟨gridVertex (2 * r) (a + 1) k, hQ_a1k⟩ ⟨elemWallCorner h r 2, hc2⟩ := by
      by_cases hal : a + 1 = h - 1
      · clear hpar; dsimp [elemWallCorner]; split_ifs with hp
        · have h1 := reach_horiz (h := h) (r := r) (j₁ := k) (j₂ := 2 * r - 2) ha (by omega) (by omega) (S := S_Q)
            (fun j h1 h2 => by
              have hnc : isElemWallCorner h r (a + 1) j = false := hal.symm ▸ not_corner_bot_even hp (by omega)
              refine ⟨hnc, gridVertex_mem_elemWallVerts ha (by omega) hnc, ?_, ?_⟩
              · rintro ⟨i', j', heq, _, hj', hA⟩; obtain ⟨hi', hj'e⟩ := gridVertex_inj (by omega) hj' heq; omega
              · rintro ⟨i', j', heq, _, hj', hB⟩; obtain ⟨hi', hj'e⟩ := gridVertex_inj (by omega) hj' heq; omega)
          simpa [hal] using h1
        · have h1 := reach_horiz (h := h) (r := r) (j₁ := k) (j₂ := 2 * r - 1) ha (by omega) (by omega) (S := S_Q)
            (fun j h1 h2 => by
              have hnc : isElemWallCorner h r (a + 1) j = false := hal.symm ▸ not_corner_bot_odd (by omega) hp (by omega)
              refine ⟨hnc, gridVertex_mem_elemWallVerts ha (by omega) hnc, ?_, ?_⟩
              · rintro ⟨i', j', heq, _, hj', hA⟩; obtain ⟨hi', hj'e⟩ := gridVertex_inj (by omega) hj' heq; omega
              · rintro ⟨i', j', heq, _, hj', hB⟩; obtain ⟨hi', hj'e⟩ := gridVertex_inj (by omega) hj' heq; omega)
          simpa [hal] using h1
      · have hpar_dn : (a + 1) % 2 = (k + 1) % 2 := by omega
        have hnc_dn : isElemWallCorner h r (a + 2) (k + 1) = false :=
          (not_corner_vert_down (by omega) (by omega) hk1 (by omega) hpar).2
        clear hpar
        have hQ_a1k1 : gridVertex (2 * r) (a + 1) (k + 1) ∈ S_Q := by
          have hnc : isElemWallCorner h r (a + 1) (k + 1) = false := not_corner_of_inner_row (by omega) (by omega)
          refine ⟨gridVertex_mem_elemWallVerts ha (by omega) hnc, ?_, ?_⟩
          · rintro ⟨i', j', heq, _, hj', hA⟩; obtain ⟨rfl, rfl⟩ := gridVertex_inj (by omega) hj' heq; omega
          · rintro ⟨i', j', heq, _, hj', hB⟩; obtain ⟨rfl, rfl⟩ := gridVertex_inj (by omega) hj' heq; omega
        have hQ_dn : gridVertex (2 * r) (a + 2) (k + 1) ∈ S_Q :=
          hQ_below (a + 2) (k + 1) (by omega) (by omega) (by omega) (by omega) hnc_dn
        have h1 : ((elemWallAdj h r).induce S_Q).Adj
            ⟨gridVertex (2 * r) (a + 1) k, hQ_a1k⟩
            ⟨gridVertex (2 * r) (a + 1) (k + 1), hQ_a1k1⟩ :=
          elemWallAdj_horiz ha (by omega)
            (not_corner_of_inner_row (by omega) (by omega))
            (not_corner_of_inner_row (by omega) (by omega))
        have h2 : ((elemWallAdj h r).induce S_Q).Adj
            ⟨gridVertex (2 * r) (a + 1) (k + 1), hQ_a1k1⟩
            ⟨gridVertex (2 * r) (a + 2) (k + 1), hQ_dn⟩ :=
          elemWallAdj_vert (by omega) (by omega) hpar_dn
            (not_corner_of_inner_row (by omega) (by omega)) hnc_dn
        have h3 : ((elemWallAdj h r).induce S_Q).Reachable
            ⟨gridVertex (2 * r) (a + 2) (k + 1), hQ_dn⟩
            ⟨gridVertex (2 * r) (a + 2) (2 * r - 2), hQ_below (a + 2) (2 * r - 2) (by omega) (by omega) (by omega) (by omega)
              (not_corner_of_inner_col (by omega) (by omega))⟩ :=
          reach_horiz (by omega) (by omega) (by omega) (fun j h1 h2 => by
            have hnc' : isElemWallCorner h r (a + 2) j = false := by
              by_cases hj' : j = 2 * r - 1
              · have : j = k + 1 := by omega
                exact this ▸ hnc_dn
              · exact not_corner_of_inner_col (by omega) (by omega)
            exact ⟨hnc', hQ_below (a + 2) j (by omega) (by omega) (by omega) (by omega) hnc'⟩)
        have h4 := reach_c2_right (by omega) (by omega) (S := S_Q) (i := a + 2) (j := 2 * r - 2)
          (by omega) (by omega) (le_refl _) (by omega) (not_corner_of_inner_col (by omega) (by omega))
          (fun i' j' h1 h2 h3 h4 hc => hQ_below i' j' (by omega) h2 (by omega) h4 hc)
        exact ((h1.reachable.trans h2.reachable).trans h3).trans h4
    exact (hbot.symm.trans hmid.reachable).trans htop

/-- Same-row zig-zag separator (`0 < i < h - 1`, `j₁ % 2 = i % 2`, `j₂ = j₁ + 3 < 2 * r`):
separates `(i, j₂)` (to `c₁`) from `(i, j₁)` (to `c₃`) while connecting `c₀` to `c₂` through
`(i - 1, j₁ + 1) — (i, j₁ + 1) — (i, j₁ + 2) — (i + 1, j₁ + 2)`. -/
private lemma sameRowZigZag {h r i j₁ : ℕ} (hh : 3 ≤ h) (hr : 3 ≤ r)
    (hi0 : 0 < i) (hih : i + 1 < h) (hpar : j₁ % 2 = i % 2) (hj2 : j₁ + 3 < 2 * r) :
    HasElemCrossSep h r (gridVertex (2 * r) i (j₁ + 3)) (gridVertex (2 * r) i j₁) := by
  let j₂ := j₁ + 3
  let S_A : Set ℕ := {v | ∃ a b, v = gridVertex (2 * r) a b ∧ a < h ∧ b < 2 * r ∧
    ((a < i - 1 ∧ 2 * r - 2 ≤ b) ∨ (a = i - 1 ∧ (j₂ ≤ b ∨ 2 * r - 2 ≤ b)) ∨ (a = i ∧ j₂ ≤ b))}
  let S_B : Set ℕ := {v | ∃ a b, v = gridVertex (2 * r) a b ∧ a < h ∧ b < 2 * r ∧
    ((i + 1 < a ∧ b ≤ 1) ∨ (a = i + 1 ∧ (b ≤ j₁ ∨ b ≤ 1)) ∨ (a = i ∧ b ≤ j₁))}
  let S_Q : Set ℕ := {v | v ∈ elemWallVerts h r ∧ v ∉ S_A ∧ v ∉ S_B}
  have hAB : Disjoint S_A S_B := by
    clear hpar; rw [Set.disjoint_left]; rintro _ ⟨a, b, rfl, _, hb, hA⟩ ⟨c, d, heq, _, hd, hB⟩
    obtain ⟨rfl, rfl⟩ := gridVertex_inj hb hd heq; dsimp [j₂] at *; omega
  have hAQ : Disjoint S_A S_Q := Set.disjoint_left.mpr fun _ hA hQ => hQ.2.1 hA
  have hBQ : Disjoint S_B S_Q := Set.disjoint_left.mpr fun _ hB hQ => hQ.2.2 hB
  have hnc_top : ∀ b, b < 2 * r - 1 → isElemWallCorner h r (i - 1) b = false :=
    fun b hb => not_corner_not_last (by omega) (by omega)
  have hpar_top : (i - 1) % 2 = j₂ % 2 := by dsimp [j₂]; omega
  have hpar_m3 : i % 2 = (j₁ + 2) % 2 := by omega
  have hpar_m1 : (i - 1) % 2 = (j₁ + 1) % 2 := by omega
  have hnc_top_j2 : isElemWallCorner h r (i - 1) j₂ = false := by
    by_cases hi1 : i = 1
    · have : j₂ ≤ 2 * r - 2 := by dsimp [j₂]; omega
      exact not_corner_not_last (by omega) (by omega)
    · exact not_corner_of_inner_row (by omega) (by omega)
  have hnc_bot_j1 : isElemWallCorner h r (i + 1) j₁ = false := by
    by_cases hil : i + 1 = h - 1
    · by_cases hp : h % 2 = 0
      · exact hil.symm ▸ not_corner_bot_even hp (by omega)
      · exact hil.symm ▸ not_corner_bot_odd (by omega) hp (by omega)
    · exact not_corner_of_inner_row (by omega) (by omega)
  have hhj1_odd : i + 1 = h - 1 → h % 2 ≠ 0 → 1 ≤ j₁ := fun hil hp => by omega
  have hhj2_top : i = 1 → j₂ ≤ 2 * r - 2 := fun hi1 => by dsimp [j₂]; omega
  have hQ_mem : ∀ a b, a < h → b < 2 * r → isElemWallCorner h r a b = false →
      ¬ ((a < i - 1 ∧ 2 * r - 2 ≤ b) ∨ (a = i - 1 ∧ (j₂ ≤ b ∨ 2 * r - 2 ≤ b)) ∨ (a = i ∧ j₂ ≤ b)) →
      ¬ ((i + 1 < a ∧ b ≤ 1) ∨ (a = i + 1 ∧ (b ≤ j₁ ∨ b ≤ 1)) ∨ (a = i ∧ b ≤ j₁)) →
      gridVertex (2 * r) a b ∈ S_Q := by
    clear hpar; intro a b ha hb hnc hnA hnB
    refine ⟨gridVertex_mem_elemWallVerts ha hb hnc, ?_, ?_⟩
    · rintro ⟨a', b', heq, _, hb', hA⟩; obtain ⟨rfl, rfl⟩ := gridVertex_inj hb hb' heq; exact hnA hA
    · rintro ⟨a', b', heq, _, hb', hB⟩; obtain ⟨rfl, rfl⟩ := gridVertex_inj hb hb' heq; exact hnB hB
  refine ⟨1, 2, 3, 0, Or.inr ⟨rfl, rfl, rfl, rfl⟩, S_A, S_B, S_Q, hAB, hAQ, hBQ, ?_, ?_, ?_⟩
  · -- `c₁` reaches `(i, j₂)` in `S_A`
    clear hpar hpar_m3 hpar_m1 hhj1_odd
    have hc1 : elemWallCorner h r 1 ∈ S_A := by
      refine ⟨0, 2 * r - 2, rfl, by omega, by omega, ?_⟩
      by_cases hi1 : 0 < i - 1
      · exact Or.inl ⟨hi1, le_refl _⟩
      · exact Or.inr (Or.inl ⟨by omega, Or.inr (le_refl _)⟩)
    have hp1 : gridVertex (2 * r) i j₂ ∈ S_A := ⟨i, j₂, rfl, by omega, by omega, Or.inr (Or.inr ⟨rfl, le_refl _⟩)⟩
    refine ⟨hc1, hp1, ?_⟩
    have hstep_v : ((elemWallAdj h r).induce S_A).Adj
        ⟨gridVertex (2 * r) i j₂, hp1⟩
        ⟨gridVertex (2 * r) (i - 1) j₂, ⟨i - 1, j₂, rfl, by omega, by omega, Or.inr (Or.inl ⟨rfl, Or.inl (le_refl _)⟩)⟩⟩ := by
      have := (elemWallAdj_vert (h := h) (r := r) (i := i - 1) (j := j₂) (by omega) (by omega)
        hpar_top hnc_top_j2
        (by simpa [show i - 1 + 1 = i by omega] using not_corner_of_inner_row (h := h) (r := r) (i := i) (j := j₂) hi0 hih)).symm
      simpa [show i - 1 + 1 = i by omega] using this
    clear hpar_top
    by_cases hi1 : i = 1
    · have hj2_le : j₂ ≤ 2 * r - 2 := hhj2_top hi1
      have hhor : ((elemWallAdj h r).induce S_A).Reachable
          ⟨gridVertex (2 * r) (i - 1) j₂, ⟨i - 1, j₂, rfl, by omega, by omega, Or.inr (Or.inl ⟨rfl, Or.inl (le_refl _)⟩)⟩⟩
          ⟨elemWallCorner h r 1, hc1⟩ := by
        have h1 := reach_horiz (h := h) (r := r) (S := S_A) (i := i - 1) (j₁ := j₂) (j₂ := 2 * r - 2)
          (by omega) (by omega) (by omega) (fun j h1 h2 =>
            ⟨hnc_top j (by omega), show gridVertex (2 * r) (i - 1) j ∈ S_A from
              ⟨i - 1, j, rfl, by omega, by omega, Or.inr (Or.inl ⟨rfl, Or.inl (by omega)⟩)⟩⟩)
        simpa [elemWallCorner, hi1] using h1
      exact (hstep_v.reachable.trans hhor).symm
    · have hhor : ((elemWallAdj h r).induce S_A).Reachable
          ⟨gridVertex (2 * r) (i - 1) j₂, ⟨i - 1, j₂, rfl, by omega, by omega, Or.inr (Or.inl ⟨rfl, Or.inl (le_refl _)⟩)⟩⟩
          ⟨gridVertex (2 * r) (i - 1) (2 * r - 2), ⟨i - 1, 2 * r - 2, rfl, by omega, by omega,
            Or.inr (Or.inl ⟨rfl, Or.inr (le_refl _)⟩)⟩⟩ :=
        reach_horiz (by omega) (by omega) (by omega) (fun j h1 h2 =>
          ⟨not_corner_of_inner_row (by omega) (by omega),
            show gridVertex (2 * r) (i - 1) j ∈ S_A from
              ⟨i - 1, j, rfl, by omega, by omega, Or.inr (Or.inl ⟨rfl, by dsimp [j₂] at h1 h2 ⊢; omega⟩)⟩⟩)
      have hup := reach_c1_right (h := h) (r := r) (by omega) (by omega) (S := S_A) (i := i - 1) (j := 2 * r - 2)
        (by omega) (le_refl _) (by omega) (not_corner_of_inner_row (by omega) (by omega))
        (fun a' b' ha' hb1 hb2 _ => ⟨a', b', rfl, by omega, hb2,
          if hlt : a' < i - 1 then Or.inl ⟨hlt, hb1⟩ else Or.inr (Or.inl ⟨by omega, Or.inr hb1⟩)⟩)
      exact ((hstep_v.reachable.trans hhor).trans hup).symm
  · -- `(i, j₁)` reaches `c₃` in `S_B`
    clear hpar_top hpar_m3 hpar_m1 hhj2_top
    have hp2 : gridVertex (2 * r) i j₁ ∈ S_B := ⟨i, j₁, rfl, by omega, by omega, Or.inr (Or.inr ⟨rfl, le_refl _⟩)⟩
    have hc3 : elemWallCorner h r 3 ∈ S_B := by
      clear hpar; dsimp [elemWallCorner]; split_ifs with hp
      · exact ⟨h - 1, 0, rfl, by omega, by omega,
          if hlt : i + 1 < h - 1 then Or.inl ⟨hlt, by omega⟩ else Or.inr (Or.inl ⟨by omega, Or.inr (by omega)⟩)⟩
      · exact ⟨h - 1, 1, rfl, by omega, by omega,
          if hlt : i + 1 < h - 1 then Or.inl ⟨hlt, by omega⟩ else Or.inr (Or.inl ⟨by omega, Or.inr (by omega)⟩)⟩
    refine ⟨hp2, hc3, ?_⟩
    have hstep_v : ((elemWallAdj h r).induce S_B).Adj
        ⟨gridVertex (2 * r) i j₁, hp2⟩
        ⟨gridVertex (2 * r) (i + 1) j₁, ⟨i + 1, j₁, rfl, hih, by omega, Or.inr (Or.inl ⟨rfl, Or.inl (le_refl _)⟩)⟩⟩ :=
      elemWallAdj_vert hih (by omega) hpar.symm (not_corner_of_inner_row hi0 hih) hnc_bot_j1
    clear hpar
    by_cases hil : i + 1 = h - 1
    · dsimp [elemWallCorner]; split_ifs with hp
      · have h1 := reach_horiz (h := h) (r := r) (j₁ := j₁) (j₂ := 0) hih (by omega) (by omega) (S := S_B) (fun j h1 h2 =>
          ⟨hil.symm ▸ not_corner_bot_even hp (by omega),
            ⟨i + 1, j, rfl, hih, by omega, Or.inr (Or.inl ⟨rfl, Or.inl (by omega)⟩)⟩⟩)
        exact hstep_v.reachable.trans (by simpa [hil] using h1)
      · have hj1_ge : 1 ≤ j₁ := hhj1_odd hil hp
        have h1 := reach_horiz (h := h) (r := r) (j₁ := j₁) (j₂ := 1) hih (by omega) (by omega) (S := S_B) (fun j h1 h2 =>
          ⟨hil.symm ▸ not_corner_bot_odd (by omega) hp (by omega),
            ⟨i + 1, j, rfl, hih, by omega, Or.inr (Or.inl ⟨rfl, Or.inl (by omega)⟩)⟩⟩)
        exact hstep_v.reachable.trans (by simpa [hil] using h1)
    · have hhor : ((elemWallAdj h r).induce S_B).Reachable
          ⟨gridVertex (2 * r) (i + 1) j₁, ⟨i + 1, j₁, rfl, hih, by omega, Or.inr (Or.inl ⟨rfl, Or.inl (le_refl _)⟩)⟩⟩
          ⟨gridVertex (2 * r) (i + 1) 0, ⟨i + 1, 0, rfl, hih, by omega, Or.inr (Or.inl ⟨rfl, Or.inr (by omega)⟩)⟩⟩ :=
        reach_horiz hih (by omega) (by omega) (fun j h1 h2 =>
          ⟨not_corner_of_inner_row (by omega) (by omega),
            show gridVertex (2 * r) (i + 1) j ∈ S_B from
              ⟨i + 1, j, rfl, hih, by omega, Or.inr (Or.inl ⟨rfl, Or.inl (by omega)⟩)⟩⟩)
      have hdn := reach_c3_left (h := h) (r := r) (by omega) (by omega) (S := S_B) (i := i + 1) (j := 0)
        (by omega) hih (by omega) (not_corner_of_inner_row (by omega) (by omega))
        (fun a' b' ha' ha'h hb' _ => ⟨a', b', rfl, ha'h, by omega,
          if hgt : i + 1 < a' then Or.inl ⟨hgt, hb'⟩ else Or.inr (Or.inl ⟨by omega, Or.inr hb'⟩)⟩)
      exact (hstep_v.reachable.trans hhor).trans hdn
  · -- `c₂` reaches `c₀` in `S_Q`
    clear hpar hpar_top hhj1_odd hhj2_top
    have hc2 : elemWallCorner h r 2 ∈ S_Q := by
      clear hpar_m3 hpar_m1; dsimp [elemWallCorner]; split_ifs with hp
      · exact hQ_mem (h - 1) (2 * r - 2) (by omega) (by omega)
          (not_corner_bot_even hp (by omega)) (by omega) (by omega)
      · exact hQ_mem (h - 1) (2 * r - 1) (by omega) (by omega)
          (not_corner_bot_odd (by omega) hp (by omega)) (by omega) (by omega)
    have hc0 : elemWallCorner h r 0 ∈ S_Q := by
      clear hpar_m3 hpar_m1
      exact hQ_mem 0 0 (by omega) (by omega) (not_corner_not_last (by omega) (by omega))
        (by dsimp [j₂]; omega) (by omega)
    refine ⟨hc2, hc0, ?_⟩
    have hQ_t : gridVertex (2 * r) (i - 1) (j₁ + 1) ∈ S_Q := by
      clear hpar_m3 hpar_m1
      exact hQ_mem (i - 1) (j₁ + 1) (by omega) (by omega) (hnc_top (j₁ + 1) (by omega)) (by dsimp [j₂]; omega) (by omega)
    have hQ_m1 : gridVertex (2 * r) i (j₁ + 1) ∈ S_Q := by
      clear hpar_m3 hpar_m1
      exact hQ_mem i (j₁ + 1) (by omega) (by omega) (not_corner_of_inner_row hi0 hih) (by dsimp [j₂]; omega) (by omega)
    have hQ_m2 : gridVertex (2 * r) i (j₁ + 2) ∈ S_Q := by
      clear hpar_m3 hpar_m1
      exact hQ_mem i (j₁ + 2) (by omega) (by omega) (not_corner_of_inner_row hi0 hih) (by dsimp [j₂]; omega) (by omega)
    have hnc_b2 : isElemWallCorner h r (i + 1) (j₁ + 2) = false := by
      clear hpar_m3 hpar_m1; exact not_corner_of_inner_col (by omega) (by omega)
    have hQ_b : gridVertex (2 * r) (i + 1) (j₁ + 2) ∈ S_Q := by
      clear hpar_m3 hpar_m1; exact hQ_mem (i + 1) (j₁ + 2) hih (by omega) hnc_b2 (by omega) (by omega)
    -- `c₀` to `(i - 1, j₁ + 1)`
    have htop : ((elemWallAdj h r).induce S_Q).Reachable
        ⟨gridVertex (2 * r) (i - 1) (j₁ + 1), hQ_t⟩ ⟨elemWallCorner h r 0, hc0⟩ := by
      clear hpar_m3 hpar_m1
      have h1 : ((elemWallAdj h r).induce S_Q).Reachable
          ⟨gridVertex (2 * r) (i - 1) (j₁ + 1), hQ_t⟩
          ⟨gridVertex (2 * r) (i - 1) 0, hQ_mem (i - 1) 0 (by omega) (by omega) (hnc_top 0 (by omega))
            (by dsimp [j₂]; omega) (by omega)⟩ :=
        reach_horiz (by omega) (by omega) (by omega) (fun j h1 h2 =>
          ⟨hnc_top j (by omega), hQ_mem (i - 1) j (by omega) (by omega) (hnc_top j (by omega))
            (by dsimp [j₂]; omega) (by omega)⟩)
      have h2 := reach_c0_left (h := h) (r := r) (by omega) (by omega) (S := S_Q) (i := i - 1) (j := 0)
        (by omega) (by omega) (fun a' b' ha' hb' =>
          hQ_mem a' b' (by omega) (by omega) (not_corner_not_last (by omega) (by omega))
            (by dsimp [j₂]; omega) (by omega))
      exact h1.trans h2
    -- Middle 3 edges: `(i + 1, j₁ + 2) — (i, j₁ + 2) — (i, j₁ + 1) — (i - 1, j₁ + 1)`
    have hm3 : ((elemWallAdj h r).induce S_Q).Adj
        ⟨gridVertex (2 * r) (i + 1) (j₁ + 2), hQ_b⟩ ⟨gridVertex (2 * r) i (j₁ + 2), hQ_m2⟩ :=
      (elemWallAdj_vert hih (by omega) hpar_m3 (not_corner_of_inner_row hi0 hih) hnc_b2).symm
    have hm2 : ((elemWallAdj h r).induce S_Q).Adj
        ⟨gridVertex (2 * r) i (j₁ + 2), hQ_m2⟩ ⟨gridVertex (2 * r) i (j₁ + 1), hQ_m1⟩ := by
      clear hpar_m3 hpar_m1
      exact (elemWallAdj_horiz (by omega) (by omega) (not_corner_of_inner_row hi0 hih) (not_corner_of_inner_row hi0 hih)).symm
    have hm1 : ((elemWallAdj h r).induce S_Q).Adj
        ⟨gridVertex (2 * r) i (j₁ + 1), hQ_m1⟩ ⟨gridVertex (2 * r) (i - 1) (j₁ + 1), hQ_t⟩ := by
      have := (elemWallAdj_vert (h := h) (r := r) (i := i - 1) (j := j₁ + 1) (by omega) (by omega) hpar_m1
        (hnc_top (j₁ + 1) (by omega))
        (by simpa [show i - 1 + 1 = i by omega] using not_corner_of_inner_row (h := h) (r := r) (i := i) (j := j₁ + 1) hi0 hih)).symm
      simpa [show i - 1 + 1 = i by omega] using this
    -- `(i + 1, j₁ + 2)` to `c₂`
    have hbot : ((elemWallAdj h r).induce S_Q).Reachable
        ⟨gridVertex (2 * r) (i + 1) (j₁ + 2), hQ_b⟩ ⟨elemWallCorner h r 2, hc2⟩ := by
      clear hpar_m3 hpar_m1
      have h1 : ((elemWallAdj h r).induce S_Q).Reachable
          ⟨gridVertex (2 * r) (i + 1) (j₁ + 2), hQ_b⟩
          ⟨gridVertex (2 * r) (i + 1) (2 * r - 2), hQ_mem (i + 1) (2 * r - 2) hih (by omega)
            (not_corner_of_inner_col (by omega) (by omega)) (by omega) (by omega)⟩ :=
        reach_horiz hih (by omega) (by omega) (fun j h1 h2 =>
          ⟨not_corner_of_inner_col (by omega) (by omega),
            hQ_mem (i + 1) j hih (by omega) (not_corner_of_inner_col (by omega) (by omega)) (by omega) (by omega)⟩)
      have h2 := reach_c2_right (h := h) (r := r) (by omega) (by omega) (S := S_Q) (i := i + 1) (j := 2 * r - 2)
        (by omega) hih (le_refl _) (by omega) (not_corner_of_inner_col (by omega) (by omega))
        (fun a' b' ha' ha'h hb1 hb2 hnc => hQ_mem a' b' ha'h hb2 hnc (by omega) (by omega))
      exact h1.trans h2
    exact (((hbot.symm.trans hm3.reachable).trans hm2.reachable).trans hm1.reachable).trans htop

/-- Helper: if `(ia₁, ja₁)` is strictly interior, `(ia₁, ja₁) ~ (ib₁, jb₁)` (or `=`),
`(ia₂, ja₂) ~ (ib₂, jb₂)` (or `=`), and all four pairs share a brick, then all four lie in one brick. -/
private lemma four_vert_common_brick {h r ia₁ ja₁ ib₁ jb₁ ia₂ ja₂ ib₂ jb₂ : ℕ}
    (ha₁_strict : 0 < ia₁ ∧ ia₁ + 1 < h ∧ 2 ≤ ja₁ ∧ ja₁ < 2 * r - 2)
    (hstep1 : (ia₁ = ib₁ ∧ (ja₁ = jb₁ ∨ ja₁ + 1 = jb₁ ∨ jb₁ + 1 = ja₁)) ∨
      (ja₁ = jb₁ ∧ ((ia₁ + 1 = ib₁ ∧ ia₁ % 2 = ja₁ % 2) ∨ (ib₁ + 1 = ia₁ ∧ ib₁ % 2 = ja₁ % 2))))
    (hstep2 : (ia₂ = ib₂ ∧ (ja₂ = jb₂ ∨ ja₂ + 1 = jb₂ ∨ jb₂ + 1 = ja₂)) ∨
      (ja₂ = jb₂ ∧ ((ia₂ + 1 = ib₂ ∧ ia₂ % 2 = ja₂ % 2) ∨ (ib₂ + 1 = ia₂ ∧ ib₂ % 2 = ja₂ % 2))))
    {A1 B1 A2 B2 A3 B3 A4 B4 : ℕ}
    (hA1 : A1 + 1 < h) (hB1 : B1 + 1 < r)
    (_hA2 : A2 + 1 < h) (hB2 : B2 + 1 < r)
    (_hA3 : A3 + 1 < h) (hB3 : B3 + 1 < r)
    (_hA4 : A4 + 1 < h) (hB4 : B4 + 1 < r)
    (p1 : (ia₁ = A1 ∨ ia₁ = A1 + 1) ∧ 2 * B1 + A1 % 2 ≤ ja₁ ∧ ja₁ ≤ 2 * B1 + A1 % 2 + 2 ∧
          (ia₂ = A1 ∨ ia₂ = A1 + 1) ∧ 2 * B1 + A1 % 2 ≤ ja₂ ∧ ja₂ ≤ 2 * B1 + A1 % 2 + 2)
    (p2 : (ia₁ = A2 ∨ ia₁ = A2 + 1) ∧ 2 * B2 + A2 % 2 ≤ ja₁ ∧ ja₁ ≤ 2 * B2 + A2 % 2 + 2 ∧
          (ib₂ = A2 ∨ ib₂ = A2 + 1) ∧ 2 * B2 + A2 % 2 ≤ jb₂ ∧ jb₂ ≤ 2 * B2 + A2 % 2 + 2)
    (p3 : (ib₁ = A3 ∨ ib₁ = A3 + 1) ∧ 2 * B3 + A3 % 2 ≤ jb₁ ∧ jb₁ ≤ 2 * B3 + A3 % 2 + 2 ∧
          (ia₂ = A3 ∨ ia₂ = A3 + 1) ∧ 2 * B3 + A3 % 2 ≤ ja₂ ∧ ja₂ ≤ 2 * B3 + A3 % 2 + 2)
    (p4 : (ib₁ = A4 ∨ ib₁ = A4 + 1) ∧ 2 * B4 + A4 % 2 ≤ jb₁ ∧ jb₁ ≤ 2 * B4 + A4 % 2 + 2 ∧
          (ib₂ = A4 ∨ ib₂ = A4 + 1) ∧ 2 * B4 + A4 % 2 ≤ jb₂ ∧ jb₂ ≤ 2 * B4 + A4 % 2 + 2) :
    ∃ a b, a + 1 < h ∧ b + 1 < r ∧
      gridVertex (2 * r) ia₁ ja₁ ∈ elemWallBrickVerts r a b ∧
      gridVertex (2 * r) ib₁ jb₁ ∈ elemWallBrickVerts r a b ∧
      gridVertex (2 * r) ia₂ ja₂ ∈ elemWallBrickVerts r a b ∧
      gridVertex (2 * r) ib₂ jb₂ ∈ elemWallBrickVerts r a b := by
  have htry : ∀ A B, A + 1 < h → B + 1 < r →
      ((ia₁ = A ∨ ia₁ = A + 1) ∧ 2 * B + A % 2 ≤ ja₁ ∧ ja₁ ≤ 2 * B + A % 2 + 2) →
      ((ib₁ = A ∨ ib₁ = A + 1) ∧ 2 * B + A % 2 ≤ jb₁ ∧ jb₁ ≤ 2 * B + A % 2 + 2) →
      ((ia₂ = A ∨ ia₂ = A + 1) ∧ 2 * B + A % 2 ≤ ja₂ ∧ ja₂ ≤ 2 * B + A % 2 + 2) →
      ((ib₂ = A ∨ ib₂ = A + 1) ∧ 2 * B + A % 2 ≤ jb₂ ∧ jb₂ ≤ 2 * B + A % 2 + 2) →
      ∃ a b, a + 1 < h ∧ b + 1 < r ∧
        gridVertex (2 * r) ia₁ ja₁ ∈ elemWallBrickVerts r a b ∧
        gridVertex (2 * r) ib₁ jb₁ ∈ elemWallBrickVerts r a b ∧
        gridVertex (2 * r) ia₂ ja₂ ∈ elemWallBrickVerts r a b ∧
        gridVertex (2 * r) ib₂ jb₂ ∈ elemWallBrickVerts r a b := by
    intro A B hA hB q1 q2 q3 q4
    refine ⟨A, B, hA, hB, ?_, ?_, ?_, ?_⟩ <;> rw [mem_elemWallBrickVerts_iff]
    · exact ⟨ia₁, ja₁, rfl, q1.1, q1.2.1, q1.2.2⟩
    · exact ⟨ib₁, jb₁, rfl, q2.1, q2.2.1, q2.2.2⟩
    · exact ⟨ia₂, ja₂, rfl, q3.1, q3.2.1, q3.2.2⟩
    · exact ⟨ib₂, jb₂, rfl, q4.1, q4.2.1, q4.2.2⟩
  have hA_eq : ∀ {A A' x y : ℕ}, x ≠ y → (x = A ∨ x = A + 1) → (y = A ∨ y = A + 1) →
      (x = A' ∨ x = A' + 1) → (y = A' ∨ y = A' + 1) → A = A' := by
    intro _ _ _ _ _ _ _ _ _; omega
  have hdist_br : ∀ {A B x y : ℕ},
      2 * B + A % 2 ≤ x → x ≤ 2 * B + A % 2 + 2 →
      2 * B + A % 2 ≤ y → y ≤ 2 * B + A % 2 + 2 →
      x ≤ y + 2 ∧ y ≤ x + 2 := by
    intro _ _ _ _ _ _ _ _; omega
  have hrow_in_vert : ∀ {A A' x y z : ℕ}, z = y + 1 →
      (x = A ∨ x = A + 1) → (y = A ∨ y = A + 1) →
      (x = A' ∨ x = A' + 1) → (z = A' ∨ z = A' + 1) →
      x = y ∨ x = z := by
    intro _ _ _ _ _ _ _ _ _ _; omega
  have hd1 := hdist_br p1.2.1 p1.2.2.1 p1.2.2.2.2.1 p1.2.2.2.2.2
  have hd2 := hdist_br p2.2.1 p2.2.2.1 p2.2.2.2.2.1 p2.2.2.2.2.2
  have hd3 := hdist_br p3.2.1 p3.2.2.1 p3.2.2.2.2.1 p3.2.2.2.2.2
  have hd4 := hdist_br p4.2.1 p4.2.2.1 p4.2.2.2.2.1 p4.2.2.2.2.2
  rcases hstep1 with ⟨hi1eq, hj1adj⟩ | ⟨hj1eq, hi1v⟩
  · rcases hstep2 with ⟨hi2eq, hj2adj⟩ | ⟨hj2eq, hi2v⟩
    · by_cases hsame : ia₁ = ia₂
      · clear p1 p2 p3 p4 hA1 hB1 hB2 hB3 hB4
        obtain ⟨lo, hlo_le, hs1, hs2, hs3, hs4⟩ :
            ∃ lo, lo ≤ ja₁ ∧ (lo ≤ ja₁ ∧ ja₁ ≤ lo + 2) ∧ (lo ≤ jb₁ ∧ jb₁ ≤ lo + 2) ∧
              (lo ≤ ja₂ ∧ ja₂ ≤ lo + 2) ∧ (lo ≤ jb₂ ∧ jb₂ ≤ lo + 2) :=
          ⟨min (min ja₁ jb₁) (min ja₂ jb₂), by omega, by omega, by omega, by omega, by omega⟩
        have hlo_hi : lo + 2 < 2 * r := by omega
        clear hj1adj hj2adj hd1 hd2 hd3 hd4 hlo_le
        by_cases hmod : lo % 2 = ia₁ % 2
        · obtain ⟨hB, hBeq⟩ := brick_col_eq hmod hlo_hi
          clear hmod
          exact htry ia₁ ((lo - ia₁ % 2) / 2) ha₁_strict.2.1 hB
            ⟨Or.inl rfl, hBeq.symm ▸ hs1.1, hBeq.symm ▸ hs1.2⟩
            ⟨Or.inl hi1eq.symm, hBeq.symm ▸ hs2.1, hBeq.symm ▸ hs2.2⟩
            ⟨Or.inl hsame.symm, hBeq.symm ▸ hs3.1, hBeq.symm ▸ hs3.2⟩
            ⟨Or.inl (hi2eq.symm.trans hsame.symm), hBeq.symm ▸ hs4.1, hBeq.symm ▸ hs4.2⟩
        · obtain ⟨hB, hBeq⟩ := brick_col_prev_row ha₁_strict.1 hmod hlo_hi
          clear hmod
          have hia1_eq : ia₁ = (ia₁ - 1) + 1 := by omega
          exact htry (ia₁ - 1) ((lo - (ia₁ - 1) % 2) / 2) (by omega) hB
            ⟨Or.inr hia1_eq, hBeq.symm ▸ hs1.1, hBeq.symm ▸ hs1.2⟩
            ⟨Or.inr (hi1eq ▸ hia1_eq), hBeq.symm ▸ hs2.1, hBeq.symm ▸ hs2.2⟩
            ⟨Or.inr (hsame ▸ hia1_eq), hBeq.symm ▸ hs3.1, hBeq.symm ▸ hs3.2⟩
            ⟨Or.inr ((hsame.trans hi2eq) ▸ hia1_eq), hBeq.symm ▸ hs4.1, hBeq.symm ▸ hs4.2⟩
      · have hA12 : A1 = A2 := hA_eq hsame p1.1 p1.2.2.2.1 p2.1 (hi2eq ▸ p2.2.2.2.1)
        have hA23 : A2 = A3 := hA_eq hsame p2.1 (hi2eq ▸ p2.2.2.2.1) (hi1eq ▸ p3.1) p3.2.2.2.1
        have hA34 : A3 = A4 := hA_eq hsame (hi1eq ▸ p3.1) p3.2.2.2.1 (hi1eq ▸ p4.1) (hi2eq ▸ p4.2.2.2.1)
        have hr1 : ia₁ = A1 ∨ ia₁ = A1 + 1 := p1.1
        have hr2 : ib₁ = A1 ∨ ib₁ = A1 + 1 := hi1eq ▸ p1.1
        have hr3 : ia₂ = A1 ∨ ia₂ = A1 + 1 := p1.2.2.2.1
        have hr4 : ib₂ = A1 ∨ ib₂ = A1 + 1 := hi2eq ▸ p1.2.2.2.1
        have hj1a := p1.2.1; have hj1b := p1.2.2.1; have hj1c := p1.2.2.2.2.1; have hj1d := p1.2.2.2.2.2
        have hj2a := p2.2.1; have hj2b := p2.2.2.1; have hj2c := p2.2.2.2.2.1; have hj2d := p2.2.2.2.2.2
        have hj3a := p3.2.1; have hj3b := p3.2.2.1; have hj3c := p3.2.2.2.2.1; have hj3d := p3.2.2.2.2.2
        have hj4a := p4.2.1; have hj4b := p4.2.2.1; have hj4c := p4.2.2.2.2.1; have hj4d := p4.2.2.2.2.2
        rw [← hA12] at hj2a hj2b hj2c hj2d
        rw [← hA23, ← hA12] at hj3a hj3b hj3c hj3d
        rw [← hA34, ← hA23, ← hA12] at hj4a hj4b hj4c hj4d
        clear p1 p2 p3 p4 hA12 hA23 hA34
        rcases four_intervals_common hj1adj hj2adj
            ⟨hj1a, hj1b, hj1c, hj1d⟩ ⟨hj2a, hj2b, hj2c, hj2d⟩
            ⟨hj3a, hj3b, hj3c, hj3d⟩ ⟨hj4a, hj4b, hj4c, hj4d⟩ with h1 | h2 | h3 | h4
        · exact htry A1 B1 hA1 hB1 ⟨hr1, hj1a, hj1b⟩ ⟨hr2, h1.1, h1.2.1⟩ ⟨hr3, hj1c, hj1d⟩ ⟨hr4, h1.2.2.1, h1.2.2.2⟩
        · exact htry A1 B2 hA1 hB2 ⟨hr1, hj2a, hj2b⟩ ⟨hr2, h2.1, h2.2.1⟩ ⟨hr3, h2.2.2.1, h2.2.2.2⟩ ⟨hr4, hj2c, hj2d⟩
        · exact htry A1 B3 hA1 hB3 ⟨hr1, h3.1, h3.2.1⟩ ⟨hr2, hj3a, hj3b⟩ ⟨hr3, hj3c, hj3d⟩ ⟨hr4, h3.2.2.1, h3.2.2.2⟩
        · exact htry A1 B4 hA1 hB4 ⟨hr1, h4.1, h4.2.1⟩ ⟨hr2, hj4a, hj4b⟩ ⟨hr3, h4.2.2.1, h4.2.2.2⟩ ⟨hr4, hj4c, hj4d⟩
    · have hA_rows1 : ia₁ = min ia₂ ib₂ ∨ ia₁ = min ia₂ ib₂ + 1 := by
        rcases hi2v with ⟨h1, _⟩ | ⟨h1, _⟩
        · have := hrow_in_vert h1.symm p1.1 p1.2.2.2.1 p2.1 p2.2.2.2.1; omega
        · have := hrow_in_vert h1.symm p2.1 p2.2.2.2.1 p1.1 p1.2.2.2.1; omega
      have hja2_lt : ja₂ < 2 * r := by have := p1.2.2.2.2.2; omega
      have hr2 : 2 ≤ r := by omega
      clear p1 p2 p3 p4 hA1 hB1 hB2 hB3 hB4
      let A := min ia₂ ib₂
      have hA_lt : A + 1 < h := by dsimp [A]; rcases hi2v with ⟨_, _⟩ | ⟨_, _⟩ <;> omega
      have hA_par : ja₂ % 2 = A % 2 := by dsimp [A]; rcases hi2v with ⟨_, _⟩ | ⟨_, _⟩ <;> omega
      have hA_rows2 : ib₁ = A ∨ ib₁ = A + 1 := hi1eq ▸ hA_rows1
      have hia2_A : ia₂ = A ∨ ia₂ = A + 1 := by dsimp [A]; rcases hi2v with ⟨_, _⟩ | ⟨_, _⟩ <;> omega
      have hib2_A : ib₂ = A ∨ ib₂ = A + 1 := by dsimp [A]; rcases hi2v with ⟨_, _⟩ | ⟨_, _⟩ <;> omega
      clear hi2v
      by_cases hL : ja₁ ≤ ja₂ ∧ jb₁ ≤ ja₂
      · obtain ⟨hB, hBeq⟩ := brick_col_left (r := r) hA_par (by omega) hja2_lt
        clear hA_par
        exact htry A ((ja₂ - A % 2) / 2 - 1) hA_lt hB
          ⟨hA_rows1, by omega, by omega⟩ ⟨hA_rows2, by omega, by omega⟩
          ⟨hia2_A, by omega, by omega⟩ ⟨hib2_A, by omega, by omega⟩
      · have hR : ja₂ ≤ ja₁ ∧ ja₂ ≤ jb₁ := by clear hA_par; omega
        obtain ⟨hB, hBeq⟩ := brick_col_eq (r := r) hA_par (by omega)
        clear hA_par
        exact htry A ((ja₂ - A % 2) / 2) hA_lt hB
          ⟨hA_rows1, by omega, by omega⟩ ⟨hA_rows2, by omega, by omega⟩
          ⟨hia2_A, by omega, by omega⟩ ⟨hib2_A, by omega, by omega⟩
  · have hA_rows1 : ia₂ = min ia₁ ib₁ ∨ ia₂ = min ia₁ ib₁ + 1 := by
      rcases hi1v with ⟨h1, _⟩ | ⟨h1, _⟩
      · have := hrow_in_vert h1.symm p1.2.2.2.1 p1.1 p3.2.2.2.1 p3.1; omega
      · have := hrow_in_vert h1.symm p3.2.2.2.1 p3.1 p1.2.2.2.1 p1.1; omega
    have hA_rows2 : ib₂ = min ia₁ ib₁ ∨ ib₂ = min ia₁ ib₁ + 1 := by
      rcases hi1v with ⟨h1, _⟩ | ⟨h1, _⟩
      · have := hrow_in_vert h1.symm p2.2.2.2.1 p2.1 p4.2.2.2.1 p4.1; omega
      · have := hrow_in_vert h1.symm p4.2.2.2.1 p4.1 p2.2.2.2.1 p2.1; omega
    have hr2 : 2 ≤ r := by omega
    clear p1 p2 p3 p4 hA1 hB1 hB2 hB3 hB4
    let A := min ia₁ ib₁
    have hA_lt : A + 1 < h := by dsimp [A]; rcases hi1v with ⟨_, _⟩ | ⟨_, _⟩ <;> omega
    have hA_par : ja₁ % 2 = A % 2 := by dsimp [A]; rcases hi1v with ⟨_, _⟩ | ⟨_, _⟩ <;> omega
    have hia1_A : ia₁ = A ∨ ia₁ = A + 1 := by dsimp [A]; rcases hi1v with ⟨_, _⟩ | ⟨_, _⟩ <;> omega
    have hib1_A : ib₁ = A ∨ ib₁ = A + 1 := by dsimp [A]; rcases hi1v with ⟨_, _⟩ | ⟨_, _⟩ <;> omega
    have hj2_close : ja₂ = jb₂ ∨ ja₂ + 1 = jb₂ ∨ jb₂ + 1 = ja₂ := by
      rcases hstep2 with ⟨_, h⟩ | ⟨h, _⟩; exact h; exact Or.inl h
    clear hi1v hstep2
    by_cases hL : ja₂ ≤ ja₁ ∧ jb₂ ≤ ja₁
    · obtain ⟨hB, hBeq⟩ := brick_col_left (r := r) hA_par ha₁_strict.2.2.1 (by omega)
      clear hA_par
      exact htry A ((ja₁ - A % 2) / 2 - 1) hA_lt hB
        ⟨hia1_A, by omega, by omega⟩ ⟨hib1_A, by omega, by omega⟩
        ⟨hA_rows1, by omega, by omega⟩ ⟨hA_rows2, by omega, by omega⟩
    · have hR : ja₁ ≤ ja₂ ∧ ja₁ ≤ jb₂ := by clear hA_par; omega
      obtain ⟨hB, hBeq⟩ := brick_col_eq (r := r) hA_par (by omega)
      clear hA_par
      exact htry A ((ja₁ - A % 2) / 2) hA_lt hB
        ⟨hia1_A, by omega, by omega⟩ ⟨hib1_A, by omega, by omega⟩
        ⟨hA_rows1, by omega, by omega⟩ ⟨hA_rows2, by omega, by omega⟩

/-- Master elementary cross-separation lemma: if two carriers `(u₁, v₁)` and `(u₂, v₂)` in
`elemWallAdj h r` (`3 ≤ h, 3 ≤ r`) are not both contained in `elemWallOuterBoundary h r` and do
not lie in a common brick, then some `p₁ ∈ {u₁, v₁}` and `p₂ ∈ {u₂, v₂}` satisfy an elementary
cross separation. -/
public lemma elemWall_exists_crossSep {h r : ℕ} (hh : 3 ≤ h) (hr : 3 ≤ r)
    {u₁ v₁ u₂ v₂ : ℕ}
    (hu₁ : u₁ ∈ elemWallVerts h r) (hv₁ : v₁ ∈ elemWallVerts h r)
    (he₁ : u₁ = v₁ ∨ (elemWallAdj h r).Adj u₁ v₁)
    (hu₂ : u₂ ∈ elemWallVerts h r) (hv₂ : v₂ ∈ elemWallVerts h r)
    (he₂ : u₂ = v₂ ∨ (elemWallAdj h r).Adj u₂ v₂)
    (hnot_per : ¬ ((u₁ ∈ elemWallOuterBoundary h r ∧ v₁ ∈ elemWallOuterBoundary h r) ∧
      (u₂ ∈ elemWallOuterBoundary h r ∧ v₂ ∈ elemWallOuterBoundary h r)))
    (hnot_brick : ¬ ∃ a b, a + 1 < h ∧ b + 1 < r ∧
      u₁ ∈ elemWallBrickVerts r a b ∧ v₁ ∈ elemWallBrickVerts r a b ∧
      u₂ ∈ elemWallBrickVerts r a b ∧ v₂ ∈ elemWallBrickVerts r a b) :
    ∃ p₁ p₂, (p₁ = u₁ ∨ p₁ = v₁) ∧ (p₂ = u₂ ∨ p₂ = v₂) ∧ HasElemCrossSepEither h r p₁ p₂ := by
  -- Step 1: Any two vertices `(i₁, j₁), (i₂, j₂)` that do not share a brick, do not both lie on
  -- the same vertical boundary side (`j ≤ 1` or `2r - 2 ≤ j`), and do not both lie on row `0` or
  -- both on row `h - 1`, satisfy `HasElemCrossSepEither`.
  have hpair_sep : ∀ (i₁ j₁ i₂ j₂ : ℕ),
      i₁ < h → j₁ < 2 * r → isElemWallCorner h r i₁ j₁ = false →
      i₂ < h → j₂ < 2 * r → isElemWallCorner h r i₂ j₂ = false →
      (¬ ∃ a b, a + 1 < h ∧ b + 1 < r ∧
        gridVertex (2 * r) i₁ j₁ ∈ elemWallBrickVerts r a b ∧
        gridVertex (2 * r) i₂ j₂ ∈ elemWallBrickVerts r a b) →
      ¬ (j₁ ≤ 1 ∧ j₂ ≤ 1) → ¬ (2 * r - 2 ≤ j₁ ∧ 2 * r - 2 ≤ j₂) →
      (i₁ = i₂ → 0 < i₁ ∧ i₁ + 1 < h) →
      HasElemCrossSepEither h r (gridVertex (2 * r) i₁ j₁) (gridVertex (2 * r) i₂ j₂) := by
    intro i₁ j₁ i₂ j₂ hi₁ hj₁ hc₁ hi₂ hj₂ hc₂ hnb hnsL hnsR hrow_in
    by_cases hgap1 : i₁ + 2 ≤ i₂
    · by_cases h1 : j₁ < 2 * r - 2 ∧ 2 ≤ j₂
      · exact Or.inl (rowCutI hh hr (k := i₁ + 1) (by omega) (by omega) (by omega) h1.1 hc₁
          (by omega) hi₂ h1.2 hj₂ hc₂)
      · exact Or.inl (rowCutII hh hr (k := i₁ + 1) (by omega) (by omega) (by omega)
          (by omega) hj₁ hc₁ (by omega) hi₂ (by omega) hc₂)
    · by_cases hgap2 : i₂ + 2 ≤ i₁
      · by_cases h1 : j₂ < 2 * r - 2 ∧ 2 ≤ j₁
        · exact Or.inr (rowCutI hh hr (k := i₂ + 1) (by omega) (by omega) (by omega) h1.1 hc₂
            (by omega) hi₁ h1.2 hj₁ hc₁)
        · exact Or.inr (rowCutII hh hr (k := i₂ + 1) (by omega) (by omega) (by omega)
            (by omega) hj₂ hc₂ (by omega) hi₁ (by omega) hc₁)
      · by_cases heq : i₁ = i₂
        · subst heq
          obtain ⟨hi0, hih⟩ := hrow_in rfl
          have hdist : j₁ + 3 ≤ j₂ ∨ j₂ + 3 ≤ j₁ := by
            by_contra hclose; push Not at hclose; apply hnb
            obtain ⟨lo, hlo_hi, hs1, hs2⟩ : ∃ lo, lo + 2 < 2 * r ∧ (lo ≤ j₁ ∧ j₁ ≤ lo + 2) ∧ (lo ≤ j₂ ∧ j₂ ≤ lo + 2) :=
              ⟨min j₁ j₂, by omega, by omega, by omega⟩
            by_cases hmod : lo % 2 = i₁ % 2
            · obtain ⟨hB, hBeq⟩ := brick_col_eq hmod hlo_hi
              refine ⟨i₁, (lo - i₁ % 2) / 2, hih, hB, ?_, ?_⟩
              · rw [mem_elemWallBrickVerts_iff]; exact ⟨i₁, j₁, rfl, Or.inl rfl, hBeq.symm ▸ hs1.1, hBeq.symm ▸ hs1.2⟩
              · rw [mem_elemWallBrickVerts_iff]; exact ⟨i₁, j₂, rfl, Or.inl rfl, hBeq.symm ▸ hs2.1, hBeq.symm ▸ hs2.2⟩
            · obtain ⟨hB, hBeq⟩ := brick_col_prev_row hi0 hmod hlo_hi
              refine ⟨i₁ - 1, (lo - (i₁ - 1) % 2) / 2, by omega, hB, ?_, ?_⟩
              · rw [mem_elemWallBrickVerts_iff]; exact ⟨i₁, j₁, rfl, Or.inr (by omega), hBeq.symm ▸ hs1.1, hBeq.symm ▸ hs1.2⟩
              · rw [mem_elemWallBrickVerts_iff]; exact ⟨i₁, j₂, rfl, Or.inr (by omega), hBeq.symm ▸ hs2.1, hBeq.symm ▸ hs2.2⟩
          rcases hdist with h12 | h21
          · by_cases hp : (j₁ + 1) % 2 = i₁ % 2
            · exact Or.inl (vertCutI hh hr (a := i₁) (k := j₁ + 1) hih (by omega) (by omega) hp
                (Or.inl ⟨rfl, by omega⟩) hc₁ (Or.inr ⟨hi0, rfl, by omega, hj₂⟩) hc₂)
            · by_cases h4 : j₁ + 4 ≤ j₂
              · exact Or.inl (vertCutI hh hr (a := i₁) (k := j₁ + 2) hih (by omega) (by omega) (by omega)
                  (Or.inl ⟨rfl, by omega⟩) hc₁ (Or.inr ⟨hi0, rfl, by omega, hj₂⟩) hc₂)
              · have hj2_eq : j₂ = j₁ + 3 := by omega
                subst hj2_eq
                exact Or.inr (sameRowZigZag hh hr hi0 hih (by omega) hj₂)
          · by_cases hp : (j₂ + 1) % 2 = i₁ % 2
            · exact Or.inr (vertCutI hh hr (a := i₁) (k := j₂ + 1) hih (by omega) (by omega) hp
                (Or.inl ⟨rfl, by omega⟩) hc₂ (Or.inr ⟨hi0, rfl, by omega, hj₁⟩) hc₁)
            · by_cases h4 : j₂ + 4 ≤ j₁
              · exact Or.inr (vertCutI hh hr (a := i₁) (k := j₂ + 2) hih (by omega) (by omega) (by omega)
                  (Or.inl ⟨rfl, by omega⟩) hc₂ (Or.inr ⟨hi0, rfl, by omega, hj₁⟩) hc₁)
              · have hj1_eq : j₁ = j₂ + 3 := by omega
                subst hj1_eq
                exact Or.inl (sameRowZigZag hh hr hi0 hih (by omega) hj₁)
        · -- Adjacent rows: `i₂ = i₁ + 1` or `i₁ = i₂ + 1`.
          have hadj_sep : ∀ (a ja jb : ℕ), a + 1 < h → ja < 2 * r → jb < 2 * r →
              isElemWallCorner h r a ja = false → isElemWallCorner h r (a + 1) jb = false →
              ¬ (ja ≤ 1 ∧ jb ≤ 1) → ¬ (2 * r - 2 ≤ ja ∧ 2 * r - 2 ≤ jb) →
              (¬ ∃ b, b + 1 < r ∧
                gridVertex (2 * r) a ja ∈ elemWallBrickVerts r a b ∧
                gridVertex (2 * r) (a + 1) jb ∈ elemWallBrickVerts r a b) →
              HasElemCrossSep h r (gridVertex (2 * r) a ja) (gridVertex (2 * r) (a + 1) jb) := by
            intro a ja jb ha hja hjb hca hcb hL hR hnb_a
            have hexk : ∃ k, 1 ≤ k ∧ k ≤ 2 * r - 2 ∧ k % 2 = a % 2 ∧
                ((ja < k ∧ k < jb) ∨ (jb < k ∧ k < ja)) := by
              by_contra hnok; push Not at hnok
              obtain ⟨lo, hi_j, hlo1, hlo2, hhi1, hhi2, hlo_lt_hi⟩ :
                  ∃ lo hi_j, lo ≤ ja ∧ lo ≤ jb ∧ ja ≤ hi_j ∧ jb ≤ hi_j ∧
                    (lo = ja ∧ hi_j = jb ∨ lo = jb ∧ hi_j = ja) :=
                ⟨min ja jb, max ja jb, by omega, by omega, by omega, by omega, by omega⟩
              have hlo_ge : a % 2 ≤ lo := by
                by_contra hlt
                have ha1 : a % 2 = 1 := by omega
                have hlo0 : lo = 0 := by omega
                have hhi_ge : 2 ≤ hi_j := by omega
                have := hnok 1 (by omega) (by omega) (by omega)
                omega
              have hhi_le : hi_j ≤ 2 * r - 2 + a % 2 := by
                by_contra hgt
                have ha0 : a % 2 = 0 := by omega
                have hhi_eq : hi_j = 2 * r - 1 := by omega
                have hlo_lt : lo < 2 * r - 2 := by omega
                have := hnok (2 * r - 2) (by omega) (by omega) (by omega)
                omega
              -- Now let `b := (lo - a % 2) / 2`: then `2 * b + a % 2 ≤ lo` and if `hi_j > 2 * b + a % 2 + 2`,
              -- then `k := 2 * b + a % 2 + 2` strictly separates `lo` and `hi_j`!
              let b := (lo - a % 2) / 2
              have hb_div : 2 * b + a % 2 ≤ lo ∧ lo ≤ 2 * b + a % 2 + 1 := by dsimp [b]; omega
              have hb_lt : b + 1 < r := by
                by_contra hge
                have hlo_big : 2 * r - 2 + a % 2 ≤ lo := by omega
                omega
              have hhi_in : hi_j ≤ 2 * b + a % 2 + 2 := by
                by_contra hgt
                have hk_eq : 2 * b + a % 2 + 2 ≤ 2 * r - 2 := by omega
                have := hnok (2 * b + a % 2 + 2) (by omega) hk_eq (by omega)
                omega
              apply hnb_a
              refine ⟨b, hb_lt, ?_, ?_⟩
              · rw [mem_elemWallBrickVerts_iff]
                exact ⟨a, ja, rfl, Or.inl rfl, le_trans hb_div.1 hlo1, le_trans hhi1 hhi_in⟩
              · rw [mem_elemWallBrickVerts_iff]
                exact ⟨a + 1, jb, rfl, Or.inr rfl, le_trans hb_div.1 hlo2, le_trans hhi2 hhi_in⟩
            rcases hexk with ⟨k, hk1, hk2, hkp, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩
            · exact vertCutI hh hr ha hk1 hk2 hkp (Or.inl ⟨rfl, h1⟩) hca (Or.inl ⟨rfl, h2, hjb⟩) hcb
            · exact vertCutII hh hr ha hk1 hk2 hkp h2 hja hca h1 hcb
          by_cases h12 : i₂ = i₁ + 1
          · subst h12
            exact Or.inl (hadj_sep i₁ j₁ j₂ hi₂ hj₁ hj₂ hc₁ hc₂ hnsL hnsR
              (fun ⟨b, hb, h1, h2⟩ => hnb ⟨i₁, b, hi₂, hb, h1, h2⟩))
          · have h21 : i₁ = i₂ + 1 := by omega
            subst h21
            exact Or.inr (hadj_sep i₂ j₂ j₁ hi₁ hj₂ hj₁ hc₂ hc₁
              (fun h => hnsL ⟨h.2, h.1⟩) (fun h => hnsR ⟨h.2, h.1⟩)
              (fun ⟨b, hb, h1, h2⟩ => hnb ⟨i₂, b, hi₁, hb, h2, h1⟩))
  -- Step 2: Unpack coordinates and reduce to WLOG `u₁` strictly interior (not in `elemWallOuterBoundary`).
  have hmain : ∀ {a₁ b₁ a₂ b₂ : ℕ},
      a₁ ∈ elemWallVerts h r → b₁ ∈ elemWallVerts h r →
      (a₁ = b₁ ∨ (elemWallAdj h r).Adj a₁ b₁) →
      a₂ ∈ elemWallVerts h r → b₂ ∈ elemWallVerts h r →
      (a₂ = b₂ ∨ (elemWallAdj h r).Adj a₂ b₂) →
      a₁ ∉ elemWallOuterBoundary h r →
      (¬ ∃ a b, a + 1 < h ∧ b + 1 < r ∧
        a₁ ∈ elemWallBrickVerts r a b ∧ b₁ ∈ elemWallBrickVerts r a b ∧
        a₂ ∈ elemWallBrickVerts r a b ∧ b₂ ∈ elemWallBrickVerts r a b) →
      ∃ p₁ p₂, (p₁ = a₁ ∨ p₁ = b₁) ∧ (p₂ = a₂ ∨ p₂ = b₂) ∧ HasElemCrossSepEither h r p₁ p₂ := by
    intro a₁ b₁ a₂ b₂ ha₁ hb₁ he₁' ha₂ hb₂ he₂' ha₁_in hnb4
    obtain ⟨ia₁, ja₁, rfl, hia₁, hja₁, hca₁⟩ := mem_elemWallVerts_iff.mp ha₁
    obtain ⟨ib₁, jb₁, rfl, hib₁, hjb₁, hcb₁⟩ := mem_elemWallVerts_iff.mp hb₁
    obtain ⟨ia₂, ja₂, rfl, hia₂, hja₂, hca₂⟩ := mem_elemWallVerts_iff.mp ha₂
    obtain ⟨ib₂, jb₂, rfl, hib₂, hjb₂, hcb₂⟩ := mem_elemWallVerts_iff.mp hb₂
    have ha₁_strict : 0 < ia₁ ∧ ia₁ + 1 < h ∧ 2 ≤ ja₁ ∧ ja₁ < 2 * r - 2 := by
      by_contra hbad; apply ha₁_in
      rw [mem_elemWallOuterBoundary_iff (by omega) (by omega)]
      exact ⟨ia₁, ja₁, rfl, hia₁, hja₁, hca₁, by omega⟩
    -- Check if `(a₁, a₂)` fails to share a brick:
    by_cases h12 : ¬ ∃ a b, a + 1 < h ∧ b + 1 < r ∧
        gridVertex (2 * r) ia₁ ja₁ ∈ elemWallBrickVerts r a b ∧
        gridVertex (2 * r) ia₂ ja₂ ∈ elemWallBrickVerts r a b
    · exact ⟨_, _, Or.inl rfl, Or.inl rfl,
        hpair_sep ia₁ ja₁ ia₂ ja₂ hia₁ hja₁ hca₁ hia₂ hja₂ hca₂ h12
          (by omega) (by omega) (fun _ => ⟨ha₁_strict.1, ha₁_strict.2.1⟩)⟩
    push Not at h12
    -- Check if `(a₁, b₂)` fails to share a brick:
    by_cases h12' : ¬ ∃ a b, a + 1 < h ∧ b + 1 < r ∧
        gridVertex (2 * r) ia₁ ja₁ ∈ elemWallBrickVerts r a b ∧
        gridVertex (2 * r) ib₂ jb₂ ∈ elemWallBrickVerts r a b
    · exact ⟨_, _, Or.inl rfl, Or.inr rfl,
        hpair_sep ia₁ ja₁ ib₂ jb₂ hia₁ hja₁ hca₁ hib₂ hjb₂ hcb₂ h12'
          (by omega) (by omega) (fun _ => ⟨ha₁_strict.1, ha₁_strict.2.1⟩)⟩
    push Not at h12'
    -- Helper: if `(b₁, c)` does NOT share a brick while `(a₁, c)` DOES share a brick, and
    -- `a₁ ~ b₁` with `a₁` strictly interior, then `(b₁, c)` satisfies all preconditions of `hpair_sep`!
    have hb1_good : ∀ (ic jc : ℕ), ic < h → jc < 2 * r → isElemWallCorner h r ic jc = false →
        (∃ a b, a + 1 < h ∧ b + 1 < r ∧
          gridVertex (2 * r) ia₁ ja₁ ∈ elemWallBrickVerts r a b ∧
          gridVertex (2 * r) ic jc ∈ elemWallBrickVerts r a b) →
        (¬ ∃ a b, a + 1 < h ∧ b + 1 < r ∧
          gridVertex (2 * r) ib₁ jb₁ ∈ elemWallBrickVerts r a b ∧
          gridVertex (2 * r) ic jc ∈ elemWallBrickVerts r a b) →
        HasElemCrossSepEither h r (gridVertex (2 * r) ib₁ jb₁) (gridVertex (2 * r) ic jc) := by
      intro ic jc hic hjc hcc hsh hnb_bc
      -- `a₁` and `b₁` must be adjacent (if equal, `hsh` contradicts `hnb_bc`).
      have hadj1 : isElemWallEdge h r ia₁ ja₁ ib₁ jb₁ := by
        rcases he₁' with heq | ⟨x1, y1, x2, y2, hx, hy, hedge⟩
        · exfalso; exact hnb_bc (heq ▸ hsh)
        · obtain ⟨rfl, rfl⟩ := gridVertex_inj hja₁ hedge.2.1 hx
          obtain ⟨rfl, rfl⟩ := gridVertex_inj hjb₁ hedge.2.2.2.1 hy
          exact hedge
      obtain ⟨a, b, ha, hb, hba1, hbc⟩ := hsh
      obtain ⟨i1', j1', heq1', hi1', hj1'1, hj1'2⟩ := mem_elemWallBrickVerts_iff.mp hba1
      obtain ⟨rfl_i1, rfl_j1⟩ := gridVertex_inj hja₁ (by omega) heq1'
      obtain ⟨ic', jc', heqc', hic', hjc'1, hjc'2⟩ := mem_elemWallBrickVerts_iff.mp hbc
      obtain ⟨rfl_ic, rfl_jc⟩ := gridVertex_inj hjc (by omega) heqc'
      -- Show `¬ (jb₁ ≤ 1 ∧ jc ≤ 1)`, `¬ (2r - 2 ≤ jb₁ ∧ 2r - 2 ≤ jc)`, and `ib₁ = ic → 0 < ib₁ ∧ ib₁ + 1 < h`.
      have hnb_in : ¬ ((ib₁ = a ∨ ib₁ = a + 1) ∧ 2 * b + a % 2 ≤ jb₁ ∧ jb₁ ≤ 2 * b + a % 2 + 2) := by
        intro h; apply hnb_bc
        refine ⟨a, b, ha, hb, ?_, hbc⟩
        rw [mem_elemWallBrickVerts_iff]; exact ⟨ib₁, jb₁, rfl, h.1, h.2.1, h.2.2⟩
      have hdir := hadj1.2.2.2.2.2.2
      refine hpair_sep ib₁ jb₁ ic jc hib₁ hjb₁ hcb₁ hic hjc hcc hnb_bc ?_ ?_ ?_
      · intro ⟨hL1, hL2⟩; rcases hdir with ⟨_, _⟩ | ⟨_, _⟩ <;> omega
      · intro ⟨hR1, hR2⟩; rcases hdir with ⟨_, _⟩ | ⟨_, _⟩ <;> omega
      · intro heq_i; rcases hdir with ⟨_, _⟩ | ⟨_, hst⟩
        · omega
        · rcases hst with ⟨_, _⟩ | ⟨_, _⟩ <;> omega
    -- Check if `(b₁, a₂)` or `(b₁, b₂)` fails to share a brick:
    by_cases h22 : ¬ ∃ a b, a + 1 < h ∧ b + 1 < r ∧
        gridVertex (2 * r) ib₁ jb₁ ∈ elemWallBrickVerts r a b ∧
        gridVertex (2 * r) ia₂ ja₂ ∈ elemWallBrickVerts r a b
    · exact ⟨_, _, Or.inr rfl, Or.inl rfl, hb1_good ia₂ ja₂ hia₂ hja₂ hca₂ h12 h22⟩
    push Not at h22
    by_cases h22' : ¬ ∃ a b, a + 1 < h ∧ b + 1 < r ∧
        gridVertex (2 * r) ib₁ jb₁ ∈ elemWallBrickVerts r a b ∧
        gridVertex (2 * r) ib₂ jb₂ ∈ elemWallBrickVerts r a b
    · exact ⟨_, _, Or.inr rfl, Or.inr rfl, hb1_good ib₂ jb₂ hib₂ hjb₂ hcb₂ h12' h22'⟩
    push Not at h22'
    -- Impossible! If all four pairs `(a₁, a₂), (a₁, b₂), (b₁, a₂), (b₁, b₂)` share bricks while
    -- `a₁ ~ b₁` (or `=`) and `a₂ ~ b₂` (or `=`), then all four vertices lie in one single brick!
    exfalso; apply hnb4
    -- Unpack the four bricks and edge constraints:
    have hstep1 : (ia₁ = ib₁ ∧ (ja₁ = jb₁ ∨ ja₁ + 1 = jb₁ ∨ jb₁ + 1 = ja₁)) ∨
        (ja₁ = jb₁ ∧ ((ia₁ + 1 = ib₁ ∧ ia₁ % 2 = ja₁ % 2) ∨ (ib₁ + 1 = ia₁ ∧ ib₁ % 2 = ja₁ % 2))) := by
      rcases he₁' with heq | ⟨x1, y1, x2, y2, hx, hy, hedge⟩
      · obtain ⟨h1, h2⟩ := gridVertex_inj hja₁ hjb₁ heq; exact Or.inl ⟨h1, Or.inl h2⟩
      · obtain ⟨rfl, rfl⟩ := gridVertex_inj hja₁ hedge.2.1 hx
        obtain ⟨rfl, rfl⟩ := gridVertex_inj hjb₁ hedge.2.2.2.1 hy
        rcases hedge.2.2.2.2.2.2 with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact Or.inl ⟨h1, Or.inr h2⟩
        · exact Or.inr ⟨h1, h2⟩
    have hstep2 : (ia₂ = ib₂ ∧ (ja₂ = jb₂ ∨ ja₂ + 1 = jb₂ ∨ jb₂ + 1 = ja₂)) ∨
        (ja₂ = jb₂ ∧ ((ia₂ + 1 = ib₂ ∧ ia₂ % 2 = ja₂ % 2) ∨ (ib₂ + 1 = ia₂ ∧ ib₂ % 2 = ja₂ % 2))) := by
      rcases he₂' with heq | ⟨x1, y1, x2, y2, hx, hy, hedge⟩
      · obtain ⟨h1, h2⟩ := gridVertex_inj hja₂ hjb₂ heq; exact Or.inl ⟨h1, Or.inl h2⟩
      · obtain ⟨rfl, rfl⟩ := gridVertex_inj hja₂ hedge.2.1 hx
        obtain ⟨rfl, rfl⟩ := gridVertex_inj hjb₂ hedge.2.2.2.1 hy
        rcases hedge.2.2.2.2.2.2 with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact Or.inl ⟨h1, Or.inr h2⟩
        · exact Or.inr ⟨h1, h2⟩
    -- Extract coordinate bounds from the 4 bricks:
    have unpack : ∀ {x₁ y₁ x₂ y₂ : ℕ}, y₁ < 2 * r → y₂ < 2 * r →
        (∃ a b, a + 1 < h ∧ b + 1 < r ∧
          gridVertex (2 * r) x₁ y₁ ∈ elemWallBrickVerts r a b ∧
          gridVertex (2 * r) x₂ y₂ ∈ elemWallBrickVerts r a b) →
        ∃ a b, a + 1 < h ∧ b + 1 < r ∧
          (x₁ = a ∨ x₁ = a + 1) ∧ 2 * b + a % 2 ≤ y₁ ∧ y₁ ≤ 2 * b + a % 2 + 2 ∧
          (x₂ = a ∨ x₂ = a + 1) ∧ 2 * b + a % 2 ≤ y₂ ∧ y₂ ≤ 2 * b + a % 2 + 2 := by
      rintro x₁ y₁ x₂ y₂ hy₁ hy₂ ⟨a, b, ha, hb, h1, h2⟩
      obtain ⟨_, _, he1, h1i, h1j1, h1j2⟩ := mem_elemWallBrickVerts_iff.mp h1
      obtain ⟨_, _, he2, h2i, h2j1, h2j2⟩ := mem_elemWallBrickVerts_iff.mp h2
      obtain ⟨rfl, rfl⟩ := gridVertex_inj hy₁ (by omega) he1
      obtain ⟨rfl, rfl⟩ := gridVertex_inj hy₂ (by omega) he2
      exact ⟨a, b, ha, hb, h1i, h1j1, h1j2, h2i, h2j1, h2j2⟩
    obtain ⟨A1, B1, hA1, hB1, p1⟩ := unpack hja₁ hja₂ h12
    obtain ⟨A2, B2, hA2, hB2, p2⟩ := unpack hja₁ hjb₂ h12'
    obtain ⟨A3, B3, hA3, hB3, p3⟩ := unpack hjb₁ hja₂ h22
    obtain ⟨A4, B4, hA4, hB4, p4⟩ := unpack hjb₁ hjb₂ h22'
    exact four_vert_common_brick ha₁_strict hstep1 hstep2 hA1 hB1 hA2 hB2 hA3 hB3 hA4 hB4 p1 p2 p3 p4
  -- Apply `hmain` to whichever of `u₁, v₁, u₂, v₂` lies outside `elemWallOuterBoundary h r`!
  by_cases hu1p : u₁ ∉ elemWallOuterBoundary h r
  · exact hmain hu₁ hv₁ he₁ hu₂ hv₂ he₂ hu1p hnot_brick
  by_cases hv1p : v₁ ∉ elemWallOuterBoundary h r
  · obtain ⟨p₁, p₂, hp1, hp2, hsep⟩ := hmain hv₁ hu₁ (he₁.imp Eq.symm SimpleGraph.Adj.symm)
      hu₂ hv₂ he₂ hv1p (fun ⟨a, b, ha, hb, h1, h2, h3, h4⟩ => hnot_brick ⟨a, b, ha, hb, h2, h1, h3, h4⟩)
    exact ⟨p₁, p₂, hp1.symm, hp2, hsep⟩
  by_cases hu2p : u₂ ∉ elemWallOuterBoundary h r
  · obtain ⟨p₂, p₁, hp2, hp1, hsep⟩ := hmain hu₂ hv₂ he₂ hu₁ hv₁ he₁ hu2p
      (fun ⟨a, b, ha, hb, h1, h2, h3, h4⟩ => hnot_brick ⟨a, b, ha, hb, h3, h4, h1, h2⟩)
    exact ⟨p₁, p₂, hp1, hp2, hsep.symm⟩
  by_cases hv2p : v₂ ∉ elemWallOuterBoundary h r
  · obtain ⟨p₂, p₁, hp2, hp1, hsep⟩ := hmain hv₂ hu₂ (he₂.imp Eq.symm SimpleGraph.Adj.symm)
      hu₁ hv₁ he₁ hv2p (fun ⟨a, b, ha, hb, h1, h2, h3, h4⟩ => hnot_brick ⟨a, b, ha, hb, h3, h4, h2, h1⟩)
    exact ⟨p₁, p₂, hp1, hp2.symm, hsep.symm⟩
  push Not at hu1p hv1p hu2p hv2p
  exact (hnot_per ⟨⟨hu1p, hv1p⟩, ⟨hu2p, hv2p⟩⟩).elim


/-- Every edge of `elemWallAdj h r` (`2 ≤ h, 2 ≤ r`) lies in at least one brick. -/
public lemma elemWallAdj_in_brick {h r : ℕ} (hh : 2 ≤ h) (hr : 2 ≤ r) {u v : ℕ}
    (hadj : (elemWallAdj h r).Adj u v) :
    ∃ a b, a + 1 < h ∧ b + 1 < r ∧ u ∈ elemWallBrickVerts r a b ∧ v ∈ elemWallBrickVerts r a b := by
  rcases hadj with ⟨i₁, j₁, i₂, j₂, rfl, rfl, hi₁, hj₁, hi₂, hj₂, hnc₁, hnc₂, hdir⟩
  rcases hdir with ⟨rfl, hst⟩ | ⟨rfl, hst⟩
  · obtain ⟨lo, hlo_lt, hj1_lo, hj1_hi, hj2_lo, hj2_hi, hmin_eq, hmax_eq⟩ :
        ∃ lo, lo + 1 < 2 * r ∧ lo ≤ j₁ ∧ j₁ ≤ lo + 1 ∧ lo ≤ j₂ ∧ j₂ ≤ lo + 1 ∧
          (lo = j₁ ∨ lo = j₂) ∧ (lo + 1 = j₁ ∨ lo + 1 = j₂) :=
      ⟨min j₁ j₂, by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩
    have hhi0_of_last : lo = 2 * r - 2 → 0 < i₁ := by
      intro hlo; by_contra hi0; push Not at hi0; have hi0' : i₁ = 0 := by omega
      subst hi0'; have := top_col_le_of_not_corner hj₁ hnc₁; have := top_col_le_of_not_corner hj₂ hnc₂; omega
    clear hst
    by_cases hil : i₁ + 1 < h
    · by_cases hmod : lo % 2 = i₁ % 2
      · by_cases hsmall : lo + 2 < 2 * r
        · obtain ⟨hB, hBeq⟩ := brick_col_eq (r := r) hmod hsmall
          exact ⟨i₁, (lo - i₁ % 2) / 2, hil, hB,
            mem_elemWallBrickVerts_iff.mpr ⟨i₁, j₁, rfl, Or.inl rfl, by omega, by omega⟩,
            mem_elemWallBrickVerts_iff.mpr ⟨i₁, j₂, rfl, Or.inl rfl, by omega, by omega⟩⟩
        · have hi0 : 0 < i₁ := hhi0_of_last (by omega)
          have hpar_prev : (i₁ - 1) % 2 = 1 := by omega
          exact ⟨i₁ - 1, r - 2, by omega, by omega,
            mem_elemWallBrickVerts_iff.mpr ⟨i₁, j₁, rfl, Or.inr (by omega), by omega, by omega⟩,
            mem_elemWallBrickVerts_iff.mpr ⟨i₁, j₂, rfl, Or.inr (by omega), by omega, by omega⟩⟩
      · by_cases hlo1 : 1 ≤ lo
        · obtain ⟨hB, hBeq⟩ := brick_col_ne (r := r) hmod hlo1 hlo_lt
          exact ⟨i₁, (lo - 1 - i₁ % 2) / 2, hil, hB,
            mem_elemWallBrickVerts_iff.mpr ⟨i₁, j₁, rfl, Or.inl rfl, by omega, by omega⟩,
            mem_elemWallBrickVerts_iff.mpr ⟨i₁, j₂, rfl, Or.inl rfl, by omega, by omega⟩⟩
        · have hi0 : 0 < i₁ := by omega
          obtain ⟨hB, hBeq⟩ := brick_col_prev_row (r := r) hi0 hmod (by omega)
          exact ⟨i₁ - 1, (lo - (i₁ - 1) % 2) / 2, by omega, hB,
            mem_elemWallBrickVerts_iff.mpr ⟨i₁, j₁, rfl, Or.inr (by omega), by omega, by omega⟩,
            mem_elemWallBrickVerts_iff.mpr ⟨i₁, j₂, rfl, Or.inr (by omega), by omega, by omega⟩⟩
    · -- Bottom row `i₁ = h - 1`: use strip `h - 2`!
      have hi1_eq : i₁ = h - 1 := by omega
      have hi0 : 0 < i₁ := by omega
      by_cases hmod : lo % 2 = (i₁ - 1) % 2
      · have hlo_small : lo + 2 < 2 * r := by
          by_cases hp : h % 2 = 0
          · have := bot_even_col_le_of_not_corner hp hj₁ (hi1_eq ▸ hnc₁)
            have := bot_even_col_le_of_not_corner hp hj₂ (hi1_eq ▸ hnc₂); omega
          · omega
        obtain ⟨hB, hBeq⟩ := brick_col_eq (r := r) hmod hlo_small
        exact ⟨i₁ - 1, (lo - (i₁ - 1) % 2) / 2, by omega, hB,
          mem_elemWallBrickVerts_iff.mpr ⟨i₁, j₁, rfl, Or.inr (by omega), by omega, by omega⟩,
          mem_elemWallBrickVerts_iff.mpr ⟨i₁, j₂, rfl, Or.inr (by omega), by omega, by omega⟩⟩
      · have hlo1 : 1 ≤ lo := by
          by_cases hp : h % 2 = 0
          · omega
          · have := bot_odd_col_ge_of_not_corner hp (hi1_eq ▸ hnc₁)
            have := bot_odd_col_ge_of_not_corner hp (hi1_eq ▸ hnc₂); omega
        obtain ⟨hB, hBeq⟩ := brick_col_ne (r := r) hmod hlo1 hlo_lt
        exact ⟨i₁ - 1, (lo - 1 - (i₁ - 1) % 2) / 2, by omega, hB,
          mem_elemWallBrickVerts_iff.mpr ⟨i₁, j₁, rfl, Or.inr (by omega), by omega, by omega⟩,
          mem_elemWallBrickVerts_iff.mpr ⟨i₁, j₂, rfl, Or.inr (by omega), by omega, by omega⟩⟩
  · -- Vertical edge `(a, j₁) — (a + 1, j₁)` with `a % 2 = j₁ % 2`!
    let a := min i₁ i₂
    have ha : a + 1 < h := by omega
    have hi1_a : i₁ = a ∨ i₁ = a + 1 := by rcases hst with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> omega
    have hi2_a : i₂ = a ∨ i₂ = a + 1 := by rcases hst with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> omega
    have hpar : j₁ % 2 = a % 2 := by rcases hst with ⟨rfl, hp⟩ | ⟨rfl, hp⟩ <;> omega
    clear hst
    by_cases hj_lo : j₁ + 2 < 2 * r
    · obtain ⟨hB, hBeq⟩ := brick_col_eq hpar hj_lo
      exact ⟨a, (j₁ - a % 2) / 2, ha, hB,
        mem_elemWallBrickVerts_iff.mpr ⟨i₁, j₁, rfl, hi1_a, by omega, by omega⟩,
        mem_elemWallBrickVerts_iff.mpr ⟨i₂, j₁, rfl, hi2_a, by omega, by omega⟩⟩
    · obtain ⟨hB, hBeq⟩ := brick_col_sub2 hpar (by omega) hj₁
      exact ⟨a, (j₁ - 2 - a % 2) / 2, ha, hB,
        mem_elemWallBrickVerts_iff.mpr ⟨i₁, j₁, rfl, hi1_a, by omega, by omega⟩,
        mem_elemWallBrickVerts_iff.mpr ⟨i₂, j₁, rfl, hi2_a, by omega, by omega⟩⟩


end MinorDecomp
