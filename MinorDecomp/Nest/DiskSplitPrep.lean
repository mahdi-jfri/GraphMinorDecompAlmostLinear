module

public import MinorDecomp.Bridge.Menger
public import MinorDecomp.Crooked.Bijection
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Sort
import Mathlib.Data.List.GetD
import Mathlib.Tactic.Linarith
import MinorDecomp.Wram.FastArithHook

/-!
# Graph-theoretic and combinatorial lemmas for Lemma 10.8 (`lem:disk-split`)

This file proves the three reusable combinatorial and Menger-separation lemmas used in the proof of
**Lemma 10.8** (`\label{lem:disk-split}`, Section 10) of M. Hajiaghayi
and M. JafariRaviz, *Graph Minor Decomposition in Almost-Linear Time* (version of November 27,
2026):

1. **`extractPlanarSubfamilyAndGuards`**:
   From a crooked bijection `π : Equiv.Perm (Fin u)` with fewer than `B` pairwise disjoint crossing
   pairs (`i < j ∧ π i < π j`) and `9 * g_size + 2 * B ≤ u`, extracts a strictly antitone (planar)
   subfamily `sel : Fin g_size → Fin u` whose closed red and blue intervals miss all extreme ends
   `{0, u - 1, π⁻¹ 0, π⁻¹ (u - 1)}`, together with either a sole cross-gap guard crossing every
   retained path or two disjoint opposite-gap crosses (one in each gap).
2. **`separateOpenings_menger`**:
   If an augmented graph `J ∪ blueLegs` has no `k` pairwise vertex-disjoint blue-to-blue paths
   between left and right blue ends, then a minimum separator `Z` (`|Z| < k`) restricted to
   `Z₂ = Z ∩ (V(J) \ (V_L ∪ V_R))` already separates the two boundary cycles `V_L, V_R` in `J`,
   using the `k` disjoint inner cycles and `k` disjoint blue legs on each side.
3. **`largestMinSourceSide` and `largestMinSourceSide_tails`**:
   In a finite connected induced subgraph `G[V_H]` with `z ∈ V_H` and target set `T ⊆ V_H`
   (`1 ≤ k ≤ |T|`), iterative maximization of the source side `A` of a minimum `(P, T)`-separation
   reaches an exact order-`k` separation `(A, F)` with `S = A ∩ F`, `z ∈ A`, `T ⊆ F`, `G[A]`
   connected, and `k` pairwise vertex-disjoint `(S, T)`-paths in `G[(V_H \ A) ∪ S]`; when
   `Disjoint S T`, these yield `k` original attachment edges from `S ⊆ A` to `k` pairwise
   vertex-disjoint red-ended tails in `G[V_H \ A]`.
-/

namespace MinorDecomp

/-! ## 1. Planar subfamily and guard extraction (`extractPlanarSubfamilyAndGuards`) -/

section PlanarGuards

/-- A collection of `r` pairwise disjoint crossing pairs in `π : Equiv.Perm (Fin u)`. -/
@[expose] public def PermHasDisjointCrosses {u : ℕ} (π : Equiv.Perm (Fin u)) (r : ℕ) : Prop :=
  ∃ (a b : Fin r → Fin u),
    (∀ i : Fin r, a i < b i ∧ π (a i) < π (b i)) ∧
    (∀ i j : Fin r, i ≠ j → a i ≠ a j ∧ a i ≠ b j ∧ b i ≠ a j ∧ b i ≠ b j)

/-- **Planar subfamily and guard extraction** (Lemma 10.8):
Given `2 ≤ B`, `1 ≤ g_size`, `9 * g_size + 2 * B ≤ u`, a crooked permutation `π : Equiv.Perm (Fin u)`
(`π 0 ≠ u - 1` and `π (u - 1) ≠ 0`) with no `B` pairwise disjoint crossing pairs, produces:
* a strictly increasing `sel : Fin g_size → Fin u` such that `π ∘ sel` is strictly decreasing
  (planar `AA^R` subfamily), with `0 < sel 0`, `sel (g_size - 1) < u - 1`,
  `0 < π (sel (g_size - 1))`, and `π (sel 0) < u - 1`; and
* **either** a sole cross-gap guard `m : Fin u` crossing every retained path (with one end strictly
  in the left gap `G_L = {< r_lo} ∪ {> b_hi}` and the other strictly in the right gap
  `G_R = {> r_hi} ∪ {< b_lo}`),
* **or** two disjoint opposite-gap crosses `(gL1, gL2)` in `G_L` (`gL1 < gL2 < r_lo`,
  `b_hi < π gL1 < π gL2`) and `(gR1, gR2)` in `G_R` (`r_hi < gR1 < gR2`,
  `π gR1 < π gR2 < b_lo`). -/
public theorem extractPlanarSubfamilyAndGuards {u B g_size : ℕ}
    (hB : 2 ≤ B) (hg : 1 ≤ g_size) (hu : 9 * g_size + 2 * B ≤ u)
    (π : Equiv.Perm (Fin u))
    (hcr0 : π ⟨0, by omega⟩ ≠ ⟨u - 1, by omega⟩)
    (hcr1 : π ⟨u - 1, by omega⟩ ≠ ⟨0, by omega⟩)
    (hnoB : ¬ PermHasDisjointCrosses π B) :
    ∃ (sel : Fin g_size → Fin u),
      StrictMono sel ∧
      StrictAnti (fun i : Fin g_size => π (sel i)) ∧
      let r_lo := sel ⟨0, by omega⟩
      let r_hi := sel ⟨g_size - 1, by omega⟩
      let b_lo := π r_hi
      let b_hi := π r_lo
      (0 < r_lo.1 ∧ r_hi.1 < u - 1 ∧ 0 < b_lo.1 ∧ b_hi.1 < u - 1) ∧
      ((∃ m : Fin u,
          (m < r_lo ∧ π m < b_lo) ∨ (r_hi < m ∧ b_hi < π m)) ∨
       (∃ (gL1 gL2 gR1 gR2 : Fin u),
          gL1 < gL2 ∧ gL2 < r_lo ∧ b_hi < π gL1 ∧ π gL1 < π gL2 ∧
          r_hi < gR1 ∧ gR1 < gR2 ∧ π gR1 < π gR2 ∧ π gR2 < b_lo)) := by
  classical
  -- Step 1: Take a maximal `r < B` with `PermHasDisjointCrosses π r`.
  have hex_r : ∃ r, r < B ∧ PermHasDisjointCrosses π r ∧ ∀ r', r < r' → ¬ PermHasDisjointCrosses π r' := by
    let S_r : Finset ℕ := (Finset.range B).filter fun r => PermHasDisjointCrosses π r
    have h0 : 0 ∈ S_r := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), ?_⟩
      exact ⟨fun i => Fin.elim0 i, fun i => Fin.elim0 i, fun i => Fin.elim0 i, fun i => Fin.elim0 i⟩
    let rmax := S_r.max' ⟨0, h0⟩
    have hrm_mem := Finset.mem_filter.mp (Finset.max'_mem S_r ⟨0, h0⟩)
    refine ⟨rmax, Finset.mem_range.mp hrm_mem.1, hrm_mem.2, fun r' hr' hP' => ?_⟩
    by_cases hlt : r' < B
    · have hle := Finset.le_max' S_r r' (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hlt, hP'⟩)
      omega
    · -- Shrink `r'` to `B`:
      obtain ⟨a, b, hcr, hdj⟩ := hP'
      have hBle : B ≤ r' := by omega
      exact hnoB ⟨fun i => a (Fin.castLE hBle i), fun i => b (Fin.castLE hBle i),
        fun i => hcr _, fun i j hij => hdj _ _ (fun h => hij (Fin.castLE_injective hBle h))⟩
  obtain ⟨r, hrB, ⟨a, b, hcr, hdj⟩, hmax⟩ := hex_r
  -- Let `U` be the `≤ 2r` used indices, and `R = univ \ U` be the remaining indices.
  let U : Finset (Fin u) := (Finset.univ.image a) ∪ (Finset.univ.image b)
  have hU_card : U.card ≤ 2 * r := by
    calc U.card ≤ (Finset.univ.image a).card + (Finset.univ.image b).card := Finset.card_union_le _ _
      _ ≤ (Finset.univ : Finset (Fin r)).card + (Finset.univ : Finset (Fin r)).card :=
        Nat.add_le_add Finset.card_image_le Finset.card_image_le
      _ = 2 * r := by simp; omega
  let R : Finset (Fin u) := Finset.univ \ U
  have hR_card : 9 * g_size ≤ R.card := by
    have h1 : R.card = u - U.card := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ U)]; simp
    omega
  -- Maximality: no two `x < y` in `R` satisfy `π x < π y`!
  have hR_anti : ∀ x ∈ R, ∀ y ∈ R, x < y → π y < π x := by
    intro x hx y hy hxy
    have hne : π x ≠ π y := fun h => ne_of_lt hxy (π.injective h)
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exfalso
      apply hmax (r + 1) (by omega)
      have hxU : x ∉ U := (Finset.mem_sdiff.mp hx).2
      have hyU : y ∉ U := (Finset.mem_sdiff.mp hy).2
      have hx_ne : ∀ i : Fin r, x ≠ a i ∧ x ≠ b i := fun i =>
        ⟨fun h => hxU (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, h.symm⟩)),
         fun h => hxU (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, h.symm⟩))⟩
      have hy_ne : ∀ i : Fin r, y ≠ a i ∧ y ≠ b i := fun i =>
        ⟨fun h => hyU (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, h.symm⟩)),
         fun h => hyU (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, h.symm⟩))⟩
      let a' : Fin (r + 1) → Fin u := fun i => if h : i.1 < r then a ⟨i.1, h⟩ else x
      let b' : Fin (r + 1) → Fin u := fun i => if h : i.1 < r then b ⟨i.1, h⟩ else y
      refine ⟨a', b', fun i => ?_, fun i j hij => ?_⟩
      · dsimp only [a', b']; split_ifs with h
        · exact hcr ⟨i.1, h⟩
        · exact ⟨hxy, hlt⟩
      · dsimp only [a', b']
        by_cases hi : i.1 < r <;> by_cases hj : j.1 < r
        · simp only [hi, hj, ↓reduceDIte]
          exact hdj ⟨i.1, hi⟩ ⟨j.1, hj⟩ (fun h => hij (Fin.ext (Fin.mk.inj h)))
        · simp only [hi, hj, ↓reduceDIte]
          exact ⟨(hx_ne _).1.symm, (hy_ne _).1.symm, (hx_ne _).2.symm, (hy_ne _).2.symm⟩
        · simp only [hi, hj, ↓reduceDIte]
          exact ⟨(hx_ne _).1, (hx_ne _).2, (hy_ne _).1, (hy_ne _).2⟩
        · exfalso; exact hij (Fin.ext (by omega))
    · exact hgt
  -- Sort `R` into a strictly increasing list `rs`.
  let rs : List (Fin u) := R.sort (· ≤ ·)
  have hrs_len : 9 * g_size ≤ rs.length := by simpa [rs, Finset.length_sort] using hR_card
  have hrs_mem : ∀ x, x ∈ rs ↔ x ∈ R := fun x => Finset.mem_sort _
  have hrs_sorted : rs.Pairwise (· < ·) := by
    have hle := Finset.pairwise_sort R (· ≤ ·)
    have hnd := Finset.sort_nodup R (· ≤ ·)
    exact (List.pairwise_iff_getElem.mpr fun i j hi hj hij =>
      lt_of_le_of_ne ((List.pairwise_iff_getElem.mp hle) i j hi hj hij)
        (fun h => absurd ((List.Nodup.getElem_inj_iff hnd).mp h) (ne_of_lt hij)))
  have hrs_lt : ∀ i j (hi : i < rs.length) (hj : j < rs.length), i < j → rs[i]'hi < rs[j]'hj :=
    fun i j hi hj hij => (List.pairwise_iff_getElem.mp hrs_sorted) i j hi hj hij
  -- Define 9 consecutive blocks of `g_size` elements in `rs`:
  let blk (c : Fin 9) (t : Fin g_size) : Fin u := rs[c.1 * g_size + t.1]'(by
    have h1 : c.1 * g_size + t.1 < (c.1 + 1) * g_size := by rw [Nat.add_mul, Nat.one_mul]; omega
    have h2 : (c.1 + 1) * g_size ≤ 9 * g_size := Nat.mul_le_mul_right g_size c.2
    omega)
  let rlo (c : Fin 9) : Fin u := blk c ⟨0, by omega⟩
  let rhi (c : Fin 9) : Fin u := blk c ⟨g_size - 1, by omega⟩
  let blo (c : Fin 9) : Fin u := π (rhi c)
  let bhi (c : Fin 9) : Fin u := π (rlo c)
  have hblk_r_lt : ∀ c₁ c₂ : Fin 9, c₁ < c₂ → rhi c₁ < rlo c₂ := fun c₁ c₂ hc => by
    apply hrs_lt; dsimp only [blk]
    have h1 : c₁.1 + 1 ≤ c₂.1 := hc
    have h2 : (c₁.1 + 1) * g_size ≤ c₂.1 * g_size := Nat.mul_le_mul_right g_size h1
    rw [Nat.add_mul, Nat.one_mul] at h2; omega
  have hblk_b_lt : ∀ c₁ c₂ : Fin 9, c₁ < c₂ → bhi c₂ < blo c₁ := fun c₁ c₂ hc =>
    hR_anti _ ((hrs_mem _).mp (List.getElem_mem _)) _ ((hrs_mem _).mp (List.getElem_mem _)) (hblk_r_lt c₁ c₂ hc)
  have hblk_r_le : ∀ c : Fin 9, rlo c ≤ rhi c := fun c => by
    by_cases h1 : g_size = 1
    · have : (⟨0, by omega⟩ : Fin g_size) = ⟨g_size - 1, by omega⟩ := Fin.ext (by omega)
      simp [rlo, rhi, this]
    · exact le_of_lt (hrs_lt _ _ _ _ (by dsimp only; omega))
  have hblk_b_le : ∀ c : Fin 9, blo c ≤ bhi c := fun c => by
    by_cases h1 : g_size = 1
    · have : rlo c = rhi c := by simp [rlo, rhi, blk, h1]
      simp [blo, bhi, this]
    · exact le_of_lt (hR_anti _ ((hrs_mem _).mp (List.getElem_mem _)) _ ((hrs_mem _).mp (List.getElem_mem _))
        (hrs_lt _ _ _ _ (by dsimp only; omega)))
  -- Marked indices `M = {0, u - 1, π⁻¹ 0, π⁻¹ (u - 1)}`:
  let m0 : Fin u := ⟨0, by omega⟩
  let mu : Fin u := ⟨u - 1, by omega⟩
  let j0 : Fin u := π.symm m0
  let ju : Fin u := π.symm mu
  let M : List (Fin u) := [m0, mu, j0, ju]
  -- Each target `x : Fin u` lies in at most 1 block's red interval `[rlo c, rhi c]`,
  -- and at most 1 block's blue interval `[blo c, bhi c]`!
  have hred_uniq : ∀ x : Fin u, (Finset.univ.filter fun c : Fin 9 => rlo c ≤ x ∧ x ≤ rhi c).card ≤ 1 := fun x =>
    Finset.card_le_one.mpr fun c₁ hc₁ c₂ hc₂ => by
      have h1 := (Finset.mem_filter.mp hc₁).2
      have h2 := (Finset.mem_filter.mp hc₂).2
      rcases lt_trichotomy c₁ c₂ with h | h | h
      · exfalso; exact not_lt.mpr (le_trans h2.1 h1.2) (hblk_r_lt c₁ c₂ h)
      · exact h
      · exfalso; exact not_lt.mpr (le_trans h1.1 h2.2) (hblk_r_lt c₂ c₁ h)
  have hblue_uniq : ∀ y : Fin u, (Finset.univ.filter fun c : Fin 9 => blo c ≤ y ∧ y ≤ bhi c).card ≤ 1 := fun y =>
    Finset.card_le_one.mpr fun c₁ hc₁ c₂ hc₂ => by
      have h1 := (Finset.mem_filter.mp hc₁).2
      have h2 := (Finset.mem_filter.mp hc₂).2
      rcases lt_trichotomy c₁ c₂ with h | h | h
      · exfalso; exact not_lt.mpr (le_trans h1.1 h2.2) (hblk_b_lt c₁ c₂ h)
      · exact h
      · exfalso; exact not_lt.mpr (le_trans h2.1 h1.2) (hblk_b_lt c₂ c₁ h)
  let badR (x : Fin u) : Finset (Fin 9) := Finset.univ.filter fun c => rlo c ≤ x ∧ x ≤ rhi c
  let badB (y : Fin u) : Finset (Fin 9) := Finset.univ.filter fun c => blo c ≤ y ∧ y ≤ bhi c
  let badAll : Finset (Fin 9) :=
    badR m0 ∪ badR mu ∪ badR j0 ∪ badR ju ∪ badB (π m0) ∪ badB (π mu) ∪ badB (π j0) ∪ badB (π ju)
  have hbad_card : badAll.card ≤ 8 := by
    have h1 : (badR m0).card ≤ 1 := hred_uniq m0
    have h2 : (badR mu).card ≤ 1 := hred_uniq mu
    have h3 : (badR j0).card ≤ 1 := hred_uniq j0
    have h4 : (badR ju).card ≤ 1 := hred_uniq ju
    have h5 : (badB (π m0)).card ≤ 1 := hblue_uniq (π m0)
    have h6 : (badB (π mu)).card ≤ 1 := hblue_uniq (π mu)
    have h7 : (badB (π j0)).card ≤ 1 := hblue_uniq (π j0)
    have h8 : (badB (π ju)).card ≤ 1 := hblue_uniq (π ju)
    have hu1 := Finset.card_union_le (badR m0 ∪ badR mu ∪ badR j0 ∪ badR ju ∪ badB (π m0) ∪ badB (π mu) ∪ badB (π j0)) (badB (π ju))
    have hu2 := Finset.card_union_le (badR m0 ∪ badR mu ∪ badR j0 ∪ badR ju ∪ badB (π m0) ∪ badB (π mu)) (badB (π j0))
    have hu3 := Finset.card_union_le (badR m0 ∪ badR mu ∪ badR j0 ∪ badR ju ∪ badB (π m0)) (badB (π mu))
    have hu4 := Finset.card_union_le (badR m0 ∪ badR mu ∪ badR j0 ∪ badR ju) (badB (π m0))
    have hu5 := Finset.card_union_le (badR m0 ∪ badR mu ∪ badR j0) (badR ju)
    have hu6 := Finset.card_union_le (badR m0 ∪ badR mu) (badR j0)
    have hu7 := Finset.card_union_le (badR m0) (badR mu)
    dsimp only [badAll]; omega
  have hex_good : ∃ c0 : Fin 9, c0 ∉ badAll := by
    by_contra hall
    push Not at hall
    have hsub : (Finset.univ : Finset (Fin 9)) ⊆ badAll := fun c _ => hall c
    have h9 : 9 ≤ badAll.card := by simpa using Finset.card_le_card hsub
    omega
  obtain ⟨c0, hc0⟩ := hex_good
  -- Unpack `c0 ∉ badAll`: all 4 marked indices miss `[rlo c0, rhi c0]` on red and `[blo c0, bhi c0]` on blue!
  have hmissR : ∀ x, x ∈ [m0, mu, j0, ju] → x < rlo c0 ∨ rhi c0 < x := by
    intro x hx
    have hnot : c0 ∉ badR x := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl <;> intro h <;> apply hc0 <;> simp [badAll, h]
    have h1 : ¬ (rlo c0 ≤ x ∧ x ≤ rhi c0) := fun h => hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
    rcases lt_or_ge x (rlo c0) with hlt | hge
    · exact Or.inl hlt
    · right; exact lt_of_not_ge fun hle => h1 ⟨hge, hle⟩
  have hmissB : ∀ x, x ∈ [m0, mu, j0, ju] → π x < blo c0 ∨ bhi c0 < π x := by
    intro x hx
    have hnot : c0 ∉ badB (π x) := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl <;> intro h <;> apply hc0 <;> simp [badAll, h]
    have h1 : ¬ (blo c0 ≤ π x ∧ π x ≤ bhi c0) := fun h => hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
    rcases lt_or_ge (π x) (blo c0) with hlt | hge
    · exact Or.inl hlt
    · right; exact lt_of_not_ge fun hle => h1 ⟨hge, hle⟩
  have hrlo_pos : 0 < (rlo c0).1 := by
    rcases hmissR m0 (by simp) with h | h
    · exact h
    · exfalso; have hle := hblk_r_le c0; exact not_lt.mpr (Nat.zero_le _) h
  have hrhi_lt : (rhi c0).1 < u - 1 := by
    rcases hmissR mu (by simp) with h | h
    · exfalso; have := (rlo c0).2; change u - 1 < (rlo c0).1 at h; omega
    · exact h
  have hblo_pos : 0 < (blo c0).1 := by
    rcases hmissB j0 (by simp) with h | h
    · simp only [j0, Equiv.apply_symm_apply] at h; exact h
    · exfalso; simp only [j0, Equiv.apply_symm_apply] at h; exact not_lt.mpr (Nat.zero_le _) h
  have hbhi_lt : (bhi c0).1 < u - 1 := by
    rcases hmissB ju (by simp) with h | h
    · exfalso; simp only [ju, Equiv.apply_symm_apply] at h; have := (blo c0).2; change u - 1 < (blo c0).1 at h; omega
    · simp only [ju, Equiv.apply_symm_apply] at h; exact h
  refine ⟨blk c0, fun i j hij => hrs_lt _ _ _ _ (by omega),
    fun i j hij => hR_anti _ ((hrs_mem _).mp (List.getElem_mem _)) _ ((hrs_mem _).mp (List.getElem_mem _))
      (hrs_lt _ _ _ _ (by omega)),
    ⟨hrlo_pos, hrhi_lt, hblo_pos, hbhi_lt⟩, ?_⟩
  -- Case split on whether any marked index crosses between the two gaps!
  by_cases hsole : ∃ m : Fin u, (m < rlo c0 ∧ π m < blo c0) ∨ (rhi c0 < m ∧ bhi c0 < π m)
  · exact Or.inl hsole
  · right
    push Not at hsole
    -- Deduce the two opposite-gap crosses `(m0, ju)` in `G_L` and `(j0, mu)` in `G_R`!
    have hm0_lt : m0 < rlo c0 := hrlo_pos
    have hpm0_gt : bhi c0 < π m0 := by
      rcases hmissB m0 (by simp) with h | h
      · exact absurd h (not_lt.mpr ((hsole m0).1 hm0_lt))
      · exact h
    have hpju_eq : π ju = mu := Equiv.apply_symm_apply π mu
    have hju_lt : ju < rlo c0 := by
      rcases hmissR ju (by simp) with h | h
      · exact h
      · exfalso; exact not_lt.mpr ((hsole ju).2 h) (hpju_eq.symm ▸ hbhi_lt)
    have hju_ne0 : m0 ≠ ju := fun h => hcr0 (show π m0 = mu by rw [h, hpju_eq])
    have hm0_lt_ju : m0 < ju := lt_of_le_of_ne (Fin.mk_le_mk.mpr (Nat.zero_le _)) hju_ne0
    have hpm0_lt_ju : π m0 < π ju := by
      rw [hpju_eq]; exact lt_of_le_of_ne (Fin.mk_le_mk.mpr (by have := (π m0).2; omega)) hcr0
    have hmu_gt : rhi c0 < mu := hrhi_lt
    have hpmu_lt : π mu < blo c0 := by
      rcases hmissB mu (by simp) with h | h
      · exact h
      · exfalso; exact not_lt.mpr ((hsole mu).2 hmu_gt) h
    have hpj0_eq : π j0 = m0 := Equiv.apply_symm_apply π m0
    have hj0_gt : rhi c0 < j0 := by
      rcases hmissR j0 (by simp) with h | h
      · exfalso; exact not_lt.mpr ((hsole j0).1 h) (hpj0_eq.symm ▸ hblo_pos)
      · exact h
    have hj0_neu : j0 ≠ mu := fun h => hcr1 (show π mu = m0 by rw [← h, hpj0_eq])
    have hj0_lt_mu : j0 < mu := lt_of_le_of_ne (Fin.mk_le_mk.mpr (by have := j0.2; omega)) hj0_neu
    have hpj0_lt_mu : π j0 < π mu := by
      rw [hpj0_eq]; exact lt_of_le_of_ne (Fin.mk_le_mk.mpr (Nat.zero_le _)) hcr1.symm
    exact ⟨m0, ju, j0, mu, hm0_lt_ju, hju_lt, hpm0_gt, hpm0_lt_ju, hj0_gt, hj0_lt_mu, hpj0_lt_mu, hpmu_lt⟩

end PlanarGuards

/-! ## 2. Separating the two openings (`separateOpenings_menger`) -/

section SeparateOpenings

/-- **Trim a walk from `V_L` to `V_R` to a minimal subpath whose interior avoids `V_L ∪ V_R`:**
given a walk in `G` from `u ∈ V_L` to `v ∈ V_R` (with `Disjoint V_L V_R`), extracts a sub-walk
`w` from some `u' ∈ V_L` to some `v' ∈ V_R` whose support is contained in `p.support` and whose
strictly internal vertices avoid `V_L ∪ V_R`. -/
private lemma trimWalk_to_minimal_LR {G : Graph} {V_L V_R : Finset ℕ}
    (hdisj : Disjoint V_L V_R) {u v : ℕ} (hu : u ∈ V_L) (hv : v ∈ V_R)
    (p : G.adj.Walk u v) :
    ∃ (u' v' : ℕ) (w : G.adj.Walk u' v'),
      u' ∈ V_L ∧ v' ∈ V_R ∧
      (∀ x ∈ w.support, x ∈ p.support) ∧
      (∀ x ∈ w.support, x ≠ u' → x ∉ V_L) ∧
      (∀ x ∈ w.support, x ≠ v' → x ∉ V_R) := by
  classical
  -- Induct on `p.length`:
  induction hlen : p.length using Nat.strong_induction_on generalizing u v with
  | ind n ih =>
    cases p with
    | nil => exact (Finset.disjoint_left.mp hdisj hu hv).elim
    | @cons _ b _ hab rest =>
      by_cases hbL : b ∈ V_L
      · -- Drop the prefix `u → b` and recurse on `rest`!
        obtain ⟨u', v', w, hu', hv', hsub, hnoL, hnoR⟩ := ih rest.length (by simp [← hlen]) hbL hv rest rfl
        exact ⟨u', v', w, hu', hv', fun x hx => List.mem_cons_of_mem _ (hsub x hx), hnoL, hnoR⟩
      · by_cases hbR : b ∈ V_R
        · -- Single edge `u → b`!
          refine ⟨u, b, SimpleGraph.Walk.cons hab .nil, hu, hbR,
            fun x hx => by
              simp only [SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil, List.mem_cons,
                List.not_mem_nil, or_false] at hx
              rcases hx with rfl | rfl
              · exact List.mem_cons_self ..
              · exact List.mem_cons_of_mem _ rest.start_mem_support,
            fun x hx hxa => by
              simp only [SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil, List.mem_cons,
                List.not_mem_nil, or_false] at hx
              rcases hx with rfl | rfl
              · exact (hxa rfl).elim
              · exact hbL,
            fun x hx hxb => by
              simp only [SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil, List.mem_cons,
                List.not_mem_nil, or_false] at hx
              rcases hx with rfl | rfl
              · exact Finset.disjoint_left.mp hdisj hu
              · exact (hxb rfl).elim⟩
        · -- `b ∉ V_L` and `b ∉ V_R`: find the FIRST hit of `V_L ∪ V_R` along `rest`!
          have hfirst : ∀ {x y : ℕ} (q : G.adj.Walk x y), y ∈ V_R →
              (∃ (z : ℕ) (q1 : G.adj.Walk x z) (q2 : G.adj.Walk z y),
                z ∈ V_L ∧ (∀ t ∈ q2.support, t ∈ q.support) ∧ q2.length ≤ q.length) ∨
              (∃ (v' : ℕ) (q1 : G.adj.Walk x v'),
                v' ∈ V_R ∧ (∀ t ∈ q1.support, t ∈ q.support) ∧
                (∀ t ∈ q1.support, t ∉ V_L) ∧ (∀ t ∈ q1.support, t ≠ v' → t ∉ V_R)) := by
            intro x y q
            induction q with
            | @nil x0 =>
              intro hy
              exact Or.inr ⟨x0, .nil, hy, fun _ h => h,
                fun t ht => by simp only [SimpleGraph.Walk.support_nil, List.mem_singleton] at ht; subst ht; exact Finset.disjoint_right.mp hdisj hy,
                fun t ht hne => by simp only [SimpleGraph.Walk.support_nil, List.mem_singleton] at ht; exact (hne ht).elim⟩
            | @cons x0 x1 y0 h01 q' ihq =>
              intro hy
              by_cases hx0L : x0 ∈ V_L
              · exact Or.inl ⟨x0, .nil, .cons h01 q', hx0L, fun _ h => h, le_rfl⟩
              · by_cases hx0R : x0 ∈ V_R
                · exact Or.inr ⟨x0, .nil, hx0R,
                    fun t ht => by simp only [SimpleGraph.Walk.support_nil, List.mem_singleton] at ht; subst ht; exact List.mem_cons_self ..,
                    fun t ht => by simp only [SimpleGraph.Walk.support_nil, List.mem_singleton] at ht; subst ht; exact hx0L,
                    fun t ht hne => by simp only [SimpleGraph.Walk.support_nil, List.mem_singleton] at ht; exact (hne ht).elim⟩
                · rcases ihq hy with ⟨z, q1, q2, hzL, hsub2, hle2⟩ | ⟨v', q1, hv'R, hsub1, hnoL1, hnoR1⟩
                  · exact Or.inl ⟨z, .cons h01 q1, q2, hzL, fun t ht => List.mem_cons_of_mem _ (hsub2 t ht), by simp; omega⟩
                  · exact Or.inr ⟨v', .cons h01 q1, hv'R,
                      fun t ht => by
                        rcases List.mem_cons.mp ht with rfl | ht'
                        · exact List.mem_cons_self ..
                        · exact List.mem_cons_of_mem _ (hsub1 t ht'),
                      fun t ht => by
                        rcases List.mem_cons.mp ht with rfl | ht'
                        · exact hx0L
                        · exact hnoL1 t ht',
                      fun t ht hne => by
                        rcases List.mem_cons.mp ht with rfl | ht'
                        · exact hx0R
                        · exact hnoR1 t ht' hne⟩
          rcases hfirst rest hv with ⟨z, _, q2, hzL, hsub2, hle2⟩ | ⟨v', q1, hv'R, hsub1, hnoL1, hnoR1⟩
          · -- `q2` starts at `z ∈ V_L` and has strictly smaller length than `cons hab rest`!
            obtain ⟨u', v', w, hu', hv', hsubw, hnoL, hnoR⟩ := ih q2.length (by simp [← hlen]; omega) hzL hv q2 rfl
            exact ⟨u', v', w, hu', hv', fun x hx => List.mem_cons_of_mem _ (hsub2 x (hsubw x hx)), hnoL, hnoR⟩
          · -- `cons hab q1` goes from `u ∈ V_L` to `v' ∈ V_R` with interior avoiding `V_L ∪ V_R`!
            refine ⟨u, v', .cons hab q1, hu, hv'R,
              fun x hx => by
                rcases List.mem_cons.mp hx with rfl | hx'
                · exact List.mem_cons_self ..
                · exact List.mem_cons_of_mem _ (hsub1 x hx'),
              fun x hx hxa => by
                rcases List.mem_cons.mp hx with rfl | hx'
                · exact (hxa rfl).elim
                · exact hnoL1 x hx',
              fun x hx hxv => by
                rcases List.mem_cons.mp hx with rfl | hx'
                · exact Finset.disjoint_left.mp hdisj hu
                · exact hnoR1 x hx' hxv⟩

/-- **Separate the two openings** (Lemma 10.8):
If `G[V_all]` has no `k` pairwise vertex-disjoint `(B_L, B_R)`-paths, then there exists a vertex
subset `Z₂ ⊆ V_J \ (V_L ∪ V_R)` of size `< k` that separates `V_L` and `V_R` in `G[V_J]`, provided
`V_J ⊆ V_all` contains `k` pairwise disjoint connected inner cycles `L i` and `k` pairwise disjoint
connected inner cycles `R i` that every minimal `(V_L, V_R)`-walk in `G[V_J]` must meet, together
with `k` pairwise disjoint blue-leg walks from `B_L` (resp. `B_R`) meeting every `L i` (resp. `R i`). -/
public theorem separateOpenings_menger {G : Graph} {V_all V_J V_L V_R B_L B_R : Finset ℕ} {k : ℕ}
    (hVJ_sub : V_J ⊆ V_all) (hLR_disj : Disjoint V_L V_R)
    (L R : Fin k → Finset ℕ)
    (hL_sub : ∀ i, L i ⊆ V_J) (hR_sub : ∀ i, R i ⊆ V_J)
    (hL_disj : ∀ i j, i ≠ j → Disjoint (L i) (L j))
    (hR_disj : ∀ i j, i ≠ j → Disjoint (R i) (R j))
    (hL_conn : ∀ i, (G.adj.induce (L i : Set ℕ)).Connected)
    (hR_conn : ∀ i, (G.adj.induce (R i : Set ℕ)).Connected)
    -- `k` pairwise disjoint left blue legs (each a subset of `V_all` connected to `B_L` and meeting every `L i`):
    (legL legR : Fin k → Finset ℕ)
    (hlegL_sub : ∀ j, legL j ⊆ V_all) (hlegR_sub : ∀ j, legR j ⊆ V_all)
    (hlegL_disj : ∀ j₁ j₂, j₁ ≠ j₂ → Disjoint (legL j₁) (legL j₂))
    (hlegR_disj : ∀ j₁ j₂, j₁ ≠ j₂ → Disjoint (legR j₁) (legR j₂))
    (hlegL_conn : ∀ j, (G.adj.induce (legL j : Set ℕ)).Connected)
    (hlegR_conn : ∀ j, (G.adj.induce (legR j : Set ℕ)).Connected)
    (hlegL_end : ∀ j, ∃ b ∈ B_L, b ∈ legL j)
    (hlegR_end : ∀ j, ∃ b ∈ B_R, b ∈ legR j)
    (hlegL_hit : ∀ j i, ∃ x ∈ legL j, x ∈ L i)
    (hlegR_hit : ∀ j i, ∃ x ∈ legR j, x ∈ R i)
    -- Every minimal `(V_L, V_R)`-walk in `G[V_J]` (interior off `V_L ∪ V_R`) hits every `L i` and `R i` strictly internally:
    (hmin_hit : ∀ (u' v' : ℕ) (w : G.adj.Walk u' v'),
      u' ∈ V_L → v' ∈ V_R → (∀ x ∈ w.support, x ∈ V_J) →
      (∀ x ∈ w.support, x ≠ u' → x ∉ V_L) →
      (∀ x ∈ w.support, x ≠ v' → x ∉ V_R) →
      (∀ i : Fin k, ∃ x ∈ w.support, x ≠ u' ∧ x ≠ v' ∧ x ∈ L i) ∧
      (∀ i : Fin k, ∃ x ∈ w.support, x ≠ u' ∧ x ≠ v' ∧ x ∈ R i))
    (hnoFlow : ¬ G.HasDisjointPathsIn V_all B_L B_R k) :
    ∃ Z₂ : Finset ℕ, Z₂.card < k ∧ Z₂ ⊆ V_J \ (V_L ∪ V_R) ∧ G.IsSeparatorIn V_J V_L V_R Z₂ := by
  classical
  -- By `Graph.menger_in`, there exists a `(B_L, B_R)`-separator `Z` in `G[V_all]` with `Z.card < k`!
  have hexZ : ∃ Z : Finset ℕ, G.IsSeparatorIn V_all B_L B_R Z ∧ Z.card < k := by
    by_contra hall; push Not at hall
    exact hnoFlow (Graph.menger_in.mpr hall)
  obtain ⟨Z, hZ_sep, hZ_card⟩ := hexZ
  let Z₂ : Finset ℕ := Z ∩ (V_J \ (V_L ∪ V_R))
  have hZ2_sub : Z₂ ⊆ V_J \ (V_L ∪ V_R) := Finset.inter_subset_right
  have hZ2_card : Z₂.card < k := lt_of_le_of_lt (Finset.card_le_card Finset.inter_subset_left) hZ_card
  refine ⟨Z₂, hZ2_card, hZ2_sub, hZ2_sub.trans Finset.sdiff_subset, ?_⟩
  intro u hu v hv p _ hpV
  by_contra hmiss
  push Not at hmiss
  -- Trim `p` to a minimal `(V_L, V_R)`-walk `w` and simplify to a simple path `wp = w.toPath.1`!
  obtain ⟨u', v', w, hu', hv', hw_sub, hw_noL, hw_noR⟩ := trimWalk_to_minimal_LR hLR_disj hu hv p
  let wp := w.toPath.1
  have hwp_p : wp.IsPath := w.toPath.2
  have hwp_sub : ∀ x ∈ wp.support, x ∈ p.support := fun x hx => hw_sub x (w.support_toPath_subset_support hx)
  have hwp_V : ∀ x ∈ wp.support, x ∈ V_J := fun x hx => hpV x (hwp_sub x hx)
  have hwp_noL : ∀ x ∈ wp.support, x ≠ u' → x ∉ V_L := fun x hx => hw_noL x (w.support_toPath_subset_support hx)
  have hwp_noR : ∀ x ∈ wp.support, x ≠ v' → x ∉ V_R := fun x hx => hw_noR x (w.support_toPath_subset_support hx)
  have hwp_int_notZ : ∀ x ∈ wp.support, x ≠ u' → x ≠ v' → x ∉ Z := fun x hx hxu hxv hxZ => by
    have hxZ2 : x ∈ Z₂ := Finset.mem_inter.mpr ⟨hxZ, Finset.mem_sdiff.mpr ⟨hwp_V x hx, by
      simp [hwp_noL x hx hxu, hwp_noR x hx hxv]⟩⟩
    exact hmiss x (hwp_sub x hx) hxZ2
  -- Since `Z.card < k`, find an intact cycle `iL`, intact cycle `iR`, intact leg `jL`, intact leg
  -- `jR`!
  have hpigeon : ∀ (F : Fin k → Finset ℕ), (∀ a b, a ≠ b → Disjoint (F a) (F b)) →
      ∃ i : Fin k, Disjoint (F i) Z := by
    intro F hFdisj
    by_contra hall; push Not at hall
    have hhit : ∀ i : Fin k, ∃ z ∈ Z, z ∈ F i := fun i => by
      have hnd := hall i; rw [Finset.not_disjoint_iff] at hnd
      obtain ⟨z, hzF, hzZ⟩ := hnd; exact ⟨z, hzZ, hzF⟩
    choose f hfZ hfF using hhit
    have hinj : Function.Injective (fun i : Fin k => (⟨f i, hfZ i⟩ : Z)) := fun a b hab => by
      by_contra hne
      have hfeq : f a = f b := congrArg Subtype.val hab
      exact Finset.disjoint_left.mp (hFdisj a b hne) (hfF a) (hfeq ▸ hfF b)
    have hcard := Fintype.card_le_of_injective _ hinj
    simp only [Fintype.card_fin, Fintype.card_coe] at hcard; omega
  obtain ⟨iL, hiL_disj⟩ := hpigeon L hL_disj
  obtain ⟨iR, hiR_disj⟩ := hpigeon R hR_disj
  obtain ⟨jL, hjL_disj⟩ := hpigeon legL hlegL_disj
  obtain ⟨jR, hjR_disj⟩ := hpigeon legR hlegR_disj
  -- Stitch `bL → (legL jL) → xL_hit → (L iL) → xL_w → (interior of wp) → xR_w → (R iR) → xR_hit → (legR jR) → bR`!
  obtain ⟨hL_hits, hR_hits⟩ := hmin_hit u' v' wp hu' hv' hwp_V hwp_noL hwp_noR
  obtain ⟨xLw, hxLw_supp, hxLw_neu, hxLw_nev, hxLw_L⟩ := hL_hits iL
  obtain ⟨xRw, hxRw_supp, hxRw_neu, hxRw_nev, hxRw_R⟩ := hR_hits iR
  obtain ⟨bL, hbL_B, hbL_leg⟩ := hlegL_end jL
  obtain ⟨bR, hbR_B, hbR_leg⟩ := hlegR_end jR
  obtain ⟨xLh, hxLh_leg, hxLh_L⟩ := hlegL_hit jL iL
  obtain ⟨xRh, hxRh_leg, hxRh_R⟩ := hlegR_hit jR iR
  -- Helper: extract a walk in `G` staying inside `S` from `(G.adj.induce S).Connected`.
  have hconn_walk : ∀ {S : Finset ℕ}, (G.adj.induce (S : Set ℕ)).Connected →
      ∀ {a b : ℕ}, a ∈ S → b ∈ S → ∃ q : G.adj.Walk a b, ∀ t ∈ q.support, t ∈ S := by
    intro S hS a b ha hb
    obtain ⟨q0⟩ := hS.preconnected ⟨a, ha⟩ ⟨b, hb⟩
    let hom : G.adj.induce (S : Set ℕ) →g G.adj := ⟨Subtype.val, fun h => h⟩
    refine ⟨q0.map hom, fun t ht => ?_⟩
    rw [SimpleGraph.Walk.support_map, List.mem_map] at ht
    obtain ⟨x, _, rfl⟩ := ht; exact x.2
  obtain ⟨q1, hq1⟩ := hconn_walk (hlegL_conn jL) hbL_leg hxLh_leg
  obtain ⟨q2, hq2⟩ := hconn_walk (hL_conn iL) hxLh_L hxLw_L
  obtain ⟨q4, hq4⟩ := hconn_walk (hR_conn iR) hxRw_R hxRh_R
  obtain ⟨q5, hq5⟩ := hconn_walk (hlegR_conn jR) hxRh_leg hbR_leg
  -- Because `wp` is a simple path (`hwp_p`), any sub-walk between two internal vertices `xLw, xRw ∈ wp.support \ {u', v'}`
  -- avoids both endpoints `u'` and `v'`!
  have hsub_internal : ∀ {a b : ℕ} (ha : a ∈ wp.support) (hb : b ∈ wp.support),
      a ≠ u' → a ≠ v' → b ≠ u' → b ≠ v' →
      ∃ q3 : G.adj.Walk a b, ∀ t ∈ q3.support, t ∈ wp.support ∧ t ≠ u' ∧ t ≠ v' := by
    intro a b ha hb hau hav hbu hbv
    -- Induct on `wp.IsPath`: dropping `u'` (head) and `v'` (last) leaves a path `wp_mid` containing both `a` and `b`!
    have hsplit : ∀ {x y : ℕ} (q : G.adj.Walk x y), q.IsPath →
        ∀ {a b : ℕ}, a ∈ q.support → b ∈ q.support → a ≠ x → a ≠ y → b ≠ x → b ≠ y →
        ∃ r : G.adj.Walk a b, ∀ t ∈ r.support, t ∈ q.support ∧ t ≠ x ∧ t ≠ y := by
      intro x y q hqp a b ha hb hax hay hbx hby
      have hnd := hqp.support_nodup
      have hsupp_eq : q.support = (q.takeUntil a ha).support ++ (q.dropUntil a ha).support.tail := by
        have h1 := congrArg SimpleGraph.Walk.support (q.take_spec ha)
        rw [SimpleGraph.Walk.support_append] at h1; exact h1.symm
      have hnodup_app : ((q.takeUntil a ha).support ++ (q.dropUntil a ha).support.tail).Nodup := hsupp_eq ▸ hnd
      have hdisj_ht : ∀ t ∈ (q.takeUntil a ha).support, t ∉ (q.dropUntil a ha).support.tail :=
        fun t ht1 ht2 => (List.nodup_append.mp hnodup_app).2.2 t ht1 t ht2 rfl
      have hcons_mem : ∀ {p0 p1 : ℕ} (w0 : G.adj.Walk p0 p1) (t : ℕ), t ∈ w0.support → t = p0 ∨ t ∈ w0.support.tail := by
        intro p0 p1 w0 t ht
        cases w0 with
        | nil => simp only [SimpleGraph.Walk.support_nil, List.mem_singleton] at ht; exact Or.inl ht
        | cons _ _ =>
          rw [SimpleGraph.Walk.support_cons, List.mem_cons] at ht
          rcases ht with rfl | htl; exact Or.inl rfl; exact Or.inr htl
      have hx_in_take : x ∈ (q.takeUntil a ha).support := (q.takeUntil a ha).start_mem_support
      have hx_not_drop : x ∉ (q.dropUntil a ha).support := fun hx => by
        rcases hcons_mem (q.dropUntil a ha) x hx with heq | htail
        · exact hax heq.symm
        · exact hdisj_ht x hx_in_take htail
      have hy_not_take : y ∉ (q.takeUntil a ha).support := fun hy => by
        rcases hcons_mem (q.dropUntil a ha) y (q.dropUntil a ha).end_mem_support with heq | htail
        · exact hay heq.symm
        · exact hdisj_ht y hy htail
      by_cases hb_drop : b ∈ (q.dropUntil a ha).support
      · let r := (q.dropUntil a ha).takeUntil b hb_drop
        have hr_sub_d : ∀ t ∈ r.support, t ∈ (q.dropUntil a ha).support :=
          fun t ht => (q.dropUntil a ha).support_takeUntil_subset_support hb_drop ht
        have hr_sub_q : ∀ t ∈ r.support, t ∈ q.support :=
          fun t ht => q.support_dropUntil_subset_support ha (hr_sub_d t ht)
        have hy_not_r : y ∉ r.support := fun hy => by
          have hd_p : (q.dropUntil a ha).IsPath := hqp.dropUntil ha
          have hd_eq : (q.dropUntil a ha).support = r.support ++ ((q.dropUntil a ha).dropUntil b hb_drop).support.tail := by
            have h1 := congrArg SimpleGraph.Walk.support ((q.dropUntil a ha).take_spec hb_drop)
            rw [SimpleGraph.Walk.support_append] at h1; exact h1.symm
          have hnd_d := hd_eq ▸ hd_p.support_nodup
          have hdisj_r := (List.nodup_append.mp hnd_d).2.2
          rcases hcons_mem ((q.dropUntil a ha).dropUntil b hb_drop) y ((q.dropUntil a ha).dropUntil b hb_drop).end_mem_support with heq | htl
          · exact hby heq.symm
          · exact hdisj_r y hy y htl rfl
        exact ⟨r, fun t ht => ⟨hr_sub_q t ht, fun htx => hx_not_drop (htx ▸ hr_sub_d t ht), fun hty => hy_not_r (hty ▸ ht)⟩⟩
      · have hb_take : b ∈ (q.takeUntil a ha).support := by
          rw [hsupp_eq, List.mem_append] at hb
          rcases hb with h1 | h2
          · exact h1
          · exact (hb_drop (List.mem_of_mem_tail h2)).elim
        let r0 := (q.takeUntil a ha).dropUntil b hb_take
        have hr0_sub_t : ∀ t ∈ r0.support, t ∈ (q.takeUntil a ha).support :=
          fun t ht => (q.takeUntil a ha).support_dropUntil_subset_support hb_take ht
        have hr0_sub_q : ∀ t ∈ r0.support, t ∈ q.support :=
          fun t ht => q.support_takeUntil_subset_support ha (hr0_sub_t t ht)
        have hx_not_r0 : x ∉ r0.support := fun hx => by
          have ht_p : (q.takeUntil a ha).IsPath := hqp.takeUntil ha
          have ht_eq : (q.takeUntil a ha).support = ((q.takeUntil a ha).takeUntil b hb_take).support ++ r0.support.tail := by
            have h1 := congrArg SimpleGraph.Walk.support ((q.takeUntil a ha).take_spec hb_take)
            rw [SimpleGraph.Walk.support_append] at h1; exact h1.symm
          have hnd_t := ht_eq ▸ ht_p.support_nodup
          have hdisj_t := (List.nodup_append.mp hnd_t).2.2
          rcases hcons_mem r0 x hx with heq | htl
          · exact hbx heq.symm
          · exact hdisj_t x ((q.takeUntil a ha).takeUntil b hb_take).start_mem_support x htl rfl
        refine ⟨r0.reverse, fun t ht => ?_⟩
        rw [SimpleGraph.Walk.support_reverse, List.mem_reverse] at ht
        exact ⟨hr0_sub_q t ht, fun htx => hx_not_r0 (htx ▸ ht), fun hty => hy_not_take (hty ▸ hr0_sub_t t ht)⟩
    exact hsplit wp hwp_p ha hb hau hav hbu hbv
  obtain ⟨q3, hq3⟩ := hsub_internal hxLw_supp hxRw_supp hxLw_neu hxLw_nev hxRw_neu hxRw_nev
  let q_full : G.adj.Walk bL bR := q1.append (q2.append (q3.append (q4.append q5)))
  have hmem_app : ∀ {a b c : ℕ} (w₁ : G.adj.Walk a b) (w₂ : G.adj.Walk b c) (t : ℕ),
      t ∈ (w₁.append w₂).support → t ∈ w₁.support ∨ t ∈ w₂.support := fun w₁ w₂ t ht => by
    rw [SimpleGraph.Walk.support_append, List.mem_append] at ht
    rcases ht with h1 | h2
    · exact Or.inl h1
    · exact Or.inr (List.mem_of_mem_tail h2)
  have hq_full_V : ∀ t ∈ q_full.support, t ∈ V_all := fun t ht => by
    rcases hmem_app _ _ t ht with h1 | ht1
    · exact hlegL_sub jL (hq1 t h1)
    · rcases hmem_app _ _ t ht1 with h2 | ht2
      · exact hVJ_sub (hL_sub iL (hq2 t h2))
      · rcases hmem_app _ _ t ht2 with h3 | ht3
        · exact hVJ_sub (hwp_V t (hq3 t h3).1)
        · rcases hmem_app _ _ t ht3 with h4 | h5
          · exact hVJ_sub (hR_sub iR (hq4 t h4))
          · exact hlegR_sub jR (hq5 t h5)
  have hq_full_notZ : ∀ t ∈ q_full.support, t ∉ Z := fun t ht => by
    rcases hmem_app _ _ t ht with h1 | ht1
    · exact Finset.disjoint_left.mp hjL_disj (hq1 t h1)
    · rcases hmem_app _ _ t ht1 with h2 | ht2
      · exact Finset.disjoint_left.mp hiL_disj (hq2 t h2)
      · rcases hmem_app _ _ t ht2 with h3 | ht3
        · exact hwp_int_notZ t (hq3 t h3).1 (hq3 t h3).2.1 (hq3 t h3).2.2
        · rcases hmem_app _ _ t ht3 with h4 | h5
          · exact Finset.disjoint_left.mp hiR_disj (hq4 t h4)
          · exact Finset.disjoint_left.mp hjR_disj (hq5 t h5)
  obtain ⟨z, hz_supp, hzZ⟩ := (Graph.isSeparatorIn_iff_walk.mp hZ_sep).2 bL hbL_B bR hbR_B q_full hq_full_V
  exact hq_full_notZ z hz_supp hzZ

end SeparateOpenings

/-! ## 3. Largest minimum source side (`largestMinSourceSide`) -/

section LargestMinSourceSide

/-- Convert a simple walk `p : G.adj.Walk u v` (`p.IsPath`) in `G[V]` into a `Path` of `G`! -/
public theorem walk_to_path {G : Graph} {V : Set ℕ} {u v : ℕ}
    (p : G.adj.Walk u v) (hp : p.IsPath) (hpV : ∀ w ∈ p.support, w ∈ V) :
    ∃ P : Path,
      P.IsPathIn G V {e | e < G.m} ∧
      P.verts = p.support ∧ P.first = u ∧ P.last = v := by
  classical
  induction p with
  | @nil u0 =>
    refine ⟨⟨[u0], []⟩, ⟨List.cons_ne_nil _ _, List.nodup_singleton _, rfl,
      fun w hw => hpV w (by simpa using hw), fun i => Fin.elim0 i⟩, rfl, rfl, rfl⟩
  | @cons a b c hab rest ih =>
    have hrest_p : rest.IsPath := hp.of_cons
    have hrest_V : ∀ w ∈ rest.support, w ∈ V := fun w hw => hpV w (List.mem_cons_of_mem _ hw)
    obtain ⟨P0, hP0, hverts0, hfirst0, hlast0⟩ := ih hrest_p hrest_V
    -- Extract an edge index `e < G.m` witnessing `hab : G.adj.Adj a b`!
    obtain ⟨_, e_pair, he_mem, hJ⟩ := hab
    obtain ⟨idx, hidx, hidx_eq⟩ := List.mem_iff_getElem.mp he_mem
    have hidx_m : idx < G.m := hidx
    have ha_not : a ∉ rest.support := by
      have hnd : (a :: rest.support).Nodup := hp.support_nodup
      exact (List.nodup_cons.mp hnd).1
    refine ⟨⟨a :: P0.verts, idx :: P0.edges⟩, ⟨List.cons_ne_nil _ _,
      List.nodup_cons.mpr ⟨hverts0 ▸ ha_not, hP0.2.1⟩,
      by simp [hP0.2.2.1],
      fun w hw => by
        rcases List.mem_cons.mp hw with rfl | hw'
        · exact hpV w (List.mem_cons_self ..)
        · exact hP0.2.2.2.1 w hw',
      fun ⟨i, hi⟩ => ?_⟩, by change a :: P0.verts = a :: rest.support; rw [hverts0], rfl, ?_⟩
    · cases i with
      | zero =>
        refine ⟨hidx_m, hidx_m, ?_⟩
        have hget0 : (a :: P0.verts).getD 0 0 = a := rfl
        have hget1 : (a :: P0.verts).getD 1 0 = b := by
          rw [← hfirst0]
          cases hvs : P0.verts with
          | nil => exact (hP0.1 hvs).elim
          | cons x xs => simp [Path.first, hvs]
        rw [hget0, hget1]
        have he_eq : G.edge ⟨idx, hidx_m⟩ = e_pair := hidx_eq
        simpa [he_eq] using hJ
      | succ i' =>
        have hi' : i' < P0.edges.length := by simpa using hi
        obtain ⟨hlt, hmem, hJ'⟩ := hP0.2.2.2.2 ⟨i', hi'⟩
        refine ⟨hlt, hmem, ?_⟩
        simpa using hJ'
    · have hne0 : P0.verts ≠ [] := hP0.1
      unfold Path.last at hlast0 ⊢
      cases hvs : P0.verts with
      | nil => exact (hne0 hvs).elim
      | cons x xs => simp only [hvs, List.getLastD_cons] at hlast0 ⊢; exact hlast0

/-- Maximum source side of a `(P, T)`-separator `S` in `G[V_H]`: all vertices of `S` together with
all vertices of `V_H \ S` that cannot reach `T \ S` in `G[V_H \ S]` (Lemma 10.8). -/
private noncomputable def maxSourceSide (G : Graph) (V_H T S : Finset ℕ) : Finset ℕ := by
  classical
  exact V_H.filter fun v =>
    v ∈ S ∨ ∀ t ∈ T, t ∉ S → ∀ w : G.adj.Walk v t, ∃ x ∈ w.support, x ∉ V_H ∨ x ∈ S

/-- Basic properties of `maxSourceSide G V_H T S`. -/
private lemma maxSourceSide_props {G : Graph} {V_H P T S : Finset ℕ}
    (hP_sub : P ⊆ V_H) (hS_sep : G.IsSeparatorIn V_H P T S) :
    let A := maxSourceSide G V_H T S
    P ⊆ A ∧ S ⊆ A ∧ A ⊆ V_H ∧
    (∀ t ∈ T, t ∈ A → t ∈ S) ∧
    (∀ u ∈ A \ S, ∀ v ∈ V_H \ A, ¬ G.adj.Adj u v) := by
  classical
  intro A
  have hS_sub : S ⊆ V_H := hS_sep.1
  have hPA : P ⊆ A := fun u hu => Finset.mem_filter.mpr ⟨hP_sub hu, by
    by_cases huS : u ∈ S
    · exact Or.inl huS
    · right
      intro t ht _ w
      by_contra hall; push Not at hall
      obtain ⟨x, hx, hxS⟩ := (Graph.isSeparatorIn_iff_walk.mp hS_sep).2 u hu t ht w (fun y hy => (hall y hy).1)
      exact (hall x hx).2 hxS⟩
  have hSA : S ⊆ A := fun s hs => Finset.mem_filter.mpr ⟨hS_sub hs, Or.inl hs⟩
  have hAV : A ⊆ V_H := Finset.filter_subset _ _
  have hTA : ∀ t ∈ T, t ∈ A → t ∈ S := fun t ht htA => by
    rcases (Finset.mem_filter.mp htA).2 with htS | hno
    · exact htS
    · by_contra ht_notS
      obtain ⟨x, hx, hbad⟩ := hno t ht ht_notS .nil
      simp only [SimpleGraph.Walk.support_nil, List.mem_singleton] at hx
      subst hx
      rcases hbad with hnotV | hS
      · exact hnotV (hAV htA)
      · exact ht_notS hS
  have hnoEdge : ∀ u ∈ A \ S, ∀ v ∈ V_H \ A, ¬ G.adj.Adj u v := fun u hu v hv huv => by
    obtain ⟨huA, huS⟩ := Finset.mem_sdiff.mp hu
    obtain ⟨hvV, hvA⟩ := Finset.mem_sdiff.mp hv
    have hvS : v ∉ S := fun h => hvA (hSA h)
    have hvn : ¬ (v ∈ S ∨ ∀ t ∈ T, t ∉ S → ∀ w : G.adj.Walk v t, ∃ x ∈ w.support, x ∉ V_H ∨ x ∈ S) :=
      fun h => hvA (Finset.mem_filter.mpr ⟨hvV, h⟩)
    push Not at hvn
    obtain ⟨_, t, htT, htS, w, hw⟩ := hvn
    rcases (Finset.mem_filter.mp huA).2 with h | hno
    · exact huS h
    · obtain ⟨x, hx, hbad⟩ := hno t htT htS (.cons huv w)
      rcases List.mem_cons.mp hx with rfl | hx'
      · rcases hbad with hnotV | hS
        · exact hnotV (hAV huA)
        · exact huS hS
      · rcases hbad with hnotV | hS
        · exact hnotV (hw x hx').1
        · exact (hw x hx').2 hS
  exact ⟨hPA, hSA, hAV, hTA, hnoEdge⟩

/-- Connectedness of `G[maxSourceSide G V_H T S]` for a minimum `(P, T)`-separator `S` (Lemma 10.8):
any component of `A` disjoint from `P` meets `S` by connectedness of `G[V_H]`, and moving it to `F`
would lower the separator order! -/
private lemma maxSourceSide_connected {G : Graph} {V_H P T S : Finset ℕ}
    (hP_sub : P ⊆ V_H) (hV_conn : (G.adj.induce (V_H : Set ℕ)).Connected)
    (hP_conn : (G.adj.induce (P : Set ℕ)).Connected)
    (hS_min : G.IsMinSeparatorIn V_H P T S) :
    (G.adj.induce (maxSourceSide G V_H T S : Set ℕ)).Connected := by
  classical
  let A := maxSourceSide G V_H T S
  obtain ⟨hPA, hSA, hAV, hTA, hnoEdge⟩ := maxSourceSide_props hP_sub hS_min.1
  obtain ⟨⟨p0, hp0⟩⟩ := hP_conn.nonempty
  let C_P : Finset ℕ := A.filter fun v =>
    ∃ hv : v ∈ A, (G.adj.induce (A : Set ℕ)).Reachable ⟨p0, hPA hp0⟩ ⟨v, hv⟩
  have hCP_sub_A : C_P ⊆ A := Finset.filter_subset _ _
  have hP_sub_CP : P ⊆ C_P := fun u hu => Finset.mem_filter.mpr ⟨hPA hu, hPA hu, by
    obtain ⟨w⟩ := hP_conn.preconnected ⟨p0, hp0⟩ ⟨u, hu⟩
    let hom : G.adj.induce (P : Set ℕ) →g G.adj.induce (A : Set ℕ) :=
      ⟨fun x => ⟨x.1, hPA x.2⟩, fun h => h⟩
    exact ⟨w.map hom⟩⟩
  -- Helper: any walk in `G[V_H]` from `a ∈ X` to `b ∉ X` contains an edge `(u, v)` with `u ∈ X, v ∈ V_H \ X`.
  have hexit : ∀ {X : Finset ℕ} {a b : ℕ} (w : G.adj.Walk a b),
      (∀ t ∈ w.support, t ∈ V_H) → a ∈ X → b ∉ X →
      ∃ u ∈ w.support, ∃ v ∈ w.support, u ∈ X ∧ v ∈ V_H \ X ∧ G.adj.Adj u v := by
    intro X a b w
    induction w with
    | nil => intro _ ha hb; exact (hb ha).elim
    | @cons x0 x1 y0 h01 rest ihw =>
      intro hwV hx0 hy0
      by_cases hx1 : x1 ∈ X
      · obtain ⟨u, hu, v, hv, huX, hvX, huv⟩ := ihw (fun t ht => hwV t (List.mem_cons_of_mem _ ht)) hx1 hy0
        exact ⟨u, List.mem_cons_of_mem _ hu, v, List.mem_cons_of_mem _ hv, huX, hvX, huv⟩
      · exact ⟨x0, List.mem_cons_self .., x1, List.mem_cons_of_mem _ rest.start_mem_support,
          hx0, Finset.mem_sdiff.mpr ⟨hwV x1 (List.mem_cons_of_mem _ rest.start_mem_support), hx1⟩, h01⟩
  -- Show `A ⊆ C_P` (otherwise `S' := S ∩ C_P` is a strictly smaller `(P, T)`-separator!).
  have hA_sub_CP : A ⊆ C_P := by
    by_contra hnot
    obtain ⟨y, hyA, hy_notCP⟩ := Finset.not_subset.mp hnot
    let S' : Finset ℕ := S ∩ C_P
    -- Step 1: `S'` is a `(P, T)`-separator in `G[V_H]`!
    have hS'_sep : G.IsSeparatorIn V_H P T S' := by
      rw [Graph.isSeparatorIn_iff_walk]
      refine ⟨(Finset.inter_subset_left).trans hS_min.1.1, fun a ha b hb w hwV => ?_⟩
      by_cases hbCP : b ∈ C_P
      · exact ⟨b, w.end_mem_support, Finset.mem_inter.mpr ⟨hTA b hb (hCP_sub_A hbCP), hbCP⟩⟩
      · obtain ⟨u, hu_supp, v, _, huCP, hv_sdiff, huv⟩ := hexit w hwV (hP_sub_CP ha) hbCP
        obtain ⟨hvV, hv_notCP⟩ := Finset.mem_sdiff.mp hv_sdiff
        have hv_notA : v ∉ A := fun hvA => by
          obtain ⟨_, huA, hreach⟩ := Finset.mem_filter.mp huCP
          exact hv_notCP (Finset.mem_filter.mpr ⟨hvA, hvA, hreach.trans (SimpleGraph.Adj.reachable huv)⟩)
        have huS : u ∈ S := by
          by_contra hu_notS
          exact hnoEdge u (Finset.mem_sdiff.mpr ⟨hCP_sub_A huCP, hu_notS⟩) v (Finset.mem_sdiff.mpr ⟨hvV, hv_notA⟩) huv
        exact ⟨u, hu_supp, Finset.mem_inter.mpr ⟨huS, huCP⟩⟩
    -- Step 2: `S'.card < S.card` (walk from `y ∈ A \ C_P` to `p0 ∈ C_P` in `G[V_H]` must exit `A \ C_P` through `S \ C_P`!)
    obtain ⟨q_ind⟩ := hV_conn.preconnected ⟨y, hAV hyA⟩ ⟨p0, hP_sub hp0⟩
    let hom : G.adj.induce (V_H : Set ℕ) →g G.adj := ⟨Subtype.val, fun h => h⟩
    let q := q_ind.map hom
    have hqV : ∀ t ∈ q.support, t ∈ V_H := fun t ht => by
      rw [SimpleGraph.Walk.support_map, List.mem_map] at ht; obtain ⟨x, _, rfl⟩ := ht; exact x.2
    obtain ⟨u, _, v, _, hu_sdiff, hv_sdiff, huv⟩ :=
      hexit q hqV (Finset.mem_sdiff.mpr ⟨hyA, hy_notCP⟩) (fun h => (Finset.mem_sdiff.mp h).2 (hP_sub_CP hp0))
    obtain ⟨huA, hu_notCP⟩ := Finset.mem_sdiff.mp hu_sdiff
    obtain ⟨hvV, hv_notAC⟩ := Finset.mem_sdiff.mp hv_sdiff
    have hv_notA : v ∉ A := fun hvA => by
      have hvCP : v ∈ C_P := by by_contra h; exact hv_notAC (Finset.mem_sdiff.mpr ⟨hvA, h⟩)
      obtain ⟨_, _, hreach⟩ := Finset.mem_filter.mp hvCP
      exact hu_notCP (Finset.mem_filter.mpr ⟨huA, huA, hreach.trans (SimpleGraph.Adj.reachable huv.symm)⟩)
    have huS : u ∈ S := by
      by_contra hu_notS
      exact hnoEdge u (Finset.mem_sdiff.mpr ⟨huA, hu_notS⟩) v (Finset.mem_sdiff.mpr ⟨hvV, hv_notA⟩) huv
    have hlt : S'.card < S.card := Finset.card_lt_card
      (Finset.ssubset_iff_of_subset Finset.inter_subset_left |>.mpr ⟨u, huS, fun h => hu_notCP (Finset.mem_inter.mp h).2⟩)
    have hle := hS_min.2 S' hS'_sep
    omega
  have : Nonempty (A : Set ℕ) := ⟨⟨p0, hPA hp0⟩⟩
  refine ⟨fun ⟨x, hx⟩ ⟨y, hy⟩ => ?_⟩
  have hrx := (Finset.mem_filter.mp (hA_sub_CP hx)).2.2
  have hry := (Finset.mem_filter.mp (hA_sub_CP hy)).2.2
  exact hrx.symm.trans hry

/-- **Largest minimum source side** (Lemma 10.8):
In a finite connected induced subgraph `G[V_H]` with `z ∈ V_H`, target set `T ⊆ V_H`, and
`1 ≤ k ≤ T.card`, produces a separation `(A, F)` of `G[V_H]` (with `F = (V_H \ A) ∪ S`, `S = A ∩ F`)
such that `z ∈ A`, `S ⊆ A ⊆ V_H`, `S.card = k`, `G[A]` is connected, `T ∩ A ⊆ S`, no edge joins
`A \ S` to `V_H \ A`, and `G[(V_H \ A) ∪ S]` has `k` pairwise vertex-disjoint `(S, T)`-paths. -/
public theorem largestMinSourceSide {G : Graph} {V_H T : Finset ℕ} {z k : ℕ}
    (hz : z ∈ V_H) (hT_sub : T ⊆ V_H) (hk1 : 1 ≤ k) (hkT : k ≤ T.card)
    (hconn : (G.adj.induce (V_H : Set ℕ)).Connected) :
    ∃ (A S : Finset ℕ),
      z ∈ A ∧ S ⊆ A ∧ A ⊆ V_H ∧ S.card = k ∧
      (G.adj.induce (A : Set ℕ)).Connected ∧
      (∀ t ∈ T, t ∈ A → t ∈ S) ∧
      (∀ u ∈ A \ S, ∀ v ∈ V_H \ A, ¬ G.adj.Adj u v) ∧
      G.HasDisjointPathsIn ((V_H \ A) ∪ S) S T k := by
  classical
  -- Induct on `i` from `1` to `k`: for every `1 ≤ i ≤ k`, there exists connected `P_i ⊆ V_H` with
  -- `z ∈ P_i` and minimum `(P_i, T)`-separator size `i`!
  have hstep : ∀ i, 1 ≤ i → i ≤ k →
      ∃ (P S : Finset ℕ),
        z ∈ P ∧ P ⊆ V_H ∧ (G.adj.induce (P : Set ℕ)).Connected ∧
        G.IsMinSeparatorIn V_H P T S ∧ S.card = i ∧
        ∀ S', G.IsMinSeparatorIn V_H P T S' →
          (maxSourceSide G V_H T S').card ≤ (maxSourceSide G V_H T S).card := by
    intro i hi1 hik
    induction i with
    | zero => omega
    | succ i' ih =>
      have hpick_max : ∀ (P : Finset ℕ) (m : ℕ), P ⊆ V_H →
          (∃ S0, G.IsMinSeparatorIn V_H P T S0 ∧ S0.card = m) →
          ∃ S, G.IsMinSeparatorIn V_H P T S ∧ S.card = m ∧
            ∀ S', G.IsMinSeparatorIn V_H P T S' →
              (maxSourceSide G V_H T S').card ≤ (maxSourceSide G V_H T S).card := by
        intro P m _ ⟨S0, hS0_min, hS0_card⟩
        let cands : Finset (Finset ℕ) := V_H.powerset.filter fun S => G.IsMinSeparatorIn V_H P T S
        have hS0_mem : S0 ∈ cands := Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hS0_min.1.1, hS0_min⟩
        obtain ⟨S, hS_mem, hS_max⟩ := Finset.exists_max_image cands
          (fun S => (maxSourceSide G V_H T S).card) ⟨S0, hS0_mem⟩
        have hS_min := (Finset.mem_filter.mp hS_mem).2
        have hS_eq : S.card = m := le_antisymm (hS0_card ▸ hS_min.2 S0 hS0_min.1) (hS0_card ▸ hS0_min.2 S hS_min.1)
        exact ⟨S, hS_min, hS_eq, fun S' hS' =>
          hS_max S' (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hS'.1.1, hS'⟩)⟩
      by_cases hi0 : i' = 0
      · subst hi0
        have hP_sub : ({z} : Finset ℕ) ⊆ V_H := Finset.singleton_subset_iff.mpr hz
        have : Nonempty (({z} : Finset ℕ) : Set ℕ) := ⟨⟨z, Finset.mem_singleton_self z⟩⟩
        have hP_conn : (G.adj.induce (({z} : Finset ℕ) : Set ℕ)).Connected :=
          ⟨fun ⟨a, ha⟩ ⟨b, hb⟩ => by
            simp only [Finset.mem_coe, Finset.mem_singleton] at ha hb
            subst ha; subst hb; exact .refl _⟩
        have hsep1 : G.IsMinSeparatorIn V_H {z} T {z} := by
          refine ⟨⟨hP_sub, fun u hu _ _ p _ _ => ⟨u, p.start_mem_support, hu⟩⟩,
            fun S' hS' => ?_⟩
          have hT_ne : T.Nonempty := Finset.card_pos.mp (by omega)
          obtain ⟨t0, ht0⟩ := hT_ne
          obtain ⟨q0⟩ := hconn.preconnected ⟨z, hz⟩ ⟨t0, hT_sub ht0⟩
          let hom : G.adj.induce (V_H : Set ℕ) →g G.adj := ⟨Subtype.val, fun h => h⟩
          obtain ⟨x, _, hxS'⟩ := (Graph.isSeparatorIn_iff_walk.mp hS').2 z (Finset.mem_singleton_self z) t0 ht0 (q0.map hom)
            (fun y hy => by rw [SimpleGraph.Walk.support_map, List.mem_map] at hy; obtain ⟨a, _, rfl⟩ := hy; exact a.2)
          exact Finset.one_le_card.mpr ⟨x, hxS'⟩
        obtain ⟨S, hS_min, hS_card, hS_max⟩ := hpick_max {z} 1 hP_sub ⟨{z}, hsep1, Finset.card_singleton z⟩
        exact ⟨{z}, S, Finset.mem_singleton_self z, hP_sub, hP_conn, hS_min, hS_card, hS_max⟩
      · obtain ⟨P, S, hzP, hP_sub, hP_conn, hS_min, hS_card, hS_max⟩ := ih (by omega) (by omega)
        let A := maxSourceSide G V_H T S
        obtain ⟨hPA, hSA, hAV, hTA, hnoEdge⟩ := maxSourceSide_props hP_sub hS_min.1
        have hA_conn : (G.adj.induce (A : Set ℕ)).Connected := maxSourceSide_connected hP_sub hconn hP_conn hS_min
        have hex_out : ∃ t ∈ T, t ∉ A := by
          by_contra hall; push Not at hall
          have hTS : T ⊆ S := fun t ht => hTA t ht (hall t ht)
          have := Finset.card_le_card hTS; omega
        obtain ⟨t_out, ht_out_T, ht_out_notA⟩ := hex_out
        obtain ⟨q_conn⟩ := hconn.preconnected ⟨z, hz⟩ ⟨t_out, hT_sub ht_out_T⟩
        have hex_edge : ∃ u ∈ A, ∃ w ∈ V_H \ A, G.adj.Adj u w := by
          have hwalk_exit : ∀ {x y : (V_H : Set ℕ)} (q : (G.adj.induce (V_H : Set ℕ)).Walk x y),
              x.1 ∈ A → y.1 ∉ A → ∃ u ∈ A, ∃ w ∈ V_H \ A, G.adj.Adj u w := by
            intro x y q
            induction q with
            | nil => intro hx hy; exact (hy hx).elim
            | @cons x0 x1 y0 h01 rest ihq =>
              intro hx0 hy0
              by_cases hx1 : x1.1 ∈ A
              · exact ihq hx1 hy0
              · exact ⟨x0.1, hx0, x1.1, Finset.mem_sdiff.mpr ⟨x1.2, hx1⟩, h01⟩
          exact hwalk_exit q_conn (hPA hzP) ht_out_notA
        obtain ⟨u0, hu0A, w0, hw0_sdiff, huw0⟩ := hex_edge
        obtain ⟨hw0V, hw0_notA⟩ := Finset.mem_sdiff.mp hw0_sdiff
        let P' : Finset ℕ := insert w0 A
        have hP'_sub : P' ⊆ V_H := Finset.insert_subset_iff.mpr ⟨hw0V, hAV⟩
        have hP'_conn : (G.adj.induce (P' : Set ℕ)).Connected := by
          have hA_sub_P' : A ⊆ P' := Finset.subset_insert w0 A
          have : Nonempty (P' : Set ℕ) := ⟨⟨u0, hA_sub_P' hu0A⟩⟩
          have hreachA : ∀ x : (A : Set ℕ), (G.adj.induce (P' : Set ℕ)).Reachable ⟨u0, hA_sub_P' hu0A⟩ ⟨x.1, hA_sub_P' x.2⟩ := by
            intro x
            obtain ⟨q⟩ := hA_conn.preconnected ⟨u0, hu0A⟩ x
            let hom : G.adj.induce (A : Set ℕ) →g G.adj.induce (P' : Set ℕ) :=
              ⟨fun y => ⟨y.1, hA_sub_P' y.2⟩, fun h => h⟩
            exact ⟨q.map hom⟩
          have hreach_all : ∀ x : (P' : Set ℕ), (G.adj.induce (P' : Set ℕ)).Reachable ⟨u0, hA_sub_P' hu0A⟩ x := by
            rintro ⟨x, hx⟩
            rcases Finset.mem_insert.mp hx with rfl | hxA
            · exact SimpleGraph.Adj.reachable huw0
            · exact hreachA ⟨x, hxA⟩
          exact ⟨fun x y => (hreach_all x).symm.trans (hreach_all y)⟩
        have hw0_notS : w0 ∉ S := fun h => hw0_notA (hSA h)
        have hsep_ub : G.IsSeparatorIn V_H P' T (insert w0 S) := by
          rw [Graph.isSeparatorIn_iff_walk]
          refine ⟨Finset.insert_subset_iff.mpr ⟨hw0V, hS_min.1.1⟩, fun a ha b hb q hqV => ?_⟩
          rcases Finset.mem_insert.mp ha with rfl | haA
          · exact ⟨a, q.start_mem_support, Finset.mem_insert_self a S⟩
          · by_cases haS : a ∈ S
            · exact ⟨a, q.start_mem_support, Finset.mem_insert_of_mem haS⟩
            · have hhitS : ∀ {x y : ℕ} (r : G.adj.Walk x y), (∀ t ∈ r.support, t ∈ V_H) →
                  x ∈ A → y ∉ A \ S → ∃ s ∈ r.support, s ∈ S := by
                intro x y r
                induction r with
                | @nil x0 =>
                  intro _ hx hy
                  by_contra hnone; push Not at hnone
                  exact hy (Finset.mem_sdiff.mpr ⟨hx, hnone x0 (by simp)⟩)
                | @cons x0 x1 y0 h01 rest ihr =>
                  intro hrV hx0 hy0
                  by_cases hx0S : x0 ∈ S
                  · exact ⟨x0, List.mem_cons_self .., hx0S⟩
                  · have hx1A : x1 ∈ A := by
                      by_contra hx1_notA
                      exact hnoEdge x0 (Finset.mem_sdiff.mpr ⟨hx0, hx0S⟩) x1
                        (Finset.mem_sdiff.mpr ⟨hrV x1 (List.mem_cons_of_mem _ rest.start_mem_support), hx1_notA⟩) h01
                    obtain ⟨s, hs, hsS⟩ := ihr (fun t ht => hrV t (List.mem_cons_of_mem _ ht)) hx1A hy0
                    exact ⟨s, List.mem_cons_of_mem _ hs, hsS⟩
              have hb_notAS : b ∉ A \ S := fun h =>
                (Finset.mem_sdiff.mp h).2 (hTA b hb (Finset.mem_sdiff.mp h).1)
              obtain ⟨s, hs, hsS⟩ := hhitS q hqV haA hb_notAS
              exact ⟨s, hs, Finset.mem_insert_of_mem hsS⟩
        have hsep_lb : ∀ S', G.IsSeparatorIn V_H P' T S' → i' + 1 ≤ S'.card := by
          intro S' hS'
          have hS'_P : G.IsSeparatorIn V_H P T S' :=
            ⟨hS'.1, fun a ha b hb q hqp hqV => hS'.2 a (Finset.mem_insert_of_mem (hPA ha)) b hb q hqp hqV⟩
          have hge := hS_min.2 S' hS'_P
          by_contra hlt
          have heq : S'.card = i' := by omega
          have hS'_min : G.IsMinSeparatorIn V_H P T S' := ⟨hS'_P, fun S'' hS'' => by
            have := hS_min.2 S'' hS''; omega⟩
          -- `P' ⊆ maxSourceSide G V_H T S'` directly from `maxSourceSide_props hP'_sub hS'`!
          have hP'_sub_A' : P' ⊆ maxSourceSide G V_H T S' := (maxSourceSide_props hP'_sub hS').1
          have := hS_max S' hS'_min
          have hgt : A.card < P'.card := by rw [Finset.card_insert_of_notMem hw0_notA]; omega
          have hle := Finset.card_le_card hP'_sub_A'
          dsimp only [A] at hgt
          omega
        have hmin' : G.IsMinSeparatorIn V_H P' T (insert w0 S) :=
          ⟨hsep_ub, fun S' hS' => by rw [Finset.card_insert_of_notMem hw0_notS, hS_card]; exact hsep_lb S' hS'⟩
        obtain ⟨S_new, hSn_min, hSn_card, hSn_max⟩ :=
          hpick_max P' (i' + 1) hP'_sub ⟨insert w0 S, hmin', by rw [Finset.card_insert_of_notMem hw0_notS, hS_card]⟩
        exact ⟨P', S_new, Finset.mem_insert_of_mem (hPA hzP), hP'_sub, hP'_conn, hSn_min, hSn_card, hSn_max⟩
  -- Instantiate at `i = k` and apply `Graph.menger_in` on `G[(V_H \ A) ∪ S]`!
  obtain ⟨P, S, hzP, hP_sub, hP_conn, hS_min, hS_card, _⟩ := hstep k hk1 le_rfl
  let A := maxSourceSide G V_H T S
  obtain ⟨hPA, hSA, hAV, hTA, hnoEdge⟩ := maxSourceSide_props hP_sub hS_min.1
  have hA_conn : (G.adj.induce (A : Set ℕ)).Connected := maxSourceSide_connected hP_sub hconn hP_conn hS_min
  have hflow : G.HasDisjointPathsIn ((V_H \ A) ∪ S) S T k := by
    rw [Graph.menger_in]
    intro S' hS'
    -- Show `S'` is also a `(P, T)`-separator in `G[V_H]`!
    have hS'_sub : S' ⊆ V_H := hS'.1.trans (Finset.union_subset Finset.sdiff_subset hS_min.1.1)
    have hS'_P : G.IsSeparatorIn V_H P T S' := by
      rw [Graph.isSeparatorIn_iff_walk]
      refine ⟨hS'_sub, fun a ha b hb w hwV => ?_⟩
      -- Walk along `w` to its LAST vertex in `A`! Every vertex after it is in `V_H \ A`, and that last vertex must be in `S`!
      have hex_suf : ∀ n, ∀ {x y : ℕ} (q : G.adj.Walk x y), q.length = n → (∀ t ∈ q.support, t ∈ V_H) →
          x ∈ A → y ∈ T → ∃ s ∈ S, ∃ r : G.adj.Walk s y,
            (∀ t ∈ r.support, t ∈ q.support) ∧ ∀ t ∈ r.support, t ∈ (V_H \ A) ∪ S := by
        intro n
        induction n using Nat.strong_induction_on with
        | ind n ihn =>
          intro x y q hlen hqV hx hy
          cases q with
          | nil =>
            have hxS := hTA x hy hx
            exact ⟨x, hxS, .nil, fun _ h => h, fun t ht => by
              simp only [SimpleGraph.Walk.support_nil, List.mem_singleton] at ht; subst ht; exact Finset.mem_union_right _ hxS⟩
          | @cons _ x1 _ h01 rest =>
            by_cases hx1A : x1 ∈ A
            · obtain ⟨s, hsS, r, hr_sub, hr_in⟩ := ihn rest.length (by simp [← hlen]) rest rfl
                (fun t ht => hqV t (List.mem_cons_of_mem _ ht)) hx1A hy
              exact ⟨s, hsS, r, fun t ht => List.mem_cons_of_mem _ (hr_sub t ht), hr_in⟩
            · have hxS : x ∈ S := by
                by_contra hnot
                exact hnoEdge x (Finset.mem_sdiff.mpr ⟨hx, hnot⟩) x1
                  (Finset.mem_sdiff.mpr ⟨hqV x1 (List.mem_cons_of_mem _ rest.start_mem_support), hx1A⟩) h01
              by_cases hre : ∃ u ∈ rest.support, u ∈ A
              · obtain ⟨u, hu_supp, huA⟩ := hre
                let rest' := rest.dropUntil u hu_supp
                have hlen_lt : rest'.length < n := by
                  have hle : rest'.length ≤ rest.length := by
                    have hspec := congrArg SimpleGraph.Walk.length (rest.take_spec hu_supp)
                    rw [SimpleGraph.Walk.length_append] at hspec; dsimp only [rest']; omega
                  simp only [SimpleGraph.Walk.length_cons] at hlen; omega
                obtain ⟨s, hsS, r, hr_sub, hr_in⟩ := ihn rest'.length hlen_lt rest' rfl
                  (fun t ht => hqV t (List.mem_cons_of_mem _ (rest.support_dropUntil_subset_support hu_supp ht))) huA hy
                exact ⟨s, hsS, r, fun t ht => List.mem_cons_of_mem _ (rest.support_dropUntil_subset_support hu_supp (hr_sub t ht)), hr_in⟩
              · push Not at hre
                refine ⟨x, hxS, .cons h01 rest, fun _ h => h, fun t ht => ?_⟩
                rcases List.mem_cons.mp ht with rfl | ht'
                · exact Finset.mem_union_right _ hxS
                · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hqV t (List.mem_cons_of_mem _ ht'), hre t ht'⟩)
      obtain ⟨s, hsS, r, hr_sub, hr_in⟩ := hex_suf w.length w rfl hwV (hPA ha) hb
      obtain ⟨x, hx_supp, hxS'⟩ := (Graph.isSeparatorIn_iff_walk.mp hS').2 s hsS b hb r hr_in
      exact ⟨x, hr_sub x hx_supp, hxS'⟩
    have := hS_min.2 S' hS'_P
    omega
  exact ⟨A, S, hPA hzP, hSA, hAV, hS_card, hA_conn, hTA, hnoEdge, hflow⟩

/-- **Attachment edges and disjoint red-ended tails outside `A`** (Lemma 10.8):
Given `A, S` from `largestMinSourceSide` with `S.card = k`, `Disjoint S T`, and
`G.HasDisjointPathsIn ((V_H \ A) ∪ S) S T k`, extracts `k` pairwise vertex-disjoint `Path`s
`tails : Fin k → Path` in `G[V_H \ A]` ending at distinct vertices of `T`, together with `k`
original attachment edges `attach : Fin k → ℕ` in `G` joining distinct vertices of `S ⊆ A` to
`(tails j).first`. -/
public theorem largestMinSourceSide_tails {G : Graph} {V_H T A S : Finset ℕ} {k : ℕ}
    (hS_card : S.card = k) (hST_disj : Disjoint S T)
    (hflow : G.HasDisjointPathsIn ((V_H \ A) ∪ S) S T k) :
    ∃ (tails : Fin k → Path) (attach : Fin k → ℕ) (attSrc : Fin k → ℕ),
      (∀ j : Fin k, (tails j).IsPathIn G (V_H \ A : Set ℕ) {e | e < G.m}) ∧
      (∀ j : Fin k, (tails j).last ∈ T) ∧
      (∀ j₁ j₂ : Fin k, j₁ ≠ j₂ →
        Disjoint {v | v ∈ (tails j₁).verts} {v | v ∈ (tails j₂).verts}) ∧
      (∀ j : Fin k, attSrc j ∈ S) ∧
      Function.Injective attSrc ∧
      (∀ j : Fin k, ∃ h : attach j < G.m, Joins (G.edge ⟨attach j, h⟩) (attSrc j) (tails j).first) := by
  classical
  obtain ⟨P, hP_V, hP_disj⟩ := hflow
  -- Every `P j` starts at `s_j := (P j).start ∈ S`; since the `k` paths are pairwise disjoint and `S.card = k`,
  -- NO vertex of `(P j).walk` OTHER than `s_j` can lie in `S`!
  have hstart_inj : Function.Injective (fun j : Fin k => (P j).start) := fun j₁ j₂ heq => by
    by_contra hne
    have hmem : (P j₁).start ∈ (P j₂).walk.support := by
      have h1 : (P j₁).start = (P j₂).start := heq
      rw [h1]; exact (P j₂).walk.start_mem_support
    exact hP_disj j₁ j₂ hne (P j₁).start (P j₁).walk.start_mem_support hmem
  have hS_surj : ∀ s ∈ S, ∃ j : Fin k, (P j).start = s := by
    let f : Fin k → S := fun j => ⟨(P j).start, (P j).start_mem⟩
    have hf_inj : Function.Injective f := fun a b h => hstart_inj (congrArg Subtype.val h)
    have hf_card : Fintype.card (Fin k) = Fintype.card S := by simp [hS_card]
    have hf_surj : Function.Surjective f := (Finite.injective_iff_surjective_of_equiv (Fintype.equivOfCardEq hf_card)).mp hf_inj
    intro s hs
    obtain ⟨j, hj⟩ := hf_surj ⟨s, hs⟩
    exact ⟨j, congrArg Subtype.val hj⟩
  -- For each `j`, `(P j).walk` is non-nil (since `start ∈ S`, `finish ∈ T`, `Disjoint S T`), so `(P j).walk = .cons hab rest`!
  have hbuild : ∀ j : Fin k, ∃ (tl : Path) (e : ℕ),
      tl.IsPathIn G (V_H \ A : Set ℕ) {e | e < G.m} ∧
      tl.last = (P j).finish ∧
      (∀ v ∈ tl.verts, v ∈ (P j).walk.support) ∧
      ∃ h : e < G.m, Joins (G.edge ⟨e, h⟩) (P j).start tl.first := by
    intro j
    have hstep_aux : ∀ {st fn : ℕ} (w : G.adj.Walk st fn),
        st = (P j).start → fn = (P j).finish → w.IsPath →
        (∀ v ∈ w.support, v ∈ (V_H \ A) ∪ S) →
        (∀ v ∈ w.support, v ∈ (P j).walk.support) →
        ∃ (tl : Path) (e : ℕ),
          tl.IsPathIn G (V_H \ A : Set ℕ) {e | e < G.m} ∧
          tl.last = fn ∧
          (∀ v ∈ tl.verts, v ∈ (P j).walk.support) ∧
          ∃ h : e < G.m, Joins (G.edge ⟨e, h⟩) st tl.first := by
      intro st fn w hst hfn hwp hwV hw_sub
      cases w with
      | nil =>
        exact (Finset.disjoint_left.mp hST_disj (hst ▸ (P j).start_mem) (hfn ▸ (P j).finish_mem)).elim
      | @cons a b c hab rest =>
        have hrest_p : rest.IsPath := hwp.of_cons
        have hrest_notS : ∀ v ∈ rest.support, v ∉ S := fun v hv hvS => by
          obtain ⟨j', hj'⟩ := hS_surj v hvS
          by_cases hjj : j' = j
          · subst hjj
            have hnd := hwp.support_nodup
            simp only [SimpleGraph.Walk.support_cons, List.nodup_cons] at hnd
            exact hnd.1 (by rw [hst, hj']; exact hv)
          · exact hP_disj j' j hjj v (hj' ▸ (P j').walk.start_mem_support) (hw_sub v (List.mem_cons_of_mem _ hv))
        have hrest_V : ∀ v ∈ rest.support, v ∈ (V_H \ A : Set ℕ) := fun v hv => by
          have hmem := hwV v (List.mem_cons_of_mem _ hv)
          rcases Finset.mem_union.mp hmem with h1 | h2
          · simpa using h1
          · exact (hrest_notS v hv h2).elim
        obtain ⟨tl, htl_p, htl_v, htl_first, htl_last⟩ := walk_to_path rest hrest_p hrest_V
        obtain ⟨_, ep, hep_mem, hJ⟩ := hab
        obtain ⟨idx, hidx, hidx_eq⟩ := List.mem_iff_getElem.mp hep_mem
        refine ⟨tl, idx, htl_p, htl_last, fun v hv => hw_sub v (List.mem_cons_of_mem _ (htl_v ▸ hv)), hidx, ?_⟩
        rw [htl_first]
        have he_eq : G.edge ⟨idx, hidx⟩ = ep := hidx_eq
        simpa [he_eq] using hJ
    exact hstep_aux (P j).walk rfl rfl (P j).isPath (hP_V j) (fun _ h => h)
  choose tails attach htl_p htl_last htl_sub hatt using hbuild
  refine ⟨tails, attach, fun j => (P j).start, htl_p, fun j => (htl_last j).symm ▸ (P j).finish_mem,
    fun j₁ j₂ hne => Set.disjoint_left.mpr fun v hv1 hv2 =>
      hP_disj j₁ j₂ hne v (htl_sub j₁ v hv1) (htl_sub j₂ v hv2),
    fun j => (P j).start_mem, hstart_inj, hatt⟩

end LargestMinSourceSide

end MinorDecomp
