module

public import MinorDecomp.Dyn.RefineSteps
import MinorDecomp.Wram.FastArithHook

/-!
# Weighted Trees, Interface Bounds, and the Potential (`[Dyn2023, §5.1–§5.3]`)

This file gives tools for the potential analysis of the refinement procedure of Korhonen,
Majewski, Nadara, Pilipczuk, and Sokołowski (`[Dyn2023, §5]`):

1. **Section 1 — Weighted binary trees (`LTree`, for Lemma 5.13, `lem:green-trees`):**
   binary trees `LTree α` with leaves labelled in `α`, their leaf-weighted heights (`lheight`,
   `sumLHeight`), their unweighted heights and sizes, `ceilLog2`, and the arithmetic bounds that
   the trees of Lemma 5.13 need.
2. **Section 2 — Tools for Lemma 5.14 and Corollary 5.15:**
   the subset-counting bound `card_powerset_filter_le`, the fact that every collected component
   lies in the component of one appendix (`collectedComp_subset_appendix_component`), and the
   bound `collWeight_le` on the size of an interface.
3. **Section 3 — Potential `Φ_ℓ` and `BTree`s:**
   `gFun ℓ x := (53 * (ℓ + 4)) ^ x`, `tdPotential ℓ D = ∑ t, gFun ℓ |bag(t)| * height(t)`,
   Claim 5.27 (`claim_5_27`), `BTree.potential`, and the conversion `rootedTDToBTree` of a binary
   rooted tree decomposition into a `BTree`, with its bags and heights (`rootedTDToBTree_props`).
-/

@[expose] public section

namespace MinorDecomp.Dyn

open Classical
open RootedTD

/-! ## Section 1: Weighted Binary Trees (`LTree`) and Lemma 5.13 (`lem:green-trees`) -/

section Lemma5_13

/-- Binary tree whose leaves carry elements of `α` (used to organize collected components sharing
an interface `B` in `[Dyn2023, Lemma 5.13]`). -/
inductive LTree (α : Type*) : Type _
  | leaf (a : α) : LTree α
  | unary (c : LTree α) : LTree α
  | binary (l r : LTree α) : LTree α

namespace LTree

variable {α : Type*}

/-- Leaf-weighted height `lheight_w(T)` at the root: leaves have `lheight = w a`, internal nodes
take `1 + max` of children. -/
def lheight (w : α → ℕ) : LTree α → ℕ
  | leaf a => w a
  | unary c => c.lheight w + 1
  | binary l r => max (l.lheight w) (r.lheight w) + 1

/-- Sum of `lheight_w(v)` over all nodes `v` of `T` (including leaves). -/
def sumLHeight (w : α → ℕ) : LTree α → ℕ
  | leaf a => w a
  | unary c => (c.lheight w + 1) + c.sumLHeight w
  | binary l r => (max (l.lheight w) (r.lheight w) + 1) + l.sumLHeight w + r.sumLHeight w

/-- Unweighted height (maximum number of nodes on a root-to-leaf path). -/
def depthHeight : LTree α → ℕ
  | leaf _ => 1
  | unary c => c.depthHeight + 1
  | binary l r => max l.depthHeight r.depthHeight + 1

/-- Number of nodes in `T`. -/
def size : LTree α → ℕ
  | leaf _ => 1
  | unary c => c.size + 1
  | binary l r => l.size + r.size + 1

/-- Sum of `(depthHeight(v) - 1)` over all nodes `v` of `T`. -/
def sumDHM1 : LTree α → ℕ
  | leaf _ => 0
  | unary c => c.depthHeight + c.sumDHM1
  | binary l r => max l.depthHeight r.depthHeight + l.sumDHM1 + r.sumDHM1

/-- List of leaf labels in left-to-right order. -/
def leaves : LTree α → List α
  | leaf a => [a]
  | unary c => c.leaves
  | binary l r => l.leaves ++ r.leaves

lemma lheight_le_max_add_depthHeight (w : α → ℕ) {M : ℕ} :
    ∀ t : LTree α, (∀ a ∈ t.leaves, w a ≤ M) → t.lheight w + 1 ≤ M + t.depthHeight
  | leaf a, h => by simp [lheight, depthHeight]; exact h a (by simp [leaves])
  | unary c, h => by
      have ih := lheight_le_max_add_depthHeight w c h
      simp only [lheight, depthHeight]; omega
  | binary l r, h => by
      have ihl := lheight_le_max_add_depthHeight w l (fun a ha => h a (by simp [leaves, ha]))
      have ihr := lheight_le_max_add_depthHeight w r (fun a ha => h a (by simp [leaves, ha]))
      simp only [lheight, depthHeight]; omega

lemma sumLHeight_le_size_mul_add_sumDHM1 (w : α → ℕ) {M : ℕ} :
    ∀ t : LTree α, (∀ a ∈ t.leaves, w a ≤ M) → t.sumLHeight w ≤ t.size * M + t.sumDHM1
  | leaf a, h => by
      simp only [sumLHeight, size, sumDHM1, one_mul, add_zero]
      exact h a (by simp [leaves])
  | unary c, h => by
      have ih := sumLHeight_le_size_mul_add_sumDHM1 w c h
      have hl := lheight_le_max_add_depthHeight w c h
      simp only [sumLHeight, size, sumDHM1, Nat.add_mul, one_mul]
      omega
  | binary l r, h => by
      have ihl := sumLHeight_le_size_mul_add_sumDHM1 w l (fun a ha => h a (by simp [leaves, ha]))
      have ihr := sumLHeight_le_size_mul_add_sumDHM1 w r (fun a ha => h a (by simp [leaves, ha]))
      have hll := lheight_le_max_add_depthHeight w l (fun a ha => h a (by simp [leaves, ha]))
      have hlr := lheight_le_max_add_depthHeight w r (fun a ha => h a (by simp [leaves, ha]))
      simp only [sumLHeight, size, sumDHM1, Nat.add_mul, one_mul]
      omega

/-- Helper: `ceilLog2 Q := if Q ≤ 1 then 0 else Nat.log 2 (Q - 1) + 1`. -/
def ceilLog2 (Q : ℕ) : ℕ :=
  if Q ≤ 1 then 0 else Nat.log 2 (Q - 1) + 1

lemma le_two_pow_ceilLog2 (Q : ℕ) (hQ : 1 ≤ Q) : Q ≤ 2 ^ ceilLog2 Q := by
  unfold ceilLog2
  split_ifs with h1
  · omega
  · have hlt := Nat.lt_pow_succ_log_self (by decide : 1 < 2) (Q - 1)
    omega

lemma two_pow_ceilLog2_pred_lt (Q : ℕ) (hQ : 2 ≤ Q) : 2 ^ (ceilLog2 Q - 1) < Q := by
  unfold ceilLog2
  have hnot : ¬ Q ≤ 1 := by omega
  simp only [hnot, ↓reduceIte, Nat.add_sub_cancel]
  have hle := Nat.pow_log_le_self 2 (by omega : Q - 1 ≠ 0)
  omega

lemma ceilLog2_le_log_add_one (Q : ℕ) : ceilLog2 Q ≤ Nat.log 2 Q + 1 := by
  unfold ceilLog2
  split_ifs with h1
  · omega
  · have := Nat.log_mono_right (b := 2) (by omega : Q - 1 ≤ Q); omega

/-- Geometric floor-sum bound: `∑_{i=0}^{k} (Q / 2^i) + Q / 2^k ≤ 2 * Q`. -/
lemma sum_div_two_pow_le (Q k : ℕ) :
    (∑ i ∈ Finset.range (k + 1), Q / 2 ^ i) + Q / 2 ^ k ≤ 2 * Q := by
  induction k with
  | zero => simp; omega
  | succ k ih =>
    rw [Finset.sum_range_succ]
    have hdiv : 2 * (Q / 2 ^ (k + 1)) ≤ Q / 2 ^ k := by
      have h1 : Q / 2 ^ (k + 1) = (Q / 2 ^ k) / 2 := by
        rw [Nat.pow_succ, Nat.div_div_eq_div_mul]
      omega
    omega

end LTree

end Lemma5_13

/-! ## Section 2: Tools for Lemma 5.14 and Corollary 5.15 -/

section Lemma5_14_And_Cor5_15

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Elementary subset-counting bound: the number of subsets of `S` of size at most `r` is at most
`(S.card + 1) ^ r`. -/
lemma card_powerset_filter_le (S : Finset ℕ) (r : ℕ) :
    (S.powerset.filter fun B => B.card ≤ r).card ≤ (S.card + 1) ^ r := by
  have hsub : S.powerset.filter (fun B => B.card ≤ r) ⊆
      (Finset.range (r + 1)).biUnion (fun i => S.powersetCard i) := by
    intro B hB
    obtain ⟨hBsub, hBcard⟩ := Finset.mem_filter.mp hB
    exact Finset.mem_biUnion.mpr ⟨B.card, Finset.mem_range.mpr (by omega),
      Finset.mem_powersetCard.mpr ⟨Finset.mem_powerset.mp hBsub, rfl⟩⟩
  have hcard1 : (S.powerset.filter fun B => B.card ≤ r).card ≤
      ∑ i ∈ Finset.range (r + 1), Nat.choose S.card i := by
    calc (S.powerset.filter fun B => B.card ≤ r).card
        ≤ ((Finset.range (r + 1)).biUnion (fun i => S.powersetCard i)).card := Finset.card_le_card hsub
      _ ≤ ∑ i ∈ Finset.range (r + 1), (S.powersetCard i).card := Finset.card_biUnion_le
      _ = ∑ i ∈ Finset.range (r + 1), Nat.choose S.card i :=
          Finset.sum_congr rfl fun i _ => Finset.card_powersetCard i S
  have hchoose_le_pow : ∀ n i : ℕ, Nat.choose n i ≤ n ^ i := by
    intro n i
    induction i generalizing n with
    | zero => simp
    | succ i ih =>
      cases n with
      | zero => simp
      | succ n' =>
        calc Nat.choose (n' + 1) (i + 1)
            ≤ (n' + 1) * Nat.choose n' i := by
              have hmul := Nat.add_one_mul_choose_eq n' i
              -- `(n' + 1) * choose n' i = choose (n' + 1) (i + 1) * (i + 1)`
              have h1 : Nat.choose (n' + 1) (i + 1) * 1 ≤ Nat.choose (n' + 1) (i + 1) * (i + 1) :=
                Nat.mul_le_mul_left _ (by omega)
              rw [mul_one, ← hmul] at h1; exact h1
          _ ≤ (n' + 1) * n' ^ i := Nat.mul_le_mul_left _ (ih n')
          _ ≤ (n' + 1) * (n' + 1) ^ i := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) i)
          _ = (n' + 1) ^ (i + 1) := by rw [Nat.pow_succ, Nat.mul_comm]
  have hsum_le : ∀ n r : ℕ, ∑ i ∈ Finset.range (r + 1), Nat.choose n i ≤ (n + 1) ^ r := by
    intro n r
    induction r with
    | zero => simp
    | succ r ih =>
      rw [Finset.sum_range_succ, Nat.pow_succ, Nat.mul_add, Nat.mul_one]
      have h1 : Nat.choose n (r + 1) ≤ n ^ (r + 1) := hchoose_le_pow n (r + 1)
      have h2 : n ^ (r + 1) ≤ (n + 1) ^ r * n := by
        rw [Nat.pow_succ]
        exact Nat.mul_le_mul_right n (Nat.pow_le_pow_left (by omega) r)
      omega
  exact le_trans hcard1 (hsum_le S.card r)

/-- Every collected component `C` has its home bag strictly outside `Tpref` and lies entirely inside
`D.component a` for the unique appendix `a ∈ App(Tpref)` above `homeBag C`. -/
lemma collectedComp_subset_appendix_component {G : SimpleGraph ℕ} {VG : Finset ℕ} {D : RootedTD V}
    (hD : D.IsRootedTD G VG) {Tpref : Finset V} (hpref : D.tree.IsPrefix Tpref) (hne : Tpref.Nonempty)
    {k c : ℕ} {ω : ℕ → ℤ} {X C : Finset ℕ} (hmin : IsWeightMinimal G VG D Tpref k c ω X)
    (hcol : IsCollectedComp G VG D Tpref X C) :
    ∃ a ∈ D.tree.appendices Tpref,
      D.tree.Ancestor a (homeBag G VG D Tpref X C) ∧ C ⊆ D.component a := by
  have hprops := compNodes_subtree_props hD hpref hne hmin hcol
  have hr_not_pref : homeBag G VG D Tpref X C ∉ Tpref := hprops.2.2.2 _ hprops.1
  -- Climb from `homeBag C` to its unique appendix ancestor `a ∈ App(Tpref)`.
  have hex_app : ∃ a ∈ D.tree.appendices Tpref, D.tree.Ancestor a (homeBag G VG D Tpref X C) := by
    suffices h : ∀ d : ℕ, ∀ x : V, D.tree.depth x ≤ d → x ∉ Tpref →
        ∃ a ∈ D.tree.appendices Tpref, D.tree.Ancestor a x from
      h (D.tree.depth (homeBag G VG D Tpref X C)) (homeBag G VG D Tpref X C) le_rfl hr_not_pref
    intro d; induction d with
    | zero =>
      intro x hx hnot
      have hxr := (D.tree.depth_eq_zero_iff).mp (Nat.le_zero.mp hx)
      exact absurd (hxr ▸ D.tree.root_mem_of_isPrefix_nonempty hpref hne) hnot
    | succ d ih =>
      intro x hx hnot
      cases hpx : D.tree.parent x with
      | none =>
        exact absurd (D.tree.parent_eq_none_iff.mp hpx ▸ D.tree.root_mem_of_isPrefix_nonempty hpref hne) hnot
      | some p =>
        by_cases hp : p ∈ Tpref
        · exact ⟨x, (D.tree.mem_appendices_iff).mpr ⟨hnot, p, hp, hpx⟩, D.tree.ancestor_refl x⟩
        · have hdp := D.tree.depth_eq_succ_of_parent hpx
          obtain ⟨a, ha, hap⟩ := ih p (by omega) hp
          exact ⟨a, ha, D.tree.ancestor_trans hap (D.tree.ancestor_of_parent hpx)⟩
  obtain ⟨a, ha_app, ha_anc⟩ := hex_app
  refine ⟨a, ha_app, ha_anc, fun v hvC => ?_⟩
  have hC_sdiff := hcol.subset_vg_sdiff_X hD hpref hne hmin
  have hvVG : v ∈ VG := (Finset.mem_sdiff.mp (hC_sdiff hvC)).1
  have hv_nX : v ∉ X := (Finset.mem_sdiff.mp (hC_sdiff hvC)).2
  -- Show `v ∈ D.bags (D.tree.subtree a)` and `v ∉ D.adhesion a`!
  have hv_nadh : v ∉ D.adhesion a := fun hv_adh => by
    obtain ⟨_, p, hp_pref, hpa⟩ := (D.tree.mem_appendices_iff).mp ha_app
    exact hv_nX (hmin.1.1 ((D.mem_bags_iff).mpr ⟨p, hp_pref, D.adhesion_subset_parent_bag hpa hv_adh⟩))
  -- Any bag `t` containing `v ∈ C` is in `compNodes C`, hence a descendant of `homeBag C`, hence of `a`!
  obtain ⟨t, hvt⟩ := hD.2.1 v hvVG
  have ht_anc : D.tree.Ancestor (homeBag G VG D Tpref X C) t := by
    by_cases hunb : IsUnblocked G VG D Tpref X C
    · by_cases htF : t ∈ exploration G VG D Tpref X
      · have ht_in : t ∈ compNodes G VG D Tpref X C := by
          dsimp only [compNodes]; simp only [hunb, ↓reduceIte]
          exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨htF, v, Finset.mem_inter.mpr ⟨hvC, hvt⟩⟩)
        exact hprops.2.1 t ht_in
      · rw [mem_exploration_iff] at htF; push Not at htF
        obtain ⟨b, hbt, hblk⟩ := htF
        have hbB : b ∈ blockages G VG D Tpref X := mem_blockages_iff.mpr hblk
        have hb_meets : (C ∩ D.bag b).Nonempty := by
          by_cases hvb : v ∈ D.bag b
          · exact ⟨v, Finset.mem_inter.mpr ⟨hvC, hvb⟩⟩
          · have hv_cmp_b : v ∈ D.component b :=
              (D.mem_component_iff).mpr ⟨⟨t, hbt, hvt⟩, fun h => hvb (D.adhesion_subset_bag b h)⟩
            obtain ⟨C₀, hC₀, hC₀sub, hC₀expl, _⟩ := lemma_4_16_unblocked hD hpref hne hmin hcol hunb
            obtain ⟨u₀, hu₀C, hu₀E⟩ := hunb
            have hu₀_ncmp : u₀ ∉ D.component b := fun h =>
              (not_mem_exploredVertices_iff hD hpref hne X (hD.1 t hvt |> fun _ => (Finset.mem_sdiff.mp (hC_sdiff hu₀C)).1)).mpr
                ⟨b, hbB, h⟩ hu₀E
            -- Actually `C` is a union of connected components of `G - X`; take the path in `C`?
            -- Even simpler: `ξ(v) = Sum.inr b` lies in `K` (the `H - X` component of `C`), while `Sum.inl u₀ ∈ K`!
            -- Since `K` is connected in `H[K]`, `Sum.inr b` has a neighbor `Sum.inl z ∈ K` with `z ∈ D.adhesion b ⊆ D.bag b` and `z ∈ C`!
            rcases hcol with ⟨_, K, _, _, hKconn, _, hKpre⟩
            have hbK : Sum.inr b ∈ K := by
              have := ((hKpre v).mp hvC).2; rwa [compression_of_mem_component hD hpref hne hbB hv_cmp_b] at this
            have hu₀K : Sum.inl u₀ ∈ K := by
              have := ((hKpre u₀).mp hu₀C).2; rwa [compression_of_explored hu₀E] at this
            obtain ⟨q⟩ := hKconn.preconnected ⟨Sum.inr b, hbK⟩ ⟨Sum.inl u₀, hu₀K⟩
            cases q with
            | @cons _ w _ hbw _ =>
              cases hw : w.1 with
              | inr b' => exfalso; exact (by rw [← hw]; exact hbw : (explorationGraph G VG D Tpref X).Adj (Sum.inr b) (Sum.inr b'))
              | inl z =>
                have hadj : (explorationGraph G VG D Tpref X).Adj (Sum.inr b) (Sum.inl z) := by rw [← hw]; exact hbw
                have hz_adh : z ∈ D.adhesion b := hadj.2
                have hzE : z ∈ exploredVertices G VG D Tpref X := adhesion_subset_exploredVertices hpref hne X hbB hz_adh
                have hzC : z ∈ C := (hKpre z).mpr ⟨hD.1 b (D.adhesion_subset_bag b hz_adh),
                  by rw [compression_of_explored hzE]; exact hw ▸ w.2⟩
                exact ⟨z, Finset.mem_inter.mpr ⟨hzC, D.adhesion_subset_bag b hz_adh⟩⟩
        have ht_in : t ∈ compNodes G VG D Tpref X C := by
          dsimp only [compNodes]; simp only [hunb, ↓reduceIte]
          apply Finset.mem_union_right
          refine Finset.mem_biUnion.mpr ⟨b, ?_, (D.tree.mem_subtree_iff).mpr hbt⟩
          dsimp only [assocBlockages]; simp only [hunb, ↓reduceIte]
          exact Finset.mem_filter.mpr ⟨hbB, hb_meets⟩
        exact hprops.2.1 t ht_in
    · have hblk_col : IsBlocked G VG D Tpref X C := fun w hw hwE => hunb ⟨w, hw, hwE⟩
      obtain ⟨r, ⟨hrB, hall_ξ, hC_sub_cmp, _⟩, _⟩ := lemma_4_16_blocked hD hpref hne hmin hcol hblk_col
      have hr_eq := homeBag_eq_of_isHomeBag hD hpref hne hmin hcol (Or.inr ⟨hblk_col, hrB, hall_ξ⟩)
      rw [hr_eq]; exact D.ancestor_of_mem_component hD (hC_sub_cmp hvC) hvt
  exact (D.mem_component_iff).mpr ⟨⟨t, D.tree.ancestor_trans ha_anc ht_anc, hvt⟩, hv_nadh⟩

/-- Size bound on `collInterface C`: every interface is a clique in `torso G VG X` of treewidth
`≤ 2 * k + 1`, so `collWeight C ≤ 2 * k + 2`. -/
lemma collWeight_le {G : SimpleGraph ℕ} {VG : Finset ℕ} {D : RootedTD V}
    (hD : D.IsRootedTD G VG) {Tpref : Finset V} (hpref : D.tree.IsPrefix Tpref) (hne : Tpref.Nonempty)
    {k c : ℕ} {ω : ℕ → ℤ} {X C : Finset ℕ} (hmin : IsWeightMinimal G VG D Tpref k c ω X)
    (hcol : IsCollectedComp G VG D Tpref X C) :
    collWeight G VG D Tpref X C ≤ 2 * k + 2 := by
  obtain ⟨m, DT, hDT, hWT⟩ := hmin.1.2.2
  obtain ⟨t, ht⟩ := exists_bag_superset_of_clique hDT
    (collInterface_subset_X hD hpref hne hmin hcol)
    (collInterface_clique_in_torso hD hpref hne hmin hcol)
  exact le_trans (Finset.card_le_card ht) (hWT t)

end Lemma5_14_And_Cor5_15

/-! ## Section 3: Potential `Φ_ℓ` and `BTree`s -/

section PotentialAndSteps4_5

/-- Weight function `g_ℓ(x) := (53 * (ℓ + 4)) ^ x` (`[Dyn2023, §5.1]`). -/
def gFun (ℓ x : ℕ) : ℕ := (53 * (ℓ + 4)) ^ x

lemma gFun_pos (ℓ x : ℕ) : 1 ≤ gFun ℓ x :=
  Nat.one_le_pow x (53 * (ℓ + 4)) (by omega)

lemma gFun_mono {ℓ x y : ℕ} (h : x ≤ y) : gFun ℓ x ≤ gFun ℓ y :=
  Nat.pow_le_pow_right (by omega) h

/-- **Claim 5.27 (`[Dyn2023]`, `clm:phi-bound4`):**
For `x ≥ 1`, `gFun ℓ x ≥ (53 * ℓ + 209) * gFun ℓ (x - 1) + 1`. -/
lemma claim_5_27 (ℓ x : ℕ) (hx : 1 ≤ x) :
    (53 * ℓ + 209) * gFun ℓ (x - 1) + 1 ≤ gFun ℓ x := by
  have h1 : gFun ℓ x = (53 * (ℓ + 4)) * gFun ℓ (x - 1) := by
    unfold gFun
    conv_lhs => rw [show x = (x - 1) + 1 by omega, Nat.pow_succ, Nat.mul_comm]
  have hpos := gFun_pos ℓ (x - 1)
  have h2 : 53 * (ℓ + 4) = (53 * ℓ + 209) + 3 := by omega
  have h3 : 1 ≤ 3 * gFun ℓ (x - 1) := by omega
  rw [h1, h2]
  conv_rhs => rw [Nat.add_mul]
  exact Nat.add_le_add_left h3 _

/-- Potential contribution of a single node `t` in a rooted TD `D`: `g_ℓ(|bag(t)|) * height_T(t)`. -/
noncomputable def nodePotential {V : Type*} [Fintype V] [DecidableEq V]
    (ℓ : ℕ) (D : RootedTD V) (t : V) : ℕ :=
  gFun ℓ (D.bag t).card * D.tree.height t

/-- Potential `Φ_ℓ(D, W) = ∑_{t ∈ W} g_ℓ(|bag(t)|) * height_T(t)`. -/
noncomputable def setPotential {V : Type*} [Fintype V] [DecidableEq V]
    (ℓ : ℕ) (D : RootedTD V) (W : Finset V) : ℕ :=
  ∑ t ∈ W, nodePotential ℓ D t

/-- Total potential `Φ_ℓ(D) = ∑_{t ∈ V(T)} g_ℓ(|bag(t)|) * height_T(t)` (`[Dyn2023, §5.1]`). -/
noncomputable def tdPotential {V : Type*} [Fintype V] [DecidableEq V]
    (ℓ : ℕ) (D : RootedTD V) : ℕ :=
  setPotential ℓ D Finset.univ

/-- Inductive potential of a `BTree`: equals `tdPotential ℓ t.toRootedTD`! -/
def BTree.potential (ℓ : ℕ) : BTree → ℕ
  | BTree.leaf B => gFun ℓ B.card * 1
  | BTree.unary B c => gFun ℓ B.card * (1 + c.height) + c.potential ℓ
  | BTree.binary B l r => gFun ℓ B.card * (1 + max l.height r.height) + l.potential ℓ + r.potential ℓ

/-- Exact node height in `t.toRootedTree` for shifted child indices. -/
lemma BTree.toRootedTree_height_eq : ∀ (t : BTree),
    t.toRootedTree.height ⟨0, t.size_pos⟩ = t.height ∧
    (∀ (ℓ : ℕ), tdPotential ℓ t.toRootedTD = t.potential ℓ) := by
  intro t
  induction t with
  | leaf B =>
    have hch0 : (BTree.leaf B).toRootedTree.children ⟨0, by simp [BTree.size]⟩ = ∅ := by
      ext v; simp only [RootedTree.mem_children_iff, Finset.notMem_empty, iff_false]
      dsimp only [BTree.toRootedTree, BTree.parentAt]; intro h; cases h
    have hh0 : (BTree.leaf B).toRootedTree.height ⟨0, by simp [BTree.size]⟩ = 1 :=
      (BTree.leaf B).toRootedTree.height_leaf hch0
    refine ⟨hh0, fun ℓ => ?_⟩
    unfold tdPotential setPotential nodePotential
    have huniv : (Finset.univ : Finset (Fin (BTree.leaf B).size)) = {⟨0, by simp [BTree.size]⟩} := by
      ext i; simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
      exact Fin.ext (Nat.lt_one_iff.mp i.2)
    rw [huniv, Finset.sum_singleton]; dsimp only [BTree.toRootedTD]; rw [BTree.bagAt_zero, hh0]; rfl
  | unary B c ih =>
    obtain ⟨ihh, ihp⟩ := ih
    let T := (BTree.unary B c).toRootedTree
    let emb : Fin c.size → Fin (BTree.unary B c).size := fun j =>
      ⟨j.1 + 1, by have := j.2; simp [BTree.size]; omega⟩
    have hch_emb : ∀ j : Fin c.size,
        T.children (emb j) = (c.toRootedTree.children j).image emb := by
      intro j; ext v; simp only [RootedTree.mem_children_iff, Finset.mem_image]
      constructor
      · intro hp
        dsimp only [T, BTree.toRootedTree, BTree.parentAt] at hp
        by_cases hv0 : v.1 = 0
        · simp [hv0] at hp
        · simp only [hv0, ↓reduceDIte] at hp
          cases hpc : c.parentAt ⟨v.1 - 1, by have := v.2; simp [BTree.size] at this; omega⟩ with
          | none => rw [hpc] at hp; have := congrArg Fin.val (Option.some.inj hp); dsimp only [emb] at this; omega
          | some q =>
            rw [hpc] at hp; have hqj : q = j := Fin.ext (by have := congrArg Fin.val (Option.some.inj hp); dsimp only [emb] at this; omega)
            exact ⟨⟨v.1 - 1, by have := v.2; simp [BTree.size] at this; omega⟩, hqj ▸ hpc, Fin.ext (by dsimp only [emb]; omega)⟩
      · rintro ⟨w, hw, rfl⟩
        dsimp only [T, BTree.toRootedTree, BTree.parentAt, emb]
        have h1 : w.1 + 1 ≠ 0 := by omega
        simp only [h1, ↓reduceDIte]
        have hweq : (⟨w.1 + 1 - 1, by have := w.2; omega⟩ : Fin c.size) = w := Fin.ext (by dsimp only; omega)
        change c.parentAt w = some j at hw
        rw [hweq, hw]
    have hheight_emb : ∀ j : Fin c.size, T.height (emb j) = c.toRootedTree.height j := by
      suffices h : ∀ n : ℕ, ∀ j : Fin c.size, c.toRootedTree.height j ≤ n → T.height (emb j) = c.toRootedTree.height j from
        fun j => h (c.toRootedTree.height j) j le_rfl
      intro n; induction n with
      | zero => intro j hj; have := c.toRootedTree.one_le_height j; omega
      | succ n ih' =>
        intro j hj
        by_cases hch : (c.toRootedTree.children j).Nonempty
        · have hch' : (T.children (emb j)).Nonempty := by rw [hch_emb]; exact hch.image emb
          rw [T.height_eq_succ_sup_children hch', c.toRootedTree.height_eq_succ_sup_children hch,
            hch_emb, Finset.sup_image]
          congr 1; apply Finset.sup_congr rfl; intro w hw
          have hhw : c.toRootedTree.height w ≤ n := by
            rw [c.toRootedTree.height_eq_succ_sup_children hch] at hj
            have := Finset.le_sup (f := c.toRootedTree.height) hw; omega
          exact ih' w hhw
        · rw [Finset.not_nonempty_iff_eq_empty] at hch
          have hch' : T.children (emb j) = ∅ := by rw [hch_emb, hch, Finset.image_empty]
          rw [T.height_leaf hch', c.toRootedTree.height_leaf hch]
    have hch0 : T.children ⟨0, by simp [BTree.size]⟩ = {emb ⟨0, c.size_pos⟩} := by
      ext v; simp only [RootedTree.mem_children_iff, Finset.mem_singleton]
      constructor
      · intro hp; dsimp only [T, BTree.toRootedTree, BTree.parentAt] at hp
        by_cases hv0 : v.1 = 0
        · simp [hv0] at hp
        · simp only [hv0, ↓reduceDIte] at hp
          cases hpc : c.parentAt ⟨v.1 - 1, by have := v.2; simp [BTree.size] at this; omega⟩ with
          | none =>
            have hv1 := (c.parentAt_eq_none_iff _).mp hpc
            exact Fin.ext (by dsimp only [emb] at *; omega)
          | some q => rw [hpc] at hp; have := congrArg Fin.val (Option.some.inj hp); dsimp only at this; omega
      · rintro rfl; dsimp only [T, BTree.toRootedTree, BTree.parentAt, emb]
        have h1 : (0 : ℕ) + 1 ≠ 0 := by omega
        simp only [h1, ↓reduceDIte]
        have h0 : (⟨0 + 1 - 1, c.size_pos⟩ : Fin c.size) = ⟨0, c.size_pos⟩ := Fin.ext rfl
        rw [h0, c.parentAt_zero]
    have hh0 : T.height ⟨0, by simp [BTree.size]⟩ = 1 + c.height := by
      rw [T.height_eq_succ_sup_children (by rw [hch0]; simp), hch0, Finset.sup_singleton, hheight_emb, ihh]
    refine ⟨hh0, fun ℓ => ?_⟩
    unfold tdPotential setPotential nodePotential
    let r0 : Fin (BTree.unary B c).size := ⟨0, by simp [BTree.size]⟩
    have huniv : (Finset.univ : Finset (Fin (BTree.unary B c).size)) =
        insert r0 (Finset.univ.image emb) := by
      ext i; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_image, true_and, true_iff]
      by_cases hi0 : i.1 = 0
      · exact Or.inl (Fin.ext hi0)
      · exact Or.inr ⟨⟨i.1 - 1, by have := i.2; simp [BTree.size] at this; omega⟩, Fin.ext (by dsimp only [emb]; omega)⟩
    have hr0_not : r0 ∉ (Finset.univ : Finset (Fin c.size)).image emb := by
      intro h; obtain ⟨j, _, hj⟩ := Finset.mem_image.mp h
      have := congrArg Fin.val hj; dsimp only [r0, emb] at this; omega
    have hemb_inj : Function.Injective emb := fun a b h => Fin.ext (by have := congrArg Fin.val h; dsimp only [emb] at this; omega)
    rw [huniv, Finset.sum_insert hr0_not, Finset.sum_image (fun a _ b _ h => hemb_inj h)]
    have hbag_emb : ∀ j : Fin c.size, (BTree.unary B c).bagAt (emb j) = c.bagAt j := fun j => by
      dsimp only [BTree.bagAt, emb]; have h1 : j.1 + 1 ≠ 0 := by omega
      rw [dif_neg h1]; congr 1
    have hsum_c : ∑ j : Fin c.size, gFun ℓ ((BTree.unary B c).toRootedTD.bag (emb j)).card *
        (BTree.unary B c).toRootedTD.tree.height (emb j) = tdPotential ℓ c.toRootedTD := by
      unfold tdPotential setPotential nodePotential
      exact Finset.sum_congr rfl fun j _ => by dsimp only [BTree.toRootedTD]; rw [hbag_emb, hheight_emb]
    rw [hsum_c, ihp ℓ]
    dsimp only [BTree.toRootedTD, BTree.potential]; rw [show (BTree.unary B c).bagAt r0 = B from BTree.bagAt_zero _, hh0]
  | binary B l r ihl ihr =>
    obtain ⟨ihlh, ihlp⟩ := ihl
    obtain ⟨ihrh, ihrp⟩ := ihr
    let T := (BTree.binary B l r).toRootedTree
    let embL : Fin l.size → Fin (BTree.binary B l r).size := fun j =>
      ⟨j.1 + 1, by have := j.2; simp [BTree.size]; omega⟩
    let embR : Fin r.size → Fin (BTree.binary B l r).size := fun j =>
      ⟨j.1 + 1 + l.size, by have := j.2; simp [BTree.size]; omega⟩
    have hch_L : ∀ j : Fin l.size, T.children (embL j) = (l.toRootedTree.children j).image embL := by
      intro j; ext v; simp only [RootedTree.mem_children_iff, Finset.mem_image]
      constructor
      · intro hp; dsimp only [T, BTree.toRootedTree, BTree.parentAt] at hp
        by_cases hv0 : v.1 = 0
        · simp [hv0] at hp
        · simp only [hv0, ↓reduceDIte] at hp
          by_cases hvl : v.1 - 1 < l.size
          · simp only [hvl, ↓reduceDIte] at hp
            cases hpl : l.parentAt ⟨v.1 - 1, hvl⟩ with
            | none => rw [hpl] at hp; have := congrArg Fin.val (Option.some.inj hp); dsimp only [embL] at this; omega
            | some q =>
              rw [hpl] at hp; have hqj : q = j := Fin.ext (by have := congrArg Fin.val (Option.some.inj hp); dsimp only [embL] at this; omega)
              exact ⟨⟨v.1 - 1, hvl⟩, hqj ▸ hpl, Fin.ext (by dsimp only [embL]; omega)⟩
          · simp only [hvl, ↓reduceDIte] at hp
            cases hpr : r.parentAt ⟨v.1 - 1 - l.size, by have := v.2; simp [BTree.size] at this; omega⟩ with
            | none => rw [hpr] at hp; have := congrArg Fin.val (Option.some.inj hp); dsimp only [embL] at this; omega
            | some q => rw [hpr] at hp; have hval := congrArg Fin.val (Option.some.inj hp); have hj := j.2; dsimp only [embL] at hval; omega
      · rintro ⟨w, hw, rfl⟩
        dsimp only [T, BTree.toRootedTree, BTree.parentAt, embL]
        have h1 : w.1 + 1 ≠ 0 := by omega
        have h2 : w.1 + 1 - 1 < l.size := by have := w.2; omega
        simp only [h1, h2, ↓reduceDIte]
        have hweq : (⟨w.1 + 1 - 1, h2⟩ : Fin l.size) = w := Fin.ext (by dsimp only; omega)
        change l.parentAt w = some j at hw
        rw [hweq, hw]
    have hch_R : ∀ j : Fin r.size, T.children (embR j) = (r.toRootedTree.children j).image embR := by
      intro j; ext v; simp only [RootedTree.mem_children_iff, Finset.mem_image]
      constructor
      · intro hp; dsimp only [T, BTree.toRootedTree, BTree.parentAt] at hp
        by_cases hv0 : v.1 = 0
        · simp [hv0] at hp
        · simp only [hv0, ↓reduceDIte] at hp
          by_cases hvl : v.1 - 1 < l.size
          · simp only [hvl, ↓reduceDIte] at hp
            cases hpl : l.parentAt ⟨v.1 - 1, hvl⟩ with
            | none => rw [hpl] at hp; have := congrArg Fin.val (Option.some.inj hp); dsimp only [embR] at this; omega
            | some q => rw [hpl] at hp; have hval := congrArg Fin.val (Option.some.inj hp); have hq := q.2; dsimp only [embR] at hval; omega
          · simp only [hvl, ↓reduceDIte] at hp
            cases hpr : r.parentAt ⟨v.1 - 1 - l.size, by have := v.2; simp [BTree.size] at this; omega⟩ with
            | none => rw [hpr] at hp; have := congrArg Fin.val (Option.some.inj hp); dsimp only [embR] at this; omega
            | some q =>
              rw [hpr] at hp; have hqj : q = j := Fin.ext (by have := congrArg Fin.val (Option.some.inj hp); dsimp only [embR] at this; omega)
              exact ⟨⟨v.1 - 1 - l.size, by have := v.2; simp [BTree.size] at this; omega⟩, hqj ▸ hpr, Fin.ext (by dsimp only [embR]; omega)⟩
      · rintro ⟨w, hw, rfl⟩
        dsimp only [T, BTree.toRootedTree, BTree.parentAt, embR]
        have h1 : w.1 + 1 + l.size ≠ 0 := by omega
        have h2 : ¬ (w.1 + 1 + l.size - 1 < l.size) := by omega
        simp only [h1, h2, ↓reduceDIte]
        have hweq : (⟨w.1 + 1 + l.size - 1 - l.size, by have := w.2; omega⟩ : Fin r.size) = w := Fin.ext (by dsimp only; omega)
        change r.parentAt w = some j at hw
        rw [hweq, hw]
    have hheight_L : ∀ j : Fin l.size, T.height (embL j) = l.toRootedTree.height j := by
      suffices h : ∀ n : ℕ, ∀ j : Fin l.size, l.toRootedTree.height j ≤ n → T.height (embL j) = l.toRootedTree.height j from
        fun j => h (l.toRootedTree.height j) j le_rfl
      intro n; induction n with
      | zero => intro j hj; have := l.toRootedTree.one_le_height j; omega
      | succ n ih' =>
        intro j hj
        by_cases hch : (l.toRootedTree.children j).Nonempty
        · have hch' : (T.children (embL j)).Nonempty := by rw [hch_L]; exact hch.image embL
          rw [T.height_eq_succ_sup_children hch', l.toRootedTree.height_eq_succ_sup_children hch,
            hch_L, Finset.sup_image]
          congr 1; apply Finset.sup_congr rfl; intro w hw
          have hhw : l.toRootedTree.height w ≤ n := by
            rw [l.toRootedTree.height_eq_succ_sup_children hch] at hj
            have := Finset.le_sup (f := l.toRootedTree.height) hw; omega
          exact ih' w hhw
        · rw [Finset.not_nonempty_iff_eq_empty] at hch
          rw [T.height_leaf (by rw [hch_L, hch, Finset.image_empty]), l.toRootedTree.height_leaf hch]
    have hheight_R : ∀ j : Fin r.size, T.height (embR j) = r.toRootedTree.height j := by
      suffices h : ∀ n : ℕ, ∀ j : Fin r.size, r.toRootedTree.height j ≤ n → T.height (embR j) = r.toRootedTree.height j from
        fun j => h (r.toRootedTree.height j) j le_rfl
      intro n; induction n with
      | zero => intro j hj; have := r.toRootedTree.one_le_height j; omega
      | succ n ih' =>
        intro j hj
        by_cases hch : (r.toRootedTree.children j).Nonempty
        · have hch' : (T.children (embR j)).Nonempty := by rw [hch_R]; exact hch.image embR
          rw [T.height_eq_succ_sup_children hch', r.toRootedTree.height_eq_succ_sup_children hch,
            hch_R, Finset.sup_image]
          congr 1; apply Finset.sup_congr rfl; intro w hw
          have hhw : r.toRootedTree.height w ≤ n := by
            rw [r.toRootedTree.height_eq_succ_sup_children hch] at hj
            have := Finset.le_sup (f := r.toRootedTree.height) hw; omega
          exact ih' w hhw
        · rw [Finset.not_nonempty_iff_eq_empty] at hch
          rw [T.height_leaf (by rw [hch_R, hch, Finset.image_empty]), r.toRootedTree.height_leaf hch]
    have hch0 : T.children ⟨0, by simp [BTree.size]⟩ = {embL ⟨0, l.size_pos⟩, embR ⟨0, r.size_pos⟩} := by
      ext v; simp only [RootedTree.mem_children_iff, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · intro hp; dsimp only [T, BTree.toRootedTree, BTree.parentAt] at hp
        by_cases hv0 : v.1 = 0
        · simp [hv0] at hp
        · simp only [hv0, ↓reduceDIte] at hp
          by_cases hvl : v.1 - 1 < l.size
          · simp only [hvl, ↓reduceDIte] at hp
            cases hpl : l.parentAt ⟨v.1 - 1, hvl⟩ with
            | none => have := (l.parentAt_eq_none_iff _).mp hpl; left; exact Fin.ext (by dsimp only [embL] at *; omega)
            | some q => rw [hpl] at hp; have := congrArg Fin.val (Option.some.inj hp); dsimp only at this; omega
          · simp only [hvl, ↓reduceDIte] at hp
            cases hpr : r.parentAt ⟨v.1 - 1 - l.size, by have := v.2; simp [BTree.size] at this; omega⟩ with
            | none => have := (r.parentAt_eq_none_iff _).mp hpr; right; exact Fin.ext (by dsimp only [embR] at *; omega)
            | some q => rw [hpr] at hp; have := congrArg Fin.val (Option.some.inj hp); dsimp only at this; omega
      · rintro (rfl | rfl)
        · dsimp only [T, BTree.toRootedTree, BTree.parentAt, embL]
          have h1 : (0 : ℕ) + 1 ≠ 0 := by omega
          have h2 : (0 : ℕ) + 1 - 1 < l.size := l.size_pos
          simp only [h1, h2, ↓reduceDIte]
          have hlp : l.parentAt ⟨0 + 1 - 1, h2⟩ = none := by convert l.parentAt_zero
          rw [hlp]
        · dsimp only [T, BTree.toRootedTree, BTree.parentAt, embR]
          have h1 : (0 : ℕ) + 1 + l.size ≠ 0 := by omega
          have h2 : ¬ ((0 : ℕ) + 1 + l.size - 1 < l.size) := by omega
          simp only [h1, h2, ↓reduceDIte]
          have hrp : r.parentAt ⟨0 + 1 + l.size - 1 - l.size, by have := r.size_pos; omega⟩ = none := by
            convert r.parentAt_zero; omega
          rw [hrp]
    have hh0 : T.height ⟨0, by simp [BTree.size]⟩ = 1 + max l.height r.height := by
      rw [T.height_eq_succ_sup_children (by rw [hch0]; simp), hch0, Finset.sup_insert, Finset.sup_singleton,
        hheight_L, hheight_R, ihlh, ihrh]
    refine ⟨hh0, fun ℓ => ?_⟩
    unfold tdPotential setPotential nodePotential
    let r0 : Fin (BTree.binary B l r).size := ⟨0, by simp [BTree.size]⟩
    have huniv : (Finset.univ : Finset (Fin (BTree.binary B l r).size)) =
        insert r0 (Finset.univ.image embL ∪ Finset.univ.image embR) := by
      ext i; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_union, Finset.mem_image, true_and, true_iff]
      by_cases hi0 : i.1 = 0
      · exact Or.inl (Fin.ext hi0)
      · by_cases hil : i.1 - 1 < l.size
        · exact Or.inr (Or.inl ⟨⟨i.1 - 1, hil⟩, Fin.ext (by dsimp only [embL]; omega)⟩)
        · exact Or.inr (Or.inr ⟨⟨i.1 - 1 - l.size, by have := i.2; simp [BTree.size] at this; omega⟩,
            Fin.ext (by dsimp only [embR]; omega)⟩)
    have hr0_not : r0 ∉ (Finset.univ.image embL ∪ Finset.univ.image embR) := by
      intro h; rcases Finset.mem_union.mp h with h1 | h2
      · obtain ⟨j, _, hj⟩ := Finset.mem_image.mp h1; have := congrArg Fin.val hj; dsimp only [r0, embL] at this; omega
      · obtain ⟨j, _, hj⟩ := Finset.mem_image.mp h2; have := congrArg Fin.val hj; dsimp only [r0, embR] at this; omega
    have hdisj_LR : Disjoint ((Finset.univ : Finset (Fin l.size)).image embL)
        ((Finset.univ : Finset (Fin r.size)).image embR) := by
      rw [Finset.disjoint_left]; intro x hx1 hx2
      obtain ⟨j₁, _, rfl⟩ := Finset.mem_image.mp hx1
      obtain ⟨j₂, _, hj2⟩ := Finset.mem_image.mp hx2
      have hval := congrArg Fin.val hj2; have hj1 := j₁.2; dsimp only [embL, embR] at hval; omega
    have hinjL : Function.Injective embL := fun a b h => Fin.ext (by have := congrArg Fin.val h; dsimp only [embL] at this; omega)
    have hinjR : Function.Injective embR := fun a b h => Fin.ext (by have := congrArg Fin.val h; dsimp only [embR] at this; omega)
    rw [huniv, Finset.sum_insert hr0_not, Finset.sum_union hdisj_LR,
      Finset.sum_image (fun a _ b _ h => hinjL h), Finset.sum_image (fun a _ b _ h => hinjR h)]
    have hbagL : ∀ j : Fin l.size, (BTree.binary B l r).bagAt (embL j) = l.bagAt j := fun j => by
      dsimp only [BTree.bagAt, embL]; have h1 : j.1 + 1 ≠ 0 := by omega
      have h2 : j.1 + 1 - 1 < l.size := by have := j.2; omega
      rw [dif_neg h1, dif_pos h2]; congr 1
    have hbagR : ∀ j : Fin r.size, (BTree.binary B l r).bagAt (embR j) = r.bagAt j := fun j => by
      dsimp only [BTree.bagAt, embR]; have h1 : j.1 + 1 + l.size ≠ 0 := by omega
      have h2 : ¬ (j.1 + 1 + l.size - 1 < l.size) := by omega
      simp only [h1, h2, ↓reduceDIte]
      have hjeq : (⟨j.1 + 1 + l.size - 1 - l.size, by have := j.2; omega⟩ : Fin r.size) = j := Fin.ext (by dsimp only; omega)
      rw [hjeq]
    have hsumL : ∑ j : Fin l.size, gFun ℓ ((BTree.binary B l r).toRootedTD.bag (embL j)).card *
        (BTree.binary B l r).toRootedTD.tree.height (embL j) = tdPotential ℓ l.toRootedTD := by
      unfold tdPotential setPotential nodePotential
      exact Finset.sum_congr rfl fun j _ => by dsimp only [BTree.toRootedTD]; rw [hbagL, hheight_L]
    have hsumR : ∑ j : Fin r.size, gFun ℓ ((BTree.binary B l r).toRootedTD.bag (embR j)).card *
        (BTree.binary B l r).toRootedTD.tree.height (embR j) = tdPotential ℓ r.toRootedTD := by
      unfold tdPotential setPotential nodePotential
      exact Finset.sum_congr rfl fun j _ => by dsimp only [BTree.toRootedTD]; rw [hbagR, hheight_R]
    rw [hsumL, hsumR, ihlp ℓ, ihrp ℓ]
    dsimp only [BTree.toRootedTD, BTree.potential]
    rw [show (BTree.binary B l r).bagAt r0 = B from BTree.bagAt_zero _, hh0]; omega

/-- Convert any binary `RootedTD V` (rooted at any node `u`, optionally grafting a `BTree` at
leaves via `graft : V → Option BTree`) into an explicit `BTree`! -/
noncomputable def rootedTDToBTree {V : Type*} [Fintype V] [DecidableEq V]
    (D : RootedTD V) (hbin : D.tree.IsBinary) (graft : V → Option BTree) (u : V) : BTree :=
  if h0 : D.tree.children u = ∅ then
    match graft u with
    | none => BTree.leaf (D.bag u)
    | some g => BTree.unary (D.bag u) g
  else if h1 : ∃ c, D.tree.children u = {c} then
    let c := h1.choose
    have : D.tree.height c < D.tree.height u := by
      have hc : c ∈ D.tree.children u := h1.choose_spec ▸ Finset.mem_singleton_self c
      rw [D.tree.height_eq_succ_sup_children ⟨c, hc⟩]
      have := Finset.le_sup (f := D.tree.height) hc; omega
    BTree.unary (D.bag u) (rootedTDToBTree D hbin graft c)
  else
    have h2 : ∃ c₁ c₂, c₁ ≠ c₂ ∧ D.tree.children u = {c₁, c₂} := by
      have hc := hbin u
      rcases Nat.le_iff_lt_or_eq.mp hc with hlt | heq2
      · rcases Nat.le_iff_lt_or_eq.mp (Nat.lt_succ_iff.mp hlt) with hz | ho
        · exact absurd (Finset.card_eq_zero.mp (by omega)) h0
        · exact absurd (Finset.card_eq_one.mp ho) h1
      · exact Finset.card_eq_two.mp heq2
    let c₁ := h2.choose
    let c₂ := h2.choose_spec.choose
    have hc1 : c₁ ∈ D.tree.children u := h2.choose_spec.choose_spec.2 ▸ Finset.mem_insert_self _ _
    have hc2 : c₂ ∈ D.tree.children u := h2.choose_spec.choose_spec.2 ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
    have : D.tree.height c₁ < D.tree.height u := by
      rw [D.tree.height_eq_succ_sup_children ⟨c₁, hc1⟩]
      have := Finset.le_sup (f := D.tree.height) hc1; omega
    have : D.tree.height c₂ < D.tree.height u := by
      rw [D.tree.height_eq_succ_sup_children ⟨c₂, hc2⟩]
      have := Finset.le_sup (f := D.tree.height) hc2; omega
    BTree.binary (D.bag u) (rootedTDToBTree D hbin graft c₁) (rootedTDToBTree D hbin graft c₂)
termination_by D.tree.height u

/-- Root bag of `rootedTDToBTree D hbin graft u` is always `D.bag u`. -/
lemma rootedTDToBTree_rootBag {V : Type*} [Fintype V] [DecidableEq V]
    (D : RootedTD V) (hbin : D.tree.IsBinary) (graft : V → Option BTree) (u : V) :
    (rootedTDToBTree D hbin graft u).rootBag = D.bag u := by
  rw [rootedTDToBTree.eq_def]
  split_ifs
  · cases graft u <;> rfl
  · rfl
  · rfl

/-- Helper: strict ancestor steps to a child in any `RootedTree V`. -/
private lemma exists_child_anc_of_strict' {V : Type*} [Fintype V] [DecidableEq V]
    (T : RootedTree V) {a b : V} (hab : T.Ancestor a b) (hne : a ≠ b) :
    ∃ c ∈ T.children a, T.Ancestor c b := by
  suffices h : ∀ d : ℕ, ∀ x : V, T.depth x ≤ d → T.Ancestor a x → a ≠ x →
      ∃ c ∈ T.children a, T.Ancestor c x from h (T.depth b) b le_rfl hab hne
  intro d; induction d with
  | zero =>
    intro x hdx hax hne'
    have hxr := (T.depth_eq_zero_iff).mp (Nat.le_zero.mp hdx)
    exact absurd (T.ancestor_antisymm hax (hxr ▸ T.root_ancestor a)) hne'
  | succ d ih =>
    intro x hdx hax hne'
    cases hpx : T.parent x with
    | none =>
      have hxr := T.parent_eq_none_iff.mp hpx
      exact absurd (T.ancestor_antisymm hax (hxr ▸ T.root_ancestor a)) hne'
    | some p =>
      by_cases hpa : p = a
      · exact ⟨x, (T.mem_children_iff).mpr (hpa ▸ hpx), T.ancestor_refl x⟩
      · have hdp := T.depth_eq_succ_of_parent hpx
        obtain ⟨c, hc, hcp⟩ := ih p (by omega) (T.ancestor_parent_of_ne hax hne' hpx) (Ne.symm hpa)
        exact ⟨c, hc, T.ancestor_trans hcp (T.ancestor_of_parent hpx)⟩

/-- Key structural properties of `rootedTDToBTree D hbin graft u`:
1. `allVerts`: equals `D.bags (D.tree.subtree u) ∪ ⋃_{v ∈ subtree u, children v = ∅, graft v = some g} g.allVerts`.
2. `AllBags P`: holds if `P (D.bag v)` on `subtree u` and `g.AllBags P` for grafted trees.
3. `ExistsBag P`: every `v ∈ subtree u` with `P (D.bag v)` and every grafted `g` with `g.ExistsBag P` is preserved.
4. `height`: `≤ D.tree.height u + max_{v ∈ subtree u, graft v = some g} g.height` (and `= D.tree.height u` when `graft = fun _ => none`!).
5. `potential`: equals `(∑ v ∈ subtree u, gFun ℓ (D.bag v).card * (rootedTDToBTree ... v).height) + ∑_{v ∈ subtree u, children v = ∅, graft v = some g} g.potential ℓ`!
6. `ConnectedBags`: holds if `D` is a valid TD of `(H, VH)` and each grafted `g` at leaf `v` satisfies
   `g.ConnectedBags`, `g.allVerts ∩ VH ⊆ g.rootBag = D.bag v`, and grafted trees are pairwise disjoint outside `VH`! -/
theorem rootedTDToBTree_props {V : Type*} [Fintype V] [DecidableEq V]
    {H : SimpleGraph ℕ} {VH : Finset ℕ} {D : RootedTD V} (hD : D.IsRootedTD H VH)
    (hbin : D.tree.IsBinary) (graft : V → Option BTree)
    (hg_leaf : ∀ v g, graft v = some g → D.tree.children v = ∅)
    (hg_conn : ∀ v g, graft v = some g → g.ConnectedBags)
    (hg_root : ∀ v g, graft v = some g → g.rootBag = D.bag v)
    (hg_inter_VH : ∀ v g, graft v = some g → ∀ x, x ∈ VH → x ∈ g.allVerts → x ∈ D.bag v)
    (hg_disj : ∀ v₁ g₁ v₂ g₂, graft v₁ = some g₁ → graft v₂ = some g₂ → v₁ ≠ v₂ →
      ∀ x, x ∈ g₁.allVerts → x ∈ g₂.allVerts → x ∈ VH)
    (u : V) :
    let t := rootedTDToBTree D hbin graft u
    (∀ x, x ∈ t.allVerts ↔ x ∈ D.bags (D.tree.subtree u) ∨
      ∃ v ∈ D.tree.subtree u, ∃ g, graft v = some g ∧ x ∈ g.allVerts) ∧
    t.ConnectedBags ∧
    (∀ P : Finset ℕ → Prop, (∀ v ∈ D.tree.subtree u, P (D.bag v)) →
      (∀ v ∈ D.tree.subtree u, ∀ g, graft v = some g → g.AllBags P) → t.AllBags P) ∧
    (∀ P : Finset ℕ → Prop, (∃ v ∈ D.tree.subtree u, P (D.bag v)) → t.ExistsBag P) ∧
    (∀ P : Finset ℕ → Prop, (∃ v ∈ D.tree.subtree u, ∃ g, graft v = some g ∧ g.ExistsBag P) → t.ExistsBag P) ∧
    t.height ≤ D.tree.height u +
      (D.tree.subtree u).sup (fun v => match graft v with | none => 0 | some g => g.height) ∧
    (∀ ℓ : ℕ, t.potential ℓ =
      (∑ v ∈ D.tree.subtree u, gFun ℓ (D.bag v).card * (rootedTDToBTree D hbin graft v).height) +
      ∑ v ∈ D.tree.subtree u, match graft v with | none => 0 | some g => g.potential ℓ) := by
  suffices hsuf : ∀ n : ℕ, ∀ u : V, D.tree.height u ≤ n →
      let t := rootedTDToBTree D hbin graft u
      (∀ x, x ∈ t.allVerts ↔ x ∈ D.bags (D.tree.subtree u) ∨
        ∃ v ∈ D.tree.subtree u, ∃ g, graft v = some g ∧ x ∈ g.allVerts) ∧
      t.ConnectedBags ∧
      (∀ P : Finset ℕ → Prop, (∀ v ∈ D.tree.subtree u, P (D.bag v)) →
        (∀ v ∈ D.tree.subtree u, ∀ g, graft v = some g → g.AllBags P) → t.AllBags P) ∧
      (∀ P : Finset ℕ → Prop, (∃ v ∈ D.tree.subtree u, P (D.bag v)) → t.ExistsBag P) ∧
      (∀ P : Finset ℕ → Prop, (∃ v ∈ D.tree.subtree u, ∃ g, graft v = some g ∧ g.ExistsBag P) → t.ExistsBag P) ∧
      t.height ≤ D.tree.height u +
        (D.tree.subtree u).sup (fun v => match graft v with | none => 0 | some g => g.height) ∧
      (∀ ℓ : ℕ, t.potential ℓ =
        (∑ v ∈ D.tree.subtree u, gFun ℓ (D.bag v).card * (rootedTDToBTree D hbin graft v).height) +
        ∑ v ∈ D.tree.subtree u, match graft v with | none => 0 | some g => g.potential ℓ) from
    hsuf (D.tree.height u) u le_rfl
  intro n
  induction n with
  | zero => intro u hu; have := D.tree.one_le_height u; omega
  | succ n ih =>
    intro u hu
    -- Helper: any `x ∈ D.bag u ∩ D.bags (D.tree.subtree c)` lies in `D.bag c`.
    have hbag_child : ∀ {c : V}, D.tree.parent c = some u →
        ∀ x, x ∈ D.bag u → x ∈ D.bags (D.tree.subtree c) → x ∈ D.bag c := by
      intro c hpc x hxu hxc
      obtain ⟨w, hw, hxw⟩ := (D.mem_bags_iff).mp hxc
      have hnot : ¬ D.tree.Ancestor c u := fun h => by
        have := D.tree.depth_le_of_ancestor h; have := D.tree.depth_eq_succ_of_parent hpc; omega
      exact D.mem_bag_of_ancestor_between hD hxw hxu ((D.tree.mem_subtree_iff).mp hw) hnot
    -- Unfold `rootedTDToBTree` by cases on `children u`:
    by_cases h0 : D.tree.children u = ∅
    · have hsub_u : D.tree.subtree u = {u} := by
        ext w; simp only [RootedTree.mem_subtree_iff, Finset.mem_singleton]
        constructor
        · intro hanc; by_contra hne
          obtain ⟨c, hc, _⟩ := exists_child_anc_of_strict' D.tree hanc (Ne.symm hne)
          rw [h0] at hc; exact Finset.notMem_empty _ hc
        · rintro rfl; exact D.tree.ancestor_refl w
      have hhu : D.tree.height u = 1 := D.tree.height_leaf h0
      have hdef : rootedTDToBTree D hbin graft u =
          match graft u with | none => BTree.leaf (D.bag u) | some g => BTree.unary (D.bag u) g := by
        rw [rootedTDToBTree.eq_def]; simp only [h0, ↓reduceDIte]
      cases hg : graft u with
      | none =>
        have hdef' : rootedTDToBTree D hbin graft u = BTree.leaf (D.bag u) := by rw [hdef, hg]
        refine ⟨fun x => ?_, ?_, fun P hP _ => ?_, fun P hP => ?_, fun P hP => ?_, ?_, fun ℓ => ?_⟩
        · rw [hdef', hsub_u]; simp [BTree.allVerts, RootedTD.bags, hg]
        · rw [hdef']; trivial
        · rw [hdef']; exact hP u (D.tree.self_mem_subtree u)
        · rw [hdef']; obtain ⟨v, hv, hPv⟩ := hP; rw [hsub_u, Finset.mem_singleton] at hv; exact hv ▸ hPv
        · obtain ⟨v, hv, g, hgv, _⟩ := hP; rw [hsub_u, Finset.mem_singleton] at hv; rw [hv, hg] at hgv; cases hgv
        · rw [hdef', hhu]; simp [BTree.height]
        · rw [hdef', hsub_u, Finset.sum_singleton, Finset.sum_singleton, hg, hdef']
          simp [BTree.potential, BTree.height]
      | some g =>
        have hdef' : rootedTDToBTree D hbin graft u = BTree.unary (D.bag u) g := by rw [hdef, hg]
        refine ⟨fun x => ?_, ?_, fun P hP hPg => ?_, fun P hP => ?_, fun P hP => ?_, ?_, fun ℓ => ?_⟩
        · rw [hdef', hsub_u]; simp [BTree.allVerts, RootedTD.bags, hg]
        · rw [hdef']
          exact ⟨hg_conn u g hg, fun x hxu _ => (hg_root u g hg).symm ▸ hxu⟩
        · rw [hdef']; exact ⟨hP u (D.tree.self_mem_subtree u), hPg u (D.tree.self_mem_subtree u) g hg⟩
        · rw [hdef']; obtain ⟨v, hv, hPv⟩ := hP; rw [hsub_u, Finset.mem_singleton] at hv; exact Or.inl (hv ▸ hPv)
        · rw [hdef']; obtain ⟨v, hv, g', hgv, hPg'⟩ := hP
          rw [hsub_u, Finset.mem_singleton] at hv; rw [hv, hg] at hgv; exact Or.inr (Option.some.inj hgv ▸ hPg')
        · rw [hdef', hhu, hsub_u, Finset.sup_singleton, hg]; simp [BTree.height]
        · rw [hdef', hsub_u, Finset.sum_singleton, Finset.sum_singleton, hg, hdef']
          simp [BTree.potential, BTree.height]
    · by_cases h1 : ∃ c, D.tree.children u = {c}
      · let c := h1.choose
        have hc_eq : D.tree.children u = {c} := h1.choose_spec
        have hc_ch : c ∈ D.tree.children u := hc_eq ▸ Finset.mem_singleton_self c
        have hpc : D.tree.parent c = some u := (D.tree.mem_children_iff).mp hc_ch
        have hhu_eq : D.tree.height u = 1 + D.tree.height c := by
          rw [D.tree.height_eq_succ_sup_children ⟨c, hc_ch⟩, hc_eq, Finset.sup_singleton]
        have hhc : D.tree.height c ≤ n := by omega
        have hgu : graft u = none := by
          cases hg : graft u with | none => rfl | some g => exact absurd (hg_leaf u g hg) h0
        have hsub_u : D.tree.subtree u = insert u (D.tree.subtree c) := by
          ext w; simp only [RootedTree.mem_subtree_iff, Finset.mem_insert]
          constructor
          · intro hanc; by_cases hwu : w = u; exact Or.inl hwu
            right; obtain ⟨c', hc', hc'w⟩ := exists_child_anc_of_strict' D.tree hanc (Ne.symm hwu)
            rw [hc_eq, Finset.mem_singleton] at hc'; exact hc' ▸ hc'w
          · rintro (rfl | hcw); exact D.tree.ancestor_refl w; exact D.tree.ancestor_trans (D.tree.ancestor_of_parent hpc) hcw
        have hu_not_c : u ∉ D.tree.subtree c := fun h => by
          have := D.tree.depth_le_of_ancestor ((D.tree.mem_subtree_iff).mp h)
          have := D.tree.depth_eq_succ_of_parent hpc; omega
        have hdef : rootedTDToBTree D hbin graft u = BTree.unary (D.bag u) (rootedTDToBTree D hbin graft c) := by
          rw [rootedTDToBTree.eq_def]; simp only [h0, h1, ↓reduceDIte]; rfl
        obtain ⟨ih_v, ih_c, ih_a, ih_eb, ih_eg, ih_h, ih_p⟩ := ih c hhc
        refine ⟨fun x => ?_, ?_, fun P hP hPg => ?_, fun P hP => ?_, fun P hP => ?_, ?_, fun ℓ => ?_⟩
        · rw [hdef]; simp only [BTree.allVerts, Finset.mem_union, ih_v, hsub_u, Finset.mem_insert]
          unfold RootedTD.bags; rw [Finset.biUnion_insert, Finset.mem_union]
          constructor
          · rintro (h | h | ⟨v, hv, g, hgv, hxg⟩)
            · exact Or.inl (Or.inl h)
            · exact Or.inl (Or.inr h)
            · exact Or.inr ⟨v, Or.inr hv, g, hgv, hxg⟩
          · rintro ((h | h) | ⟨v, rfl | hv, g, hgv, hxg⟩)
            · exact Or.inl h
            · exact Or.inr (Or.inl h)
            · rw [hgu] at hgv; cases hgv
            · exact Or.inr (Or.inr ⟨v, hv, g, hgv, hxg⟩)
        · rw [hdef]; refine ⟨ih_c, fun x hxu hxc => ?_⟩
          rw [rootedTDToBTree_rootBag]
          rcases (ih_v x).mp hxc with h1' | ⟨v, hv, g, hgv, hxg⟩
          · exact hbag_child hpc x hxu h1'
          · exact hbag_child hpc x hxu ((D.mem_bags_iff).mpr ⟨v, hv, hg_inter_VH v g hgv x (hD.1 u hxu) hxg⟩)
        · rw [hdef]
          exact ⟨hP u (D.tree.self_mem_subtree u),
            ih_a P (fun v hv => hP v (hsub_u ▸ Finset.mem_insert_of_mem hv))
              (fun v hv => hPg v (hsub_u ▸ Finset.mem_insert_of_mem hv))⟩
        · rw [hdef]; obtain ⟨v, hv, hPv⟩ := hP
          rcases Finset.mem_insert.mp (hsub_u ▸ hv) with rfl | hvc
          · exact Or.inl hPv
          · exact Or.inr (ih_eb P ⟨v, hvc, hPv⟩)
        · rw [hdef]; obtain ⟨v, hv, g, hgv, hPg⟩ := hP
          rcases Finset.mem_insert.mp (hsub_u ▸ hv) with rfl | hvc
          · rw [hgu] at hgv; cases hgv
          · exact Or.inr (ih_eg P ⟨v, hvc, g, hgv, hPg⟩)
        · rw [hdef, hhu_eq, hsub_u, Finset.sup_insert, hgu]
          simp only [BTree.height, zero_le, sup_of_le_right]; omega
        · rw [hdef, hsub_u, Finset.sum_insert hu_not_c, Finset.sum_insert hu_not_c, hgu, zero_add]
          simp only [BTree.potential, ih_p ℓ]
          rw [hdef]; simp only [BTree.height]; omega
      · -- 2 children `c₁, c₂`
        have h2 : ∃ c₁ c₂, c₁ ≠ c₂ ∧ D.tree.children u = {c₁, c₂} := by
          have hc := hbin u
          rcases Nat.le_iff_lt_or_eq.mp hc with hlt | heq2
          · rcases Nat.le_iff_lt_or_eq.mp (Nat.lt_succ_iff.mp hlt) with hz | ho
            · exact absurd (Finset.card_eq_zero.mp (by omega)) h0
            · exact absurd (Finset.card_eq_one.mp ho) h1
          · exact Finset.card_eq_two.mp heq2
        let c₁ := h2.choose
        let c₂ := h2.choose_spec.choose
        have hne12 : c₁ ≠ c₂ := h2.choose_spec.choose_spec.1
        have hch_eq : D.tree.children u = {c₁, c₂} := h2.choose_spec.choose_spec.2
        have hc1_ch : c₁ ∈ D.tree.children u := hch_eq ▸ Finset.mem_insert_self _ _
        have hc2_ch : c₂ ∈ D.tree.children u := hch_eq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
        have hpc1 : D.tree.parent c₁ = some u := (D.tree.mem_children_iff).mp hc1_ch
        have hpc2 : D.tree.parent c₂ = some u := (D.tree.mem_children_iff).mp hc2_ch
        have hhu_eq : D.tree.height u = 1 + max (D.tree.height c₁) (D.tree.height c₂) := by
          rw [D.tree.height_eq_succ_sup_children ⟨c₁, hc1_ch⟩, hch_eq, Finset.sup_insert, Finset.sup_singleton]
        have hhc1 : D.tree.height c₁ ≤ n := by omega
        have hhc2 : D.tree.height c₂ ≤ n := by omega
        have hgu : graft u = none := by
          cases hg : graft u with | none => rfl | some g => exact absurd (hg_leaf u g hg) h0
        have hsub_u : D.tree.subtree u = insert u (D.tree.subtree c₁ ∪ D.tree.subtree c₂) := by
          ext w; simp only [RootedTree.mem_subtree_iff, Finset.mem_insert, Finset.mem_union]
          constructor
          · intro hanc; by_cases hwu : w = u; exact Or.inl hwu
            right; obtain ⟨c', hc', hc'w⟩ := exists_child_anc_of_strict' D.tree hanc (Ne.symm hwu)
            rw [hch_eq, Finset.mem_insert, Finset.mem_singleton] at hc'
            rcases hc' with rfl | rfl; exact Or.inl hc'w; exact Or.inr hc'w
          · rintro (rfl | h1' | h2')
            · exact D.tree.ancestor_refl w
            · exact D.tree.ancestor_trans (D.tree.ancestor_of_parent hpc1) h1'
            · exact D.tree.ancestor_trans (D.tree.ancestor_of_parent hpc2) h2'
        have hdisj12 : Disjoint (D.tree.subtree c₁) (D.tree.subtree c₂) := by
          rw [Finset.disjoint_left]; intro w hw1 hw2
          have hd1 := D.tree.depth_eq_succ_of_parent hpc1; have hd2 := D.tree.depth_eq_succ_of_parent hpc2
          rcases D.tree.ancestor_total ((D.tree.mem_subtree_iff).mp hw1) ((D.tree.mem_subtree_iff).mp hw2) with h | h
          · exact hne12 (D.tree.eq_of_ancestor_of_depth_eq h (by omega))
          · exact hne12 (D.tree.eq_of_ancestor_of_depth_eq h (by omega)).symm
        have hu_not_12 : u ∉ D.tree.subtree c₁ ∪ D.tree.subtree c₂ := fun h => by
          rcases Finset.mem_union.mp h with h1' | h2'
          · have := D.tree.depth_le_of_ancestor ((D.tree.mem_subtree_iff).mp h1')
            have := D.tree.depth_eq_succ_of_parent hpc1; omega
          · have := D.tree.depth_le_of_ancestor ((D.tree.mem_subtree_iff).mp h2')
            have := D.tree.depth_eq_succ_of_parent hpc2; omega
        have hinter12 : ∀ x, x ∈ D.bags (D.tree.subtree c₁) → x ∈ D.bags (D.tree.subtree c₂) → x ∈ D.bag u := by
          intro x hx1 hx2
          obtain ⟨w₁, hw₁, hxw1⟩ := (D.mem_bags_iff).mp hx1
          obtain ⟨w₂, hw₂, hxw2⟩ := (D.mem_bags_iff).mp hx2
          have hlca : D.tree.lca w₁ w₂ = u := by
            apply D.tree.ancestor_antisymm
            · by_contra hnot
              have hanc_u : D.tree.Ancestor u (D.tree.lca w₁ w₂) := (D.tree.ancestor_lca_iff).mpr
                ⟨D.tree.ancestor_trans (D.tree.ancestor_of_parent hpc1) ((D.tree.mem_subtree_iff).mp hw₁),
                 D.tree.ancestor_trans (D.tree.ancestor_of_parent hpc2) ((D.tree.mem_subtree_iff).mp hw₂)⟩
              obtain ⟨c', hc', hc'l⟩ := exists_child_anc_of_strict' D.tree hanc_u (fun h => hnot (h ▸ D.tree.ancestor_refl u))
              rw [hch_eq, Finset.mem_insert, Finset.mem_singleton] at hc'
              rcases hc' with rfl | rfl
              · exact Finset.disjoint_left.mp hdisj12 ((D.tree.mem_subtree_iff).mpr (D.tree.ancestor_trans hc'l (D.tree.lca_ancestor_right w₁ w₂))) hw₂
              · exact Finset.disjoint_left.mp hdisj12 hw₁ ((D.tree.mem_subtree_iff).mpr (D.tree.ancestor_trans hc'l (D.tree.lca_ancestor_left w₁ w₂)))
            · exact (D.tree.ancestor_lca_iff).mpr
                ⟨D.tree.ancestor_trans (D.tree.ancestor_of_parent hpc1) ((D.tree.mem_subtree_iff).mp hw₁),
                 D.tree.ancestor_trans (D.tree.ancestor_of_parent hpc2) ((D.tree.mem_subtree_iff).mp hw₂)⟩
          exact hlca ▸ D.mem_bag_lca hD hxw1 hxw2
        have hdef : rootedTDToBTree D hbin graft u =
            BTree.binary (D.bag u) (rootedTDToBTree D hbin graft c₁) (rootedTDToBTree D hbin graft c₂) := by
          rw [rootedTDToBTree.eq_def]; simp only [h0, h1, ↓reduceDIte]; rfl
        obtain ⟨ih1_v, ih1_c, ih1_a, ih1_eb, ih1_eg, ih1_h, ih1_p⟩ := ih c₁ hhc1
        obtain ⟨ih2_v, ih2_c, ih2_a, ih2_eb, ih2_eg, ih2_h, ih2_p⟩ := ih c₂ hhc2
        refine ⟨fun x => ?_, ?_, fun P hP hPg => ?_, fun P hP => ?_, fun P hP => ?_, ?_, fun ℓ => ?_⟩
        · rw [hdef]; simp only [BTree.allVerts, Finset.mem_union, ih1_v, ih2_v, hsub_u, Finset.mem_insert]
          unfold RootedTD.bags; rw [Finset.biUnion_insert, Finset.union_biUnion, Finset.mem_union, Finset.mem_union]
          constructor
          · rintro (((h | h | ⟨v, hv, g, hgv, hxg⟩) | (h | ⟨v, hv, g, hgv, hxg⟩)))
            · exact Or.inl (Or.inl h)
            · exact Or.inl (Or.inr (Or.inl h))
            · exact Or.inr ⟨v, Or.inr (Or.inl hv), g, hgv, hxg⟩
            · exact Or.inl (Or.inr (Or.inr h))
            · exact Or.inr ⟨v, Or.inr (Or.inr hv), g, hgv, hxg⟩
          · rintro ((h | h | h) | ⟨v, rfl | hv | hv, g, hgv, hxg⟩)
            · exact Or.inl (Or.inl h)
            · exact Or.inl (Or.inr (Or.inl h))
            · exact Or.inr (Or.inl h)
            · rw [hgu] at hgv; cases hgv
            · exact Or.inl (Or.inr (Or.inr ⟨v, hv, g, hgv, hxg⟩))
            · exact Or.inr (Or.inr ⟨v, hv, g, hgv, hxg⟩)
        · rw [hdef]
          refine ⟨ih1_c, ih2_c,
            fun x hxu hx1 => by
              rw [rootedTDToBTree_rootBag]
              rcases (ih1_v x).mp hx1 with h1' | ⟨v, hv, g, hgv, hxg⟩
              · exact hbag_child hpc1 x hxu h1'
              · exact hbag_child hpc1 x hxu ((D.mem_bags_iff).mpr ⟨v, hv, hg_inter_VH v g hgv x (hD.1 u hxu) hxg⟩),
            fun x hxu hx2 => by
              rw [rootedTDToBTree_rootBag]
              rcases (ih2_v x).mp hx2 with h2' | ⟨v, hv, g, hgv, hxg⟩
              · exact hbag_child hpc2 x hxu h2'
              · exact hbag_child hpc2 x hxu ((D.mem_bags_iff).mpr ⟨v, hv, hg_inter_VH v g hgv x (hD.1 u hxu) hxg⟩),
            fun x hx1 hx2 => ?_⟩
          have hx_VH : x ∈ VH := by
            rcases (ih1_v x).mp hx1 with h1' | ⟨v₁, hv₁, g₁, hgv₁, hxg₁⟩
            · obtain ⟨w, _, hxw⟩ := (D.mem_bags_iff).mp h1'; exact hD.1 w hxw
            · rcases (ih2_v x).mp hx2 with h2' | ⟨v₂, hv₂, g₂, hgv₂, hxg₂⟩
              · obtain ⟨w, _, hxw⟩ := (D.mem_bags_iff).mp h2'; exact hD.1 w hxw
              · have hne_v : v₁ ≠ v₂ := fun h => Finset.disjoint_left.mp hdisj12 hv₁ (h ▸ hv₂)
                exact hg_disj v₁ g₁ v₂ g₂ hgv₁ hgv₂ hne_v x hxg₁ hxg₂
          have hx_sub1 : x ∈ D.bags (D.tree.subtree c₁) := by
            rcases (ih1_v x).mp hx1 with h1' | ⟨v, hv, g, hgv, hxg⟩
            · exact h1'
            · exact (D.mem_bags_iff).mpr ⟨v, hv, hg_inter_VH v g hgv x hx_VH hxg⟩
          have hx_sub2 : x ∈ D.bags (D.tree.subtree c₂) := by
            rcases (ih2_v x).mp hx2 with h2' | ⟨v, hv, g, hgv, hxg⟩
            · exact h2'
            · exact (D.mem_bags_iff).mpr ⟨v, hv, hg_inter_VH v g hgv x hx_VH hxg⟩
          exact hinter12 x hx_sub1 hx_sub2
        · rw [hdef]
          exact ⟨hP u (D.tree.self_mem_subtree u),
            ih1_a P (fun v hv => hP v (hsub_u ▸ Finset.mem_insert_of_mem (Finset.mem_union_left _ hv)))
              (fun v hv => hPg v (hsub_u ▸ Finset.mem_insert_of_mem (Finset.mem_union_left _ hv))),
            ih2_a P (fun v hv => hP v (hsub_u ▸ Finset.mem_insert_of_mem (Finset.mem_union_right _ hv)))
              (fun v hv => hPg v (hsub_u ▸ Finset.mem_insert_of_mem (Finset.mem_union_right _ hv)))⟩
        · rw [hdef]; obtain ⟨v, hv, hPv⟩ := hP
          rcases Finset.mem_insert.mp (hsub_u ▸ hv) with rfl | hv12
          · exact Or.inl hPv
          · rcases Finset.mem_union.mp hv12 with hv1 | hv2
            · exact Or.inr (Or.inl (ih1_eb P ⟨v, hv1, hPv⟩))
            · exact Or.inr (Or.inr (ih2_eb P ⟨v, hv2, hPv⟩))
        · rw [hdef]; obtain ⟨v, hv, g, hgv, hPg⟩ := hP
          rcases Finset.mem_insert.mp (hsub_u ▸ hv) with rfl | hv12
          · rw [hgu] at hgv; cases hgv
          · rcases Finset.mem_union.mp hv12 with hv1 | hv2
            · exact Or.inr (Or.inl (ih1_eg P ⟨v, hv1, g, hgv, hPg⟩))
            · exact Or.inr (Or.inr (ih2_eg P ⟨v, hv2, g, hgv, hPg⟩))
        · rw [hdef, hhu_eq, hsub_u, Finset.sup_insert, Finset.sup_union, hgu]
          simp only [BTree.height, zero_le, sup_of_le_right]; omega
        · rw [hdef, hsub_u, Finset.sum_insert hu_not_12, Finset.sum_insert hu_not_12,
            Finset.sum_union hdisj12, Finset.sum_union hdisj12, hgu, zero_add]
          simp only [BTree.potential, ih1_p ℓ, ih2_p ℓ]
          rw [hdef]; simp only [BTree.height]; omega

/-- Special case of `rootedTDToBTree` with NO grafting (`graft = fun _ => none`): exact height &
exact potential preservation `tdPotential ℓ D = (rootedTDToBTree D hbin (fun _ => none) D.tree.root).potential ℓ`! -/
lemma rootedTDToBTree_none_height {V : Type*} [Fintype V] [DecidableEq V]
    (D : RootedTD V) (hbin : D.tree.IsBinary) (u : V) :
    (rootedTDToBTree D hbin (fun _ => none) u).height = D.tree.height u := by
  suffices h : ∀ n : ℕ, ∀ v : V, D.tree.height v ≤ n →
      (rootedTDToBTree D hbin (fun _ => none) v).height = D.tree.height v from
    h (D.tree.height u) u le_rfl
  intro n; induction n with
  | zero => intro v hv; have := D.tree.one_le_height v; omega
  | succ n ih =>
    intro v hv
    rw [rootedTDToBTree.eq_def]
    by_cases h0 : D.tree.children v = ∅
    · simp only [h0, ↓reduceDIte, BTree.height]; exact (D.tree.height_leaf h0).symm
    · by_cases h1 : ∃ c, D.tree.children v = {c}
      · simp only [h0, h1, ↓reduceDIte, BTree.height]
        let c := h1.choose
        have hc : D.tree.children v = {c} := h1.choose_spec
        have hc_ch : c ∈ D.tree.children v := by rw [hc]; exact Finset.mem_singleton_self c
        have hhv : D.tree.height v = 1 + D.tree.height c := by
          rw [D.tree.height_eq_succ_sup_children ⟨c, hc_ch⟩, hc, Finset.sup_singleton]
        change 1 + (rootedTDToBTree D hbin (fun _ => none) c).height = D.tree.height v
        rw [ih c (by omega), hhv]
      · simp only [h0, h1, ↓reduceDIte, BTree.height]
        have h2 : ∃ c₁ c₂, c₁ ≠ c₂ ∧ D.tree.children v = {c₁, c₂} := by
          have hc := hbin v
          rcases Nat.le_iff_lt_or_eq.mp hc with hlt | heq2
          · rcases Nat.le_iff_lt_or_eq.mp (Nat.lt_succ_iff.mp hlt) with hz | ho
            · exact absurd (Finset.card_eq_zero.mp (by omega)) h0
            · exact absurd (Finset.card_eq_one.mp ho) h1
          · exact Finset.card_eq_two.mp heq2
        let c₁ := h2.choose
        let c₂ := h2.choose_spec.choose
        have hc12 : D.tree.children v = {c₁, c₂} := h2.choose_spec.choose_spec.2
        have hc1_ch : c₁ ∈ D.tree.children v := by rw [hc12]; exact Finset.mem_insert_self _ _
        have hc2_ch : c₂ ∈ D.tree.children v := by rw [hc12]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
        have hhv : D.tree.height v = 1 + max (D.tree.height c₁) (D.tree.height c₂) := by
          rw [D.tree.height_eq_succ_sup_children ⟨c₁, hc1_ch⟩, hc12,
            Finset.sup_insert, Finset.sup_singleton]
        change 1 + max (rootedTDToBTree D hbin (fun _ => none) c₁).height
            (rootedTDToBTree D hbin (fun _ => none) c₂).height = D.tree.height v
        rw [ih c₁ (by omega), ih c₂ (by omega), hhv]

end PotentialAndSteps4_5

section PotentialAnalysisAndLemma5_1

variable {V : Type*} [Fintype V] [DecidableEq V]

end PotentialAnalysisAndLemma5_1

end MinorDecomp.Dyn
