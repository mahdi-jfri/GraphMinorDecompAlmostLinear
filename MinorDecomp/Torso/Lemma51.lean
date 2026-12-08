module

public import MinorDecomp.Torso.HLMRRooted
public import MinorDecomp.Torso.WallExtract
public import MinorDecomp.Drivers.DecomposeContracts
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Linarith
import MinorDecomp.Wram.FastArithHook

/-!
# Lemma 5.1: Balanced split (`lem:balanced-core`)

This file proves the mathematical part of **Lemma 5.1 (Balanced split)** from Section 5
("A linkage condition on the bags") of M. Hajiaghayi
and M. JafariRaviz, *Graph Minor Decomposition in Almost-Linear Time* (version of November 27,
2026), with the paper's exact constants:

* `splitRho σ = 3 * σ + 3`
* `splitG Q = 2 * Q`
* `splitA Q = 6144 * (splitG Q) ^ 4`
* `splitH σ Q = max (splitRho σ + 1) (30 * planarForcingBound ((splitA Q) ^ 2) + 3)`
* `splitR σ Q = 3 * splitH σ Q`
* `splitBeta σ Q`: dominates both the small-bag order `7 * R` and Lemma 7.1's apex/bag/vortex/genus
  bounds for `a = 4 * σ + 3 + 6 * R`.

Main results:
* **`exists_topRowGridAllowed_hit`**: when the centroid bag `B` of an `h`-lean decomposition has
  `|B| > R = 3h`, naming any `3h` vertices `Z ⊆ B` guarantees a hit in `topRowGridAllowed (2Q) (3h)`
  (by `claim_5_D` + `balancing_marked`).
* **`lemma_5_1_small_bag`**: the `|B| ≤ R` branch returning `K = B` and `E = none`.
* **`lemma_5_1_large_bag`**: the `|B| > R` branch taking a `SurfaceResult` on the extracted wall
  `W`, using Lemmas 6.1 and 7.1, proving `|Y| ≤ s ≤ ρ` via the `2Q - 2` interior columns and
  `lean_side`, and returning `K = K₀ ∪ Y` with the almost embedding `E'` of `J⟨K ∪ X⟩ + K_X`.
-/

namespace MinorDecomp

open scoped BigOperators

/-! ## Paper constants -/

@[expose] public section

/-- Neighbourhood bound off `K₀`: `ρ = 3σ + 3`. -/
def splitRho (σ : ℕ) : ℕ := 3 * σ + 3

/-- Rooted grid side: `g = 2Q`. -/
def splitG (Q : ℕ) : ℕ := 2 * Q

/-- Unrooted grid threshold: `a = 6144 g^4`. -/
def splitA (Q : ℕ) : ℕ := 6144 * (splitG Q) ^ 4

/-- Leanness parameter: `h = max (ρ + 1) (30 b_pl(a^2) + 3)`. -/
def splitH (σ Q : ℕ) : ℕ :=
  max (splitRho σ + 1) (30 * planarForcingBound ((splitA Q) * (splitA Q)) + 3)

/-- Adhesion / component-neighbourhood bound: `R = 3h`. -/
def splitR (σ Q : ℕ) : ℕ := 3 * splitH σ Q

/-- Output bound `β` covering both the small-bag order `7 R` and Lemma 7.1's almost-embedding
bounds (`a ≤ 4σ + 3 + 6R`, `b ≤ σ`, `w = 2σ + 1`, genus `≤ σ`). -/
def splitBeta (σ Q : ℕ) : ℕ :=
  let R := splitR σ Q
  let aMax := 4 * σ + 3 + 6 * R
  max (7 * R) (aMax + (aMax + 3 * σ) * (2 * σ + 1))

end

/-! ## Helper lemmas on connected sets, weights, and torso edge lists -/

/-- A connected set `U ⊆ V(J)` that avoids `J.openNbr C` and contains at least one vertex outside
`C` is completely disjoint from `C`. -/
private lemma connected_disjoint_of_avoid_openNbr {J : Graph} (hJ : J.IsValid)
    {C : Finset ℕ} {U : Set ℕ} (hU : J.IsConnectedSet U)
    (havoid : ∀ u ∈ U, u ∉ J.openNbr C) (hout : ∃ u₀ ∈ U, u₀ ∉ C) :
    ∀ u ∈ U, u ∉ C := by
  obtain ⟨u₀, hu₀U, hu₀C⟩ := hout
  intro u huU
  obtain ⟨p⟩ := hU.preconnected ⟨u₀, hu₀U⟩ ⟨u, huU⟩
  have hwalk : ∀ {a b : {v // v ∈ U}} (r : (J.adj.induce U).Walk a b), a.1 ∉ C → b.1 ∉ C := by
    intro a b r
    induction r with
    | nil => exact id
    | @cons a c d hac r' ihr' =>
      intro haC
      apply ihr'
      intro hcC
      exact havoid a.1 a.2 (Graph.mem_openNbr.mpr ⟨(hJ.adj_lt hac).1, haC, c.1, hcC, hac.symm⟩)
  exact hwalk p hu₀C

/-- Sum of `weights.getD u 0` over `Finset.range weights.length` equals `weights.sum`. -/
private lemma sum_range_getD_eq_sum (weights : List ℕ) :
    ∑ u ∈ Finset.range weights.length, weights.getD u 0 = weights.sum := by
  induction weights with
  | nil => simp
  | cons a xs ih =>
    rw [List.length_cons, Finset.sum_range_succ', List.sum_cons, add_comm]
    have h0 : (a :: xs).getD 0 0 = a := rfl
    have hs : ∀ i, (a :: xs).getD (i + 1) 0 = xs.getD i 0 := fun _ => rfl
    simp only [h0, hs, ih]

/-- Every component `J.compOff K v hv` is connected in `J`. -/
private lemma compOff_isConnectedSet {J : Graph} {K : Finset ℕ} {v : ℕ} (hv : v < J.n ∧ v ∉ K) :
    J.IsConnectedSet (J.compOff K v hv : Set ℕ) := by
  have hv_mem : v ∈ J.compOff K v hv := J.self_mem_compOff hv
  have hto_v : ∀ u : {x // x ∈ (J.compOff K v hv : Set ℕ)},
      (J.adj.induce (J.compOff K v hv : Set ℕ)).Reachable ⟨v, Finset.mem_coe.mpr hv_mem⟩ u := by
    rintro ⟨u, hu⟩
    obtain ⟨hu', ⟨p⟩⟩ := J.mem_compOff_iff.mp (Finset.mem_coe.mp hu)
    have hlift : ∀ {a b : {x : ℕ // x < J.n ∧ x ∉ K}}
        (r : (J.adj.induce {x : ℕ | x < J.n ∧ x ∉ K}).Walk a b)
        (ha : a.1 ∈ J.compOff K v hv),
        ∃ hr : b.1 ∈ J.compOff K v hv,
          (J.adj.induce (J.compOff K v hv : Set ℕ)).Reachable
            ⟨a.1, Finset.mem_coe.mpr ha⟩ ⟨b.1, Finset.mem_coe.mpr hr⟩ := by
      intro a b r
      induction r with
      | nil => intro ha; exact ⟨ha, SimpleGraph.Reachable.refl _⟩
      | @cons a c d hac r' ihr' =>
        intro ha
        obtain ⟨_, hr_va⟩ := J.mem_compOff_iff.mp ha
        have hstep1 : (J.adj.induce {x : ℕ | x < J.n ∧ x ∉ K}).Adj a c := hac
        have hc_mem : c.1 ∈ J.compOff K v hv :=
          J.mem_compOff_iff.mpr ⟨c.2, hr_va.trans hstep1.reachable⟩
        obtain ⟨hd_mem, hr_cd⟩ := ihr' hc_mem
        have hstep2 : (J.adj.induce (J.compOff K v hv : Set ℕ)).Adj
            ⟨a.1, Finset.mem_coe.mpr ha⟩ ⟨c.1, Finset.mem_coe.mpr hc_mem⟩ := hac
        exact ⟨hd_mem, hstep2.reachable.trans hr_cd⟩
    obtain ⟨_, hr⟩ := hlift p hv_mem
    exact hr
  exact {
    nonempty := ⟨⟨v, Finset.mem_coe.mpr hv_mem⟩⟩
    preconnected := fun x y => (hto_v x).symm.trans (hto_v y) }

/-- A component `C = J.compOff K v hv` of `J - K` induces the graph separation
`(C ∪ J.openNbr C, Finset.range J.n \ C)` with intersection `J.openNbr C`. -/
private lemma compOff_isSeparation {J : Graph} (_hJ : J.IsValid) {K : Finset ℕ}
    {v : ℕ} (hv : v < J.n ∧ v ∉ K) :
    let C := J.compOff K v hv
    let T := J.openNbr C
    J.IsSeparation (C ∪ T) (Finset.range J.n \ C) ∧
      (C ∪ T) ∩ (Finset.range J.n \ C) = T := by
  intro C T
  have hC_sub : C ⊆ Finset.range J.n := fun u hu => Finset.mem_range.mpr (J.compOff_mem_lt_and_notMem hu).1
  have hT_sub : T ⊆ Finset.range J.n := fun u hu => Finset.mem_range.mpr (Graph.mem_openNbr.mp hu).1
  have hT_disj : Disjoint T C := Finset.disjoint_left.mpr fun u huT => (Graph.mem_openNbr.mp huT).2.1
  have hinter : (C ∪ T) ∩ (Finset.range J.n \ C) = T := by
    ext u; simp only [Finset.mem_inter, Finset.mem_union, Finset.mem_sdiff]
    constructor
    · rintro ⟨huC | huT, _, hunC⟩
      · exact absurd huC hunC
      · exact huT
    · intro huT
      exact ⟨Or.inr huT, hT_sub huT, Finset.disjoint_left.mp hT_disj huT⟩
  refine ⟨⟨?_, ?_⟩, hinter⟩
  · ext u; simp only [Finset.mem_union, Finset.mem_sdiff]
    constructor
    · rintro ((huC | huT) | ⟨huR, _⟩)
      · exact hC_sub huC
      · exact hT_sub huT
      · exact huR
    · intro huR
      by_cases huC : u ∈ C
      · exact Or.inl (Or.inl huC)
      · exact Or.inr ⟨huR, huC⟩
  · intro a ha b hb hadj
    have haCT := (Finset.mem_sdiff.mp ha).1
    have ha_notR := (Finset.mem_sdiff.mp ha).2
    have hbR := (Finset.mem_sdiff.mp hb).1
    have hb_notCT := (Finset.mem_sdiff.mp hb).2
    have haC : a ∈ C := by
      rcases Finset.mem_union.mp haCT with h | h
      · exact h
      · exact absurd (Finset.mem_sdiff.mpr ⟨hT_sub h, Finset.disjoint_left.mp hT_disj h⟩) ha_notR
    have hb_notC : b ∉ C := fun h => hb_notCT (Finset.mem_union_left _ h)
    have hb_lt : b < J.n := Finset.mem_range.mp (Finset.mem_sdiff.mp hbR).1
    exact hb_notCT (Finset.mem_union_right _ (Graph.mem_openNbr.mpr ⟨hb_lt, hb_notC, a, haC, hadj⟩))

/-- At most one connected component `C` of `J - K` can have strictly more than half the total
weight `weights.sum`. -/
private lemma compOff_heavy_unique {J : Graph} {K : Finset ℕ} {weights : List ℕ}
    (hwt : weights.length = J.n)
    {v₁ v₂ : ℕ} (hv₁ : v₁ < J.n ∧ v₁ ∉ K) (hv₂ : v₂ < J.n ∧ v₂ ∉ K)
    (h1 : weights.sum < 2 * ∑ u ∈ J.compOff K v₁ hv₁, weights.getD u 0)
    (h2 : weights.sum < 2 * ∑ u ∈ J.compOff K v₂ hv₂, weights.getD u 0) :
    J.compOff K v₁ hv₁ = J.compOff K v₂ hv₂ := by
  by_contra hne
  have hdisj : Disjoint (J.compOff K v₁ hv₁) (J.compOff K v₂ hv₂) := by
    refine Finset.disjoint_left.mpr fun u hu1 hu2 => hne ?_
    have hu := J.compOff_mem_lt_and_notMem hu1
    exact (J.compOff_eq_of_mem hu hu1).symm.trans (J.compOff_eq_of_mem hu hu2)
  have hsub : J.compOff K v₁ hv₁ ∪ J.compOff K v₂ hv₂ ⊆ Finset.range weights.length := by
    rw [hwt]
    refine Finset.union_subset (fun u hu => Finset.mem_range.mpr (J.compOff_mem_lt_and_notMem hu).1)
      (fun u hu => Finset.mem_range.mpr (J.compOff_mem_lt_and_notMem hu).1)
  have hle : ∑ u ∈ J.compOff K v₁ hv₁ ∪ J.compOff K v₂ hv₂, weights.getD u 0 ≤ weights.sum := by
    rw [← sum_range_getD_eq_sum weights]
    exact Finset.sum_le_sum_of_subset hsub
  rw [Finset.sum_union hdisj] at hle
  wr_omega

/-! ## Step 1 of Lemma 5.1: `RootedMinor` hit guarantee when `|B| > R` -/

public section

/-- **Guaranteed hit for `RootedMinor` in Lemma 5.1:**
Given an `h`-lean decomposition `D_lean` of `J` (`h = splitH σ Q`), a bag `B = D_lean.bag t₀`,
and a duplicate-free list `Z` of `3 * h` vertices inside `B`, `topRowGridAllowed (splitG Q) Z.length`
contains a row `R` that admits a valid `RowWitness` in `J`. -/
theorem exists_topRowGridAllowed_hit {J : Graph} (hJ : J.IsValid) {σ Q : ℕ} (hQ : 1 ≤ Q)
    {D_lean : TreeDecomp} (hlean : D_lean.IsLean J (splitH σ Q)) (t₀ : Fin D_lean.k)
    {Z : List ℕ} (hZ_nd : Z.Nodup) (hZ_sub : Z.toFinset ⊆ D_lean.bag t₀)
    (hZ_len : Z.length = splitR σ Q) :
    ∃ (R : ConcreteRow) (_ : R ∈ topRowGridAllowed (splitG Q) Z.length)
      (W : RowWitness), W.IsValid J Z R := by
  have hg2 : 2 ≤ splitG Q := by unfold splitG; wr_omega
  have hZ_range : Z.toFinset ⊆ Finset.range J.n := fun v hv =>
    Finset.mem_range.mpr (hlean.1.2.2.2.2.1 t₀ v (hZ_sub hv))
  rcases claim_5_D hJ hZ_range hg2 with ⟨M, hM, htop⟩ | ⟨U, D, hZU, hUr, hD, hOm, hbag⟩
  · obtain ⟨R, hR_mem, hR_val, ⟨M_row⟩⟩ :=
      exists_topRowGridAllowed_of_minorModel hZ_nd (by wr_omega) hM htop
    obtain ⟨W, hW⟩ := RowWitness.exists_of_rowModel hZ_nd hR_val M_row
    exact ⟨R, hR_mem, W, hW⟩
  · -- Contradiction with `balancing_marked`!
    exfalso
    have hne : Nonempty (Fin D.k) := hD.2.2.1.connected.nonempty
    let owner : ℕ → Fin D.k := fun v =>
      if hv : v ∈ U then (hD.2.2.2.2.2.1 v hv).choose else hne.some
    have hown : D.IsWeightOwnerOn U owner := fun v hv => by
      simp only [owner, hv, ↓reduceDIte]; exact (hD.2.2.2.2.2.1 v hv).choose_spec
    obtain ⟨c, hc, _⟩ := exists_centroid_induced hD owner hown (markWt Z.toFinset)
    have hbal := balancing_marked hlean t₀ hZ_sub hZU hUr hD hOm hown hc
    have hZcard : Z.toFinset.card = 3 * splitH σ Q := by
      rw [List.toFinset_card_of_nodup hZ_nd, hZ_len]; rfl
    have hmin : splitH σ Q ≤ (D.bag c).card := by
      rw [hZcard] at hbal; wr_omega
    have hbag_c := hbag c.1 c.2
    have hlt : 30 * planarForcingBound ((6144 * (splitG Q) ^ 4) * (6144 * (splitG Q) ^ 4)) + 2 < splitH σ Q := by
      unfold splitH splitA; wr_omega
    wr_omega

private lemma centroid_component_weight_le {J : Graph} {D : TreeDecomp}
    (hTD : D.IsTreeDecomposition J) {owner : ℕ → Fin D.k} (hown : D.IsWeightOwner J owner)
    {wt : ℕ → ℕ} {c : Fin D.k} (hcent : D.IsCentroid J owner wt c)
    {C : Finset ℕ} (hC_sub : C ⊆ Finset.range J.n) (hdisj : Disjoint C (D.bag c))
    (hne : C.Nonempty) (hconn : (J.adj.induce (C : Set ℕ)).Connected) :
    2 * ∑ v ∈ C, wt v ≤ ∑ v ∈ Finset.range J.n, wt v := by
  have hedge : ∀ a ∈ Finset.range J.n, ∀ b ∈ Finset.range J.n, J.adj.Adj a b →
      ∃ t : Fin D.k, a ∈ D.bag t ∧ b ∈ D.bag t := by
    intro a _ b _ hab
    obtain ⟨_, e, he, hdir⟩ := hab
    obtain ⟨t, h1, h2⟩ := hTD.2.2.2.2.2.2.1 e he
    rcases hdir with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨t, h1, h2⟩
    · exact ⟨t, h2, h1⟩
  have hcov : ∀ v ∈ Finset.range J.n, ∃ t : Fin D.k, v ∈ D.bag t :=
    fun v hv => hTD.2.2.2.2.2.1 v (Finset.mem_range.mp hv)
  have hvc : ∀ v ∈ Finset.range J.n, (D.tree.induce {t : Fin D.k | v ∈ D.bag t}).Connected :=
    fun v hv => hTD.2.2.2.2.2.2.2 v (Finset.mem_range.mp hv)
  obtain ⟨_, _, _, hle⟩ := hcent.connected_outside_bag_weight_le hTD.2.2.1 hcov hedge hvc hown hC_sub hdisj hne hconn
  exact hle

/-! ## Step 2 of Lemma 5.1: Small centroid bag branch (`|B| ≤ R`) -/

/-- **Small-bag branch of Lemma 5.1:**
When the weighted centroid bag `B = D_lean.bag t₀` has order at most `R = splitR σ Q`, returning
`K = B` and `E = none` satisfies `SplitResult`. -/
theorem lemma_5_1_small_bag {H J : Graph} (hJ : J.IsValid)
    {X weights : List ℕ} (_hX_sub : X.toFinset ⊆ Finset.range J.n)
    (hwt_len : weights.length = J.n)
    {σ Q : ℕ} (hX_len : X.length ≤ 6 * splitR σ Q)
    {D_lean : TreeDecomp} (hTD : D_lean.IsTreeDecomposition J)
    {owner : ℕ → Fin D_lean.k} (hown : D_lean.IsWeightOwner J owner)
    {t₀ : Fin D_lean.k} (hcent : D_lean.IsCentroid J owner (fun u => weights.getD u 0) t₀)
    (hsmall : (D_lean.bag t₀).card ≤ splitR σ Q)
    {K : List ℕ} (hK_nd : K.Nodup) (hK_eq : K.toFinset = D_lean.bag t₀)
    {edges : List (ℕ × ℕ)}
    (hedges_nd : (edges.map fun e => s(e.1, e.2)).Nodup)
    (hedges_ll : ∀ e ∈ edges, e.1 ≠ e.2)
    (hedges_adj : ∀ u v, (addClique (J.torso (K.toFinset ∪ X.toFinset)) X.toFinset).Adj u v ↔
      ∃ e ∈ edges, Joins e u v) :
    SplitResult H J X weights (splitR σ Q) (splitBeta σ Q) K edges none := by
  have hB_range : D_lean.bag t₀ ⊆ Finset.range J.n := fun v hv =>
    Finset.mem_range.mpr (hTD.2.2.2.2.1 t₀ v hv)
  have hwt_eq : ∑ u ∈ Finset.range J.n, weights.getD u 0 = weights.sum := by
    rw [← hwt_len]; exact sum_range_getD_eq_sum weights
  refine ⟨hK_nd, hK_eq ▸ hB_range, fun v hv => ?_, hedges_nd, hedges_ll, hedges_adj, ?_⟩
  · let C := J.compOff K.toFinset v hv
    have hC_sub : C ⊆ Finset.range J.n := fun u hu => Finset.mem_range.mpr (J.compOff_mem_lt_and_notMem hu).1
    have hC_disj : Disjoint C (D_lean.bag t₀) := Finset.disjoint_left.mpr fun u hu =>
      hK_eq ▸ (J.compOff_mem_lt_and_notMem hu).2
    have hC_ne : C.Nonempty := ⟨v, J.self_mem_compOff hv⟩
    have hC_conn : (J.adj.induce (C : Set ℕ)).Connected := compOff_isConnectedSet hv
    have hnbr_sub : J.openNbr C ⊆ D_lean.bag t₀ := by
      rw [← hK_eq, ← J.compOffNbr_eq_openNbr_compOff hJ hv]
      exact J.compOffNbr_subset hv
    have hnbr_le : (J.openNbr C).card ≤ splitR σ Q :=
      (Finset.card_le_card hnbr_sub).trans hsmall
    have hwt_half := centroid_component_weight_le hTD hown hcent hC_sub hC_disj hC_ne hC_conn
    exact ⟨hnbr_le, hwt_eq ▸ hwt_half⟩
  · have hX_card : X.toFinset.card ≤ 6 * splitR σ Q :=
      (List.toFinset_card_le X).trans hX_len
    have hU_le : (K.toFinset ∪ X.toFinset).card ≤ 7 * splitR σ Q := by
      calc (K.toFinset ∪ X.toFinset).card ≤ K.toFinset.card + X.toFinset.card := Finset.card_union_le _ _
        _ ≤ splitR σ Q + 6 * splitR σ Q := by rw [hK_eq]; wr_omega
        _ = 7 * splitR σ Q := by ring
    exact hU_le.trans (le_max_left _ _)

/-! ## Step 3 of Lemma 5.1: Large centroid bag branch (`|B| > R`) -/

/-- **Heavy-component `Y = B ∩ C` cardinality bound:**
Given `hlean : D_lean.IsLean J (splitH σ Q)`, a wall `W` with `Q` pairwise disjoint connected rows
and `2 * Q - 2` pairwise disjoint connected columns `Col` meeting `B = D_lean.bag t₀` and every
wall row, a set `K₀ ⊆ V(J)` whose off-components have `≤ ρ = 3σ + 3` neighbours, and `> 3σ + 3`
wall rows meeting `K₀`, any component `C` of `J - K₀` satisfies `(B ∩ C).card ≤ (J.openNbr C).card ≤ ρ`. -/
theorem lemma_5_1_Y_card_le {J : Graph} (hJ : J.IsValid) {σ Q : ℕ} (hQ : 3 * σ + 5 ≤ Q)
    {D_lean : TreeDecomp} (hlean : D_lean.IsLean J (splitH σ Q)) (t₀ : Fin D_lean.k)
    {W : LabelledWall} (hWQ : W.Q = Q)
    (hrows_disj : ∀ i₁ < Q, ∀ i₂ < Q, i₁ ≠ i₂ → ∀ v, v ∈ W.rowVerts i₁ → v ∉ W.rowVerts i₂)
    (hrow_conn : ∀ i < Q, J.IsConnectedSet (W.rowVerts i))
    {Col : Fin (2 * Q - 2) → Finset ℕ}
    (hCol_conn : ∀ j : Fin (2 * Q - 2), J.IsConnectedSet (Col j : Set ℕ))
    (hCol_disj : ∀ j₁ j₂ : Fin (2 * Q - 2), j₁ ≠ j₂ → Disjoint (Col j₁) (Col j₂))
    (hCol_B : ∀ j : Fin (2 * Q - 2), ∃ z ∈ D_lean.bag t₀, z ∈ Col j)
    (hCol_row : ∀ j : Fin (2 * Q - 2), ∀ i < Q, ∃ v ∈ Col j, v ∈ W.rowVerts i)
    {K₀ : Finset ℕ}
    (hK₀_rows : ∃ S : Finset ℕ, S ⊆ Finset.range Q ∧ 3 * σ + 3 < S.card ∧
      ∀ i ∈ S, ∃ v ∈ K₀, v ∈ W.rowVerts i)
    {v₀ : ℕ} (hv₀ : v₀ < J.n ∧ v₀ ∉ K₀)
    (hT_le : (J.openNbr (J.compOff K₀ v₀ hv₀)).card ≤ 3 * σ + 3) :
    (D_lean.bag t₀ ∩ J.compOff K₀ v₀ hv₀).card ≤ (J.openNbr (J.compOff K₀ v₀ hv₀)).card := by
  classical
  let C := J.compOff K₀ v₀ hv₀
  let T := J.openNbr C
  let s := T.card
  have hs_le : s ≤ 3 * σ + 3 := hT_le
  obtain ⟨S_rows, hS_range, hS_gt, hS_hit⟩ := hK₀_rows
  -- Step 1: Some row `i* ∈ S_rows` avoids `T` (pigeonhole over pairwise disjoint rows).
  have hrow_avoid : ∃ i ∈ S_rows, ∀ v ∈ W.rowVerts i, v ∉ T := by
    by_contra hall; push Not at hall
    let pickT (i : ℕ) : ℕ := if hi : i ∈ S_rows then (hall i hi).choose else 0
    have hpick_spec : ∀ i (hi : i ∈ S_rows), pickT i ∈ W.rowVerts i ∧ pickT i ∈ T := fun i hi => by
      simp only [pickT, hi, ↓reduceDIte]; exact (hall i hi).choose_spec
    have hpick_inj : Set.InjOn pickT (S_rows : Set ℕ) := fun i₁ hi₁ i₂ hi₂ heq => by
      by_contra hne
      exact hrows_disj i₁ (Finset.mem_range.mp (hS_range hi₁))
        i₂ (Finset.mem_range.mp (hS_range hi₂)) hne (pickT i₁)
        (hpick_spec i₁ hi₁).1 (heq ▸ (hpick_spec i₂ hi₂).1)
    have hle : S_rows.card ≤ s := by
      calc S_rows.card = (S_rows.image pickT).card := (Finset.card_image_of_injOn hpick_inj).symm
        _ ≤ s := Finset.card_le_card fun v hv => by
          rcases Finset.mem_image.mp hv with ⟨i, hi, rfl⟩; exact (hpick_spec i hi).2
    wr_omega
  obtain ⟨i_star, hi_star_S, hi_star_avoid⟩ := hrow_avoid
  have hi_star_lt : i_star < Q := Finset.mem_range.mp (hS_range hi_star_S)
  obtain ⟨v_K, hvK_in, hvK_row⟩ := hS_hit i_star hi_star_S
  have hvK_notC : v_K ∉ C := fun h => (J.compOff_mem_lt_and_notMem h).2 hvK_in
  have hrow_notC : ∀ v ∈ W.rowVerts i_star, v ∉ C :=
    connected_disjoint_of_avoid_openNbr hJ (hrow_conn i_star hi_star_lt) hi_star_avoid
      ⟨v_K, hvK_row, hvK_notC⟩
  -- Step 2: Among the `2 * Q - 2` pairwise disjoint columns `Col j`, at most `s` meet `T`,
  -- leaving `≥ 2 * Q - 2 - s > s` columns avoiding `T`, hence avoiding `C`!
  let hitCols := Finset.univ.filter fun j : Fin (2 * Q - 2) => (Col j ∩ T).Nonempty
  let freeCols := Finset.univ.filter fun j : Fin (2 * Q - 2) => Disjoint (Col j) T
  have hhit_le : hitCols.card ≤ s := by
    let pickC (j : Fin (2 * Q - 2)) : ℕ :=
      if hj : j ∈ hitCols then (Finset.mem_filter.mp hj).2.choose else 0
    have hpc_spec : ∀ j (hj : j ∈ hitCols), pickC j ∈ Col j ∧ pickC j ∈ T := fun j hj => by
      simp only [pickC, hj, ↓reduceDIte]
      exact Finset.mem_inter.mp (Finset.mem_filter.mp hj).2.choose_spec
    have hpc_inj : Set.InjOn pickC (hitCols : Set (Fin (2 * Q - 2))) := fun j₁ hj₁ j₂ hj₂ heq => by
      by_contra hne
      exact Finset.disjoint_left.mp (hCol_disj j₁ j₂ hne) (hpc_spec j₁ hj₁).1 (heq ▸ (hpc_spec j₂ hj₂).1)
    calc hitCols.card = (hitCols.image pickC).card := (Finset.card_image_of_injOn hpc_inj).symm
      _ ≤ s := Finset.card_le_card fun v hv => by
        rcases Finset.mem_image.mp hv with ⟨j, hj, rfl⟩; exact (hpc_spec j hj).2
  have hfree_gt : s < freeCols.card := by
    have hun : hitCols ∪ freeCols = Finset.univ := by
      ext j; simp only [hitCols, freeCols, Finset.mem_union, Finset.mem_filter, Finset.mem_univ,
        true_and, Finset.disjoint_iff_inter_eq_empty, Finset.nonempty_iff_ne_empty]
      tauto
    have hdis : Disjoint hitCols freeCols := Finset.disjoint_left.mpr fun j h1 h2 => by
      have hne := (Finset.mem_filter.mp h1).2
      have hdj := (Finset.mem_filter.mp h2).2
      rw [Finset.disjoint_iff_inter_eq_empty] at hdj
      exact hne.ne_empty hdj
    have hsum : hitCols.card + freeCols.card = 2 * Q - 2 := by
      rw [← Finset.card_union_of_disjoint hdis, hun, Finset.card_univ, Fintype.card_fin]
    wr_omega
  -- Each `j ∈ freeCols` gives a distinct vertex `z_j ∈ B \ C`!
  choose zOf hzOf_B hzOf_Col using hCol_B
  have hzOf_inj : Function.Injective zOf := fun j₁ j₂ heq => by
    by_contra hne
    exact Finset.disjoint_left.mp (hCol_disj j₁ j₂ hne) (hzOf_Col j₁) (heq ▸ hzOf_Col j₂)
  have hzOf_out : ∀ j ∈ freeCols, zOf j ∈ D_lean.bag t₀ ∩ (Finset.range J.n \ C) := by
    intro j hj
    have hdj : Disjoint (Col j) T := (Finset.mem_filter.mp hj).2
    obtain ⟨v_r, hvr_Col, hvr_row⟩ := hCol_row j i_star hi_star_lt
    have hcol_notC : ∀ u ∈ (Col j : Set ℕ), u ∉ C :=
      connected_disjoint_of_avoid_openNbr hJ (hCol_conn j)
        (fun u hu => Finset.disjoint_left.mp hdj (Finset.mem_coe.mp hu))
        ⟨v_r, Finset.mem_coe.mpr hvr_Col, hrow_notC v_r hvr_row⟩
    exact Finset.mem_inter.mpr ⟨hzOf_B j,
      Finset.mem_sdiff.mpr ⟨Finset.mem_range.mpr (hlean.1.2.2.2.2.1 t₀ _ (hzOf_B j)),
        hcol_notC _ (Finset.mem_coe.mpr (hzOf_Col j))⟩⟩
  have hBout_gt : s < (D_lean.bag t₀ ∩ (Finset.range J.n \ C)).card := by
    have h1 : freeCols.card ≤ (D_lean.bag t₀ ∩ (Finset.range J.n \ C)).card := by
      calc freeCols.card = (freeCols.image zOf).card := (Finset.card_image_of_injective _ hzOf_inj).symm
        _ ≤ _ := Finset.card_le_card fun v hv => by
          rcases Finset.mem_image.mp hv with ⟨j, hj, rfl⟩; exact hzOf_out j hj
    wr_omega
  -- Step 3: Apply `lean_side` to the separation `(C ∪ T, range J.n \ C)` of order `s < splitH σ Q`!
  obtain ⟨hsep, hinter⟩ := compOff_isSeparation hJ hv₀
  have hs_lt_h : ((C ∪ T) ∩ (Finset.range J.n \ C)).card < splitH σ Q := by
    rw [hinter]; unfold splitH splitRho; exact lt_of_le_of_lt hs_le (by wr_omega)
  have hside := lean_side hlean t₀ hsep hs_lt_h
  rw [hinter] at hside
  have hBC_le : (D_lean.bag t₀ ∩ C).card ≤ (D_lean.bag t₀ ∩ (C ∪ T)).card :=
    Finset.card_le_card (Finset.inter_subset_inter_left Finset.subset_union_left)
  change min (D_lean.bag t₀ ∩ (C ∪ T)).card (D_lean.bag t₀ ∩ (Finset.range J.n \ C)).card ≤ s at hside
  change (D_lean.bag t₀ ∩ C).card ≤ s
  rcases min_le_iff.mp hside with h1 | h2 <;> wr_omega

/-- **Large-bag branch of Lemma 5.1:**
Given a `SurfaceResult` on a wall `W` with `Q` pairwise disjoint connected rows and `2 * Q - 2`
columns meeting the centroid bag `B = D_lean.bag t₀`, any `K₀` and `Y` chosen as in Lemma 5.1
(`Y = B ∩ C` for the unique heavy component `C` of `J - K₀`, or `Y = ∅` if none exists) and any
almost embedding `E'` of `addClique (J.torso (K₀ ∪ Y ∪ X)) X` produced by Lemma 7.1 satisfy
`SplitResult`. -/
theorem lemma_5_1_large_bag {H J : Graph} (hJ : J.IsValid)
    {X weights : List ℕ} (_hX_sub : X.toFinset ⊆ Finset.range J.n)
    (hwt_len : weights.length = J.n)
    {σ Q : ℕ} (hσ : 10 ≤ σ) (hQ : 3 * σ + 5 ≤ Q)
    (hX_len : X.length ≤ 6 * splitR σ Q)
    {D_lean : TreeDecomp} (hlean : D_lean.IsLean J (splitH σ Q))
    {owner : ℕ → Fin D_lean.k} (hown : D_lean.IsWeightOwner J owner)
    {t₀ : Fin D_lean.k} (hcent : D_lean.IsCentroid J owner (fun u => weights.getD u 0) t₀)
    {W : LabelledWall}
    (hrows_disj : ∀ i₁ < Q, ∀ i₂ < Q, i₁ ≠ i₂ → ∀ v, v ∈ W.rowVerts i₁ → v ∉ W.rowVerts i₂)
    (hrow_conn : ∀ i < Q, J.IsConnectedSet (W.rowVerts i))
    {Col : Fin (2 * Q - 2) → Finset ℕ}
    (hCol_conn : ∀ j : Fin (2 * Q - 2), J.IsConnectedSet (Col j : Set ℕ))
    (hCol_disj : ∀ j₁ j₂ : Fin (2 * Q - 2), j₁ ≠ j₂ → Disjoint (Col j₁) (Col j₂))
    (hCol_B : ∀ j : Fin (2 * Q - 2), ∃ z ∈ D_lean.bag t₀, z ∈ Col j)
    (hCol_row : ∀ j : Fin (2 * Q - 2), ∀ i < Q, ∃ v ∈ Col j, v ∈ W.rowVerts i)
    {A : List ℕ} {R_surf : SurfaceRendition}
    (hSurf : SurfaceResult H J W σ A R_surf) (hWQ : W.Q = Q)
    {K₀ : Finset ℕ} (_hAK₀ : A.toFinset ⊆ K₀) (hK₀V : K₀ ⊆ Finset.range J.n)
    (hK₀_nodes : ∀ v, R_surf.map.IsNode v → v ∈ K₀)
    (hK₀_nbr : ∀ (w : ℕ) (hw : w < J.n ∧ w ∉ K₀), (J.compOffNbr K₀ w hw).card ≤ 3 * σ + 3)
    {Y : Finset ℕ}
    (hY_spec :
      (∃ (w : ℕ) (hw : w < J.n ∧ w ∉ K₀),
        weights.sum < 2 * ∑ u ∈ J.compOff K₀ w hw, weights.getD u 0 ∧
        Y = D_lean.bag t₀ ∩ J.compOff K₀ w hw) ∨
      ((∀ (w : ℕ) (hw : w < J.n ∧ w ∉ K₀),
        2 * ∑ u ∈ J.compOff K₀ w hw, weights.getD u 0 ≤ weights.sum) ∧ Y = ∅))
    {K : List ℕ} (hK_nd : K.Nodup) (hK_eq : K.toFinset = K₀ ∪ Y)
    {edges : List (ℕ × ℕ)}
    (hedges_nd : (edges.map fun e => s(e.1, e.2)).Nodup)
    (hedges_ll : ∀ e ∈ edges, e.1 ≠ e.2)
    (hedges_adj : ∀ u v, (addClique (J.torso (K.toFinset ∪ X.toFinset)) X.toFinset).Adj u v ↔
      ∃ e ∈ edges, Joins e u v)
    {E' : AlmostEmbedding}
    (hE'_ae : E'.IsAlmostEmbedding (addClique (J.torso (K.toFinset ∪ X.toFinset)) X.toFinset)
      (K.toFinset ∪ X.toFinset))
    (hE'_chi : E'.map.eulerChar = R_surf.map.eulerChar)
    (hE'_ori : E'.map.IsOrientable ↔ R_surf.map.IsOrientable)
    (hE'_apex : E'.apex.toFinset.card ≤
      (A.toFinset ∪ (X.toFinset ∪ Y)).card +
        ((A.toFinset ∪ (X.toFinset ∪ Y)).card + 3 * σ) * (2 * σ + 1))
    (hE'_vort : E'.vortices.length ≤ σ)
    (hE'_bag : ∀ Wv ∈ E'.vortices, ∀ bag ∈ Wv.bags,
      bag.toFinset.card ≤ ((A.toFinset ∪ (X.toFinset ∪ Y)).card + 1) * (2 * σ + 1)) :
    SplitResult H J X weights (splitR σ Q) (splitBeta σ Q) K edges (some E') := by
  have hB_range : D_lean.bag t₀ ⊆ Finset.range J.n := fun v hv =>
    Finset.mem_range.mpr (hlean.1.2.2.2.2.1 t₀ v hv)
  have hwt_eq : ∑ u ∈ Finset.range J.n, weights.getD u 0 = weights.sum := by
    rw [← hwt_len]; exact sum_range_getD_eq_sum weights
  -- Extract `> 3σ + 3` wall rows hitting `K₀` from `SurfaceResult`.
  have hK₀_rows : ∃ S : Finset ℕ, S ⊆ Finset.range Q ∧ 3 * σ + 3 < S.card ∧
      ∀ i ∈ S, ∃ v ∈ K₀, v ∈ W.rowVerts i := by
    obtain ⟨S, hSr, hSc, hSh⟩ := hSurf.2.2.2.2.2.2.2.2.2
    refine ⟨S, hWQ ▸ hSr, hSc, fun i hi => ?_⟩
    obtain ⟨c, hc_ord, v, hv_port, hv_row⟩ := hSh i hi
    have hc_mem : c ∈ R_surf.cells := (List.mem_filter.mp hc_ord).1
    have hv_node : R_surf.map.IsNode v := hSurf.2.2.2.1.port_isNode hc_mem hv_port
    exact ⟨v, hK₀_nodes v hv_node, hv_row⟩
  have hY_sub_range : Y ⊆ Finset.range J.n := by
    rcases hY_spec with ⟨_, _, _, rfl⟩ | ⟨_, rfl⟩
    · exact Finset.inter_subset_left.trans hB_range
    · exact Finset.empty_subset _
  have hY_card : Y.card ≤ 3 * σ + 3 := by
    rcases hY_spec with ⟨w, hw, _, rfl⟩ | ⟨_, rfl⟩
    · have hT_le : (J.openNbr (J.compOff K₀ w hw)).card ≤ 3 * σ + 3 := by
        rw [← J.compOffNbr_eq_openNbr_compOff hJ hw]; exact hK₀_nbr w hw
      exact (lemma_5_1_Y_card_le hJ hQ hlean t₀ hWQ hrows_disj hrow_conn hCol_conn hCol_disj
        hCol_B hCol_row hK₀_rows hw hT_le).trans hT_le
    · simp
  have hrho_lt_h : 3 * σ + 3 < splitH σ Q := by unfold splitH splitRho; wr_omega
  refine ⟨hK_nd, hK_eq ▸ Finset.union_subset hK₀V hY_sub_range, fun v hv => ?_,
    hedges_nd, hedges_ll, hedges_adj, hE'_ae, ?_, ?_⟩
  · -- Component bounds for `C' = J.compOff K v hv`!
    let C' := J.compOff K.toFinset v hv
    have hv_notK₀ : v ∉ K₀ := fun h => hv.2 (hK_eq ▸ Finset.mem_union_left _ h)
    have hv₀ : v < J.n ∧ v ∉ K₀ := ⟨hv.1, hv_notK₀⟩
    let C₀ := J.compOff K₀ v hv₀
    have hC'_sub_C₀ : C' ⊆ C₀ := fun u hu => by
      obtain ⟨hu', ⟨p⟩⟩ := J.mem_compOff_iff.mp hu
      have hsub : ∀ z ∈ ({x : ℕ | x < J.n ∧ x ∉ K.toFinset} : Set ℕ), z < J.n ∧ z ∉ K₀ :=
        fun z hz => ⟨hz.1, fun h => hz.2 (hK_eq ▸ Finset.mem_union_left _ h)⟩
      let emb : (J.adj.induce {x : ℕ | x < J.n ∧ x ∉ K.toFinset}) →g
          (J.adj.induce {x : ℕ | x < J.n ∧ x ∉ K₀}) :=
        ⟨fun z => ⟨z.1, hsub z.1 z.2⟩, fun h => h⟩
      exact J.mem_compOff_iff.mpr ⟨hsub u hu', ⟨p.map emb⟩⟩
    rcases hY_spec with ⟨w, hw, hw_heavy, hY_eq⟩ | ⟨hall_light, hY_eq⟩
    · by_cases hsame : C₀ = J.compOff K₀ w hw
      · -- `C' ⊆ C₀ \ Y = C₀ \ B`: half-balanced by centroid, `openNbr C' ⊆ openNbr C₀ ∪ Y` (size `≤ 2ρ < R`)!
        have hC'_disj_B : Disjoint C' (D_lean.bag t₀) := Finset.disjoint_left.mpr fun u huC' huB => by
          have huY : u ∈ Y := hY_eq.symm ▸ Finset.mem_inter.mpr ⟨huB, hsame ▸ hC'_sub_C₀ huC'⟩
          exact (J.compOff_mem_lt_and_notMem huC').2 (hK_eq ▸ Finset.mem_union_right _ huY)
        have hC'_sub_range : C' ⊆ Finset.range J.n := fun u hu =>
          Finset.mem_range.mpr (J.compOff_mem_lt_and_notMem hu).1
        have hwt_half := centroid_component_weight_le hlean.1 hown hcent
          hC'_sub_range hC'_disj_B ⟨v, J.self_mem_compOff hv⟩ (compOff_isConnectedSet hv)
        have hnbr_sub : J.openNbr C' ⊆ J.openNbr C₀ ∪ Y := fun u hu => by
          have huK : u ∈ K.toFinset := by
            rw [← J.compOffNbr_eq_openNbr_compOff hJ hv] at hu
            exact J.compOffNbr_subset hv hu
          rw [hK_eq] at huK
          rcases Finset.mem_union.mp huK with huK₀ | huY
          · refine Finset.mem_union_left Y ?_
            rcases Graph.mem_openNbr.mp hu with ⟨hu_lt, _, a, haC', hau⟩
            refine Graph.mem_openNbr.mpr ⟨hu_lt, fun huC₀ => (J.compOff_mem_lt_and_notMem huC₀).2 huK₀,
              a, hC'_sub_C₀ haC', hau⟩
          · exact Finset.mem_union_right _ huY
        have hnbr_le : (J.openNbr C').card ≤ splitR σ Q := by
          have hT₀ : (J.openNbr C₀).card ≤ 3 * σ + 3 := by
            rw [← J.compOffNbr_eq_openNbr_compOff hJ hv₀]; exact hK₀_nbr v hv₀
          calc (J.openNbr C').card ≤ (J.openNbr C₀ ∪ Y).card := Finset.card_le_card hnbr_sub
            _ ≤ (J.openNbr C₀).card + Y.card := Finset.card_union_le _ _
            _ ≤ 3 * σ + 3 + (3 * σ + 3) := Nat.add_le_add hT₀ hY_card
            _ ≤ splitR σ Q := by unfold splitR; wr_omega
        exact ⟨hnbr_le, hwt_eq ▸ hwt_half⟩
      · -- `C₀ ≠ C_heavy`: `C₀` is disjoint from `C_heavy ⊇ Y`, so `C' = C₀`, light and `≤ ρ < R`!
        have hC₀_disj_Y : Disjoint C₀ Y := Finset.disjoint_left.mpr fun u huC₀ huY => by
          have huCw : u ∈ J.compOff K₀ w hw := (Finset.mem_inter.mp (hY_eq ▸ huY)).2
          have hu' := J.compOff_mem_lt_and_notMem huC₀
          exact hsame ((J.compOff_eq_of_mem hu' huC₀).symm.trans (J.compOff_eq_of_mem hu' huCw))
        have hC'_eq_C₀ : C' = C₀ := Finset.Subset.antisymm hC'_sub_C₀ fun u hu => by
          obtain ⟨hu', ⟨p⟩⟩ := J.mem_compOff_iff.mp hu
          have hwalk_sub : ∀ {a b : {x : ℕ // x < J.n ∧ x ∉ K₀}}
              (r : (J.adj.induce {x : ℕ | x < J.n ∧ x ∉ K₀}).Walk a b)
              (ha : a.1 ∈ C₀),
              ∃ hb : b.1 < J.n ∧ b.1 ∉ K.toFinset,
                (J.adj.induce {x : ℕ | x < J.n ∧ x ∉ K.toFinset}).Reachable
                  ⟨a.1, a.2.1, fun h =>
                    (Finset.mem_union.mp (hK_eq ▸ h)).elim a.2.2 (Finset.disjoint_left.mp hC₀_disj_Y ha)⟩
                  ⟨b.1, hb⟩ := by
            intro a b r
            induction r with
            | nil => intro ha; exact ⟨_, SimpleGraph.Reachable.refl _⟩
            | @cons a c d hac r' ihr' =>
              intro haC₀
              obtain ⟨_, hr_va⟩ := J.mem_compOff_iff.mp haC₀
              have hstep1 : (J.adj.induce {x : ℕ | x < J.n ∧ x ∉ K₀}).Adj a c := hac
              have hcC₀ : c.1 ∈ C₀ := J.mem_compOff_iff.mpr ⟨c.2, hr_va.trans hstep1.reachable⟩
              obtain ⟨hd, hr_cd⟩ := ihr' hcC₀
              have hstep2 : (J.adj.induce {x : ℕ | x < J.n ∧ x ∉ K.toFinset}).Adj
                  ⟨a.1, a.2.1, fun h => (Finset.mem_union.mp (hK_eq ▸ h)).elim a.2.2
                    (Finset.disjoint_left.mp hC₀_disj_Y haC₀)⟩
                  ⟨c.1, c.2.1, fun h => (Finset.mem_union.mp (hK_eq ▸ h)).elim c.2.2
                    (Finset.disjoint_left.mp hC₀_disj_Y hcC₀)⟩ := hac
              exact ⟨hd, hstep2.reachable.trans hr_cd⟩
          obtain ⟨huK, hr⟩ := hwalk_sub p (J.self_mem_compOff hv₀)
          exact J.mem_compOff_iff.mpr ⟨huK, hr⟩
        change (J.openNbr C').card ≤ splitR σ Q ∧ 2 * ∑ u ∈ C', weights.getD u 0 ≤ weights.sum
        rw [hC'_eq_C₀]
        have hnbr_le : (J.openNbr C₀).card ≤ splitR σ Q := by
          rw [← J.compOffNbr_eq_openNbr_compOff hJ hv₀]
          have := hK₀_nbr v hv₀; unfold splitR; wr_omega
        have hlight : 2 * ∑ u ∈ C₀, weights.getD u 0 ≤ weights.sum := by
          by_contra hheavy; push Not at hheavy
          exact hsame (compOff_heavy_unique hwt_len hv₀ hw hheavy hw_heavy)
        exact ⟨hnbr_le, hlight⟩
    · -- `Y = ∅`, so `K.toFinset = K₀` and `C' = C₀`!
      have hK_eq₀ : K.toFinset = K₀ := by rw [hK_eq, hY_eq, Finset.union_empty]
      have hC'_eq : C' = C₀ := by
        ext u; simp only [C', C₀, Graph.mem_compOff_iff, hK_eq₀]
      change (J.openNbr C').card ≤ splitR σ Q ∧ 2 * ∑ u ∈ C', weights.getD u 0 ≤ weights.sum
      rw [hC'_eq]
      have hnbr_le : (J.openNbr C₀).card ≤ splitR σ Q := by
        rw [← J.compOffNbr_eq_openNbr_compOff hJ hv₀]
        have := hK₀_nbr v hv₀; unfold splitR; wr_omega
      exact ⟨hnbr_le, hall_light v hv₀⟩
  · -- Verify `E'.BoundedBy (splitBeta σ Q)`!
    let aMax := 4 * σ + 3 + 6 * splitR σ Q
    have ha_le : (A.toFinset ∪ (X.toFinset ∪ Y)).card ≤ aMax := by
      have hA_le : A.toFinset.card ≤ σ := hSurf.2.2.1
      have hX_le : X.toFinset.card ≤ 6 * splitR σ Q := (List.toFinset_card_le X).trans hX_len
      calc (A.toFinset ∪ (X.toFinset ∪ Y)).card
          ≤ A.toFinset.card + (X.toFinset ∪ Y).card := Finset.card_union_le _ _
        _ ≤ A.toFinset.card + (X.toFinset.card + Y.card) := Nat.add_le_add_left (Finset.card_union_le _ _) _
        _ ≤ σ + (6 * splitR σ Q + (3 * σ + 3)) := by wr_omega
        _ = aMax := by dsimp [aMax]; wr_omega
    have hbeta_ge : aMax + (aMax + 3 * σ) * (2 * σ + 1) ≤ splitBeta σ Q := le_max_right _ _
    have hσ_le : σ ≤ splitBeta σ Q := by
      have : σ ≤ aMax := by dsimp [aMax]; wr_omega
      wr_omega
    refine ⟨?_, ?_, hE'_vort.trans hσ_le, fun Wv hWv bag hbag => ?_⟩
    · calc E'.apex.toFinset.card
          ≤ (A.toFinset ∪ (X.toFinset ∪ Y)).card +
              ((A.toFinset ∪ (X.toFinset ∪ Y)).card + 3 * σ) * (2 * σ + 1) := hE'_apex
        _ ≤ aMax + (aMax + 3 * σ) * (2 * σ + 1) :=
            Nat.add_le_add ha_le (Nat.mul_le_mul_right _ (Nat.add_le_add_right ha_le _))
        _ ≤ splitBeta σ Q := hbeta_ge
    · have hg_le : 2 - R_surf.map.eulerChar ≤ (σ : ℤ) := hSurf.2.2.2.2.2.2.1
      rw [hE'_chi]
      exact hg_le.trans (by exact_mod_cast hσ_le)
    · calc bag.toFinset.card
          ≤ ((A.toFinset ∪ (X.toFinset ∪ Y)).card + 1) * (2 * σ + 1) := hE'_bag Wv hWv bag hbag
        _ ≤ (aMax + 3 * σ) * (2 * σ + 1) := Nat.mul_le_mul_right _ (by wr_omega)
        _ ≤ splitBeta σ Q := by wr_omega
  · -- Surface excludes `H`!
    intro hemb
    obtain ⟨M, hMc, hMchi, hMori, hrest⟩ := hemb
    exact hSurf.2.2.2.2.2.2.2.2.1 ⟨M, hMc, hMchi.trans hE'_chi, hMori.trans hE'_ori, hrest⟩

end

end MinorDecomp
