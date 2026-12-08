module

public import MinorDecomp.Lean.TDToSBDSplitOne
public import MinorDecomp.Lean.TDToSBDStep
public import MinorDecomp.Lean.TDToSBDStar
import MinorDecomp.Wram.FastArithHook

/-!
# The facts behind the split loop of Main Lemma 4.2

The split loop of the builder visits the places of `ord` from the last to the first and splits
the center at each branching node `b ≠ c` (`starTreeInv_split`). This file proves what the
loop needs besides that step.

* **The degree of the center.** The items that hang at the center (`topSet`) number `N` at the
  start and at least three at the end (`three_le_card_kidsF`). A split replaces the at least two
  children of `b` by `b`, so the count only goes down, and before each split at least two items
  at the center are not children of `b` (`card_topSet_split`, `three_le_card_topSet`). This is
  the condition `|C| + 2 ≤ deg(t)` of Lemma 8.2.
* **The size of an arena edge.** At the center, the arena edge of a top item `i` has as many
  vertices as the boundary of the leaves of `i` (`arena_inc_card`).
* **The child items of `b`, read from the bucket of `b`** (`slotItems`, `mem_slotItems`).
* **The work of all splits.** `remW c g j` adds `g b` over the nodes `b` split at the places
  before `j`. Over all places it is a sum over the split nodes (`remW_k`), and the children of
  different nodes are different items, so the sizes add up to at most `N + |V(T)|` children
  (`remW_kids_le`) and `2N + |V(T)| a` boundary vertices when each adhesion of `T` has at most
  `a` vertices (`remW_wB_le`).
-/

public section

open Finset

namespace MinorDecomp

namespace LeafCtx

variable {X : LeafCtx} {z c : Fin X.D.k}

/-! ## The items at the center -/

variable (X) in
/-- The items that hang at the center once the program has passed place `j` of `ord`. -/
@[expose] noncomputable def topSet (z c : Fin X.D.k) (j : ℕ) : Finset (ℕ ⊕ Fin X.D.k) := by
  classical exact X.items.filter (X.IsTop z c j)

private lemma mem_topSet {j : ℕ} {i : ℕ ⊕ Fin X.D.k} : i ∈ X.topSet z c j ↔ X.IsTop z c j i := by
  classical
  simp only [topSet, mem_filter, and_iff_right_iff_imp]
  exact fun h => X.mem_items.mpr h.1

private lemma kidsI_subset_topSet (hC : X.IsCenter z c) {b : Fin X.D.k} (hb : X.IsBr b) (hbc : b ≠ c)
    {j : ℕ} (hj : X.ord.idxOf b.1 = j) : X.kidsI b ⊆ X.topSet z c (j + 1) := fun _i hi =>
  mem_topSet.mpr (X.isTop_of_isParI hC hb hbc hj (X.mem_kidsI.mp hi))

lemma card_topSet_split (hC : X.IsCenter z c) {b : Fin X.D.k} (hb : X.IsBr b) (hbc : b ≠ c)
    {j : ℕ} (hj : X.ord.idxOf b.1 = j) :
    (X.topSet z c j).card + (X.kidsI b).card = (X.topSet z c (j + 1)).card + 1 := by
  classical
  have hsub := X.kidsI_subset_topSet hC hb hbc hj
  have hnot : (.inr b : ℕ ⊕ Fin X.D.k) ∉ X.topSet z c (j + 1) := fun h => by
    have := ((mem_topSet.mp h).2.2.1 b rfl).2.2
    wr_omega
  have heq : X.topSet z c j = insert (.inr b) (X.topSet z c (j + 1) \ X.kidsI b) := by
    ext i
    rw [mem_topSet, X.isTop_split hC hb hbc hj, mem_insert, mem_sdiff, mem_topSet, X.mem_kidsI]
    tauto
  rw [heq, card_insert_of_notMem (fun h => hnot (mem_sdiff.mp h).1), card_sdiff_of_subset hsub]
  have := card_le_card hsub
  wr_omega

lemma topSet_skip {b : Fin X.D.k} (hb : ¬ (X.IsBr b ∧ b ≠ c)) {j : ℕ}
    (hj : X.ord.idxOf b.1 = j) : X.topSet z c j = X.topSet z c (j + 1) := by
  ext i
  rw [mem_topSet, mem_topSet, X.isTop_skip hb hj]

lemma card_topSet_init {j : ℕ} (hj : X.D.k ≤ j) : (X.topSet z c j).card = X.N := by
  classical
  have : X.topSet z c j = (range X.N).map ⟨Sum.inl, Sum.inl_injective⟩ := by
    ext i
    rw [mem_topSet, X.isTop_init hj, mem_map]
    constructor
    · rintro ⟨e, he, rfl⟩; exact ⟨e, mem_range.mpr he, rfl⟩
    · rintro ⟨e, he, rfl⟩; exact ⟨e, mem_range.mp he, rfl⟩
  rw [this, card_map, card_range]

private lemma topSet_zero (hC : X.IsCenter z c) : X.topSet z c 0 = X.kidsF z c c := by
  ext i
  rw [mem_topSet, X.isTop_zero hC, X.mem_kidsF]

/-- The place `j` of `ord`, as a node. -/
@[expose] def ordNode (X : LeafCtx) {j : ℕ} (hj : j < X.D.k) : Fin X.D.k := ⟨X.ord.getD j 0, X.ordAt_lt hj⟩

lemma idxOf_ordNode {j : ℕ} (hj : j < X.D.k) : X.ord.idxOf (X.ordNode hj).1 = j :=
  X.hR.idxOf_getD hj

/-- The number of items at the center never goes up as the program moves to earlier places. -/
private lemma card_topSet_le_succ (hC : X.IsCenter z c) {j : ℕ} (hj : j < X.D.k) :
    (X.topSet z c j).card ≤ (X.topSet z c (j + 1)).card := by
  by_cases hb : X.IsBr (X.ordNode hj) ∧ X.ordNode hj ≠ c
  · have h1 := card_topSet_split hC hb.1 hb.2 (idxOf_ordNode hj)
    have h2 := X.two_le_card_kidsI hb.1 (X.not_isZ_of_ne_center hC hb.1 hb.2)
    wr_omega
  · rw [topSet_skip hb (idxOf_ordNode hj)]

private lemma three_le_card_topSet (hC : X.IsCenter z c) {j : ℕ} (hj : j ≤ X.D.k) :
    3 ≤ (X.topSet z c j).card := by
  induction j with
  | zero => rw [topSet_zero hC]; exact X.three_le_card_kidsF hC
  | succ j ih => exact (ih (by wr_omega)).trans (card_topSet_le_succ hC (by wr_omega))

/-- **Room at the center.** Before the split at `b`, at least two items at the center are not
children of `b`. -/
lemma card_kidsI_add_two_le (hC : X.IsCenter z c) {b : Fin X.D.k} (hb : X.IsBr b) (hbc : b ≠ c)
    {j : ℕ} (hj : X.ord.idxOf b.1 = j) :
    (X.kidsI b).card + 2 ≤ (X.topSet z c (j + 1)).card := by
  have h1 := card_topSet_split hC hb hbc hj
  have h2 := three_le_card_topSet hC (j := j) (by have := X.hR.idxOf_lt b; wr_omega)
  wr_omega

/-! ## The child items of `b`, read from its bucket -/

variable (X) in
/-- The item of slot `s`: place `s - 1` is a hyperedge below `N` and a node above. -/
@[expose] def decI (s : ℕ) : ℕ ⊕ Fin X.D.k :=
  if s - 1 < X.N then .inl (s - 1)
  else if h : s - 1 - X.N < X.D.k then .inr ⟨s - 1 - X.N, h⟩ else .inl 0

private lemma decI_enc {i : ℕ ⊕ Fin X.D.k} (hi : X.IsItem i) : X.decI (X.enc i + 1) = i := by
  cases i with
  | inl e =>
    have he : e < X.N := hi
    simp [decI, enc, he]
  | inr b =>
    have hb := b.2
    simp only [decI, enc, Nat.add_sub_cancel]
    split_ifs with h1 h2
    · wr_omega
    · congr 2
      wr_omega
    · wr_omega

variable (X) in
/-- The items of the slots of bucket `o`. -/
@[expose] noncomputable def slotItems (o : ℕ) : List (ℕ ⊕ Fin X.D.k) :=
  (bucketSlots X.allPush o).map X.decI

private lemma mem_slots {o : Fin X.D.k} {s : ℕ} :
    s ∈ bucketSlots X.allPush o.1 ↔ ∃ i, X.IsParI i o ∧ s = X.enc i + 1 := by
  rw [mem_bucketSlots, X.mem_allPush_iff]

lemma mem_slotItems {o : Fin X.D.k} {i : ℕ ⊕ Fin X.D.k} :
    i ∈ X.slotItems o.1 ↔ X.IsParI i o := by
  simp only [slotItems, List.mem_map]
  constructor
  · rintro ⟨s, hs, rfl⟩
    obtain ⟨i', hi', rfl⟩ := mem_slots.mp hs
    rw [decI_enc (X.isItem_of_isParI hi')]
    exact hi'
  · intro hi
    exact ⟨X.enc i + 1, mem_slots.mpr ⟨i, hi, rfl⟩, decI_enc (X.isItem_of_isParI hi)⟩

private lemma nodup_slots (o : ℕ) : (bucketSlots X.allPush o).Nodup := by
  have := X.validSLL_bk
  by_cases ho : o < X.D.k + 1
  · exact (X.validSLL_bk o ho).nodup
  · have : bucketSlots X.allPush o = [] := by
      apply List.eq_nil_iff_forall_not_mem.mpr
      intro s hs
      have := X.allPush_buckets (s, o) (mem_bucketSlots.mp hs)
      wr_omega
    rw [this]; exact List.nodup_nil

private lemma enc_decI_of_mem {o : Fin X.D.k} {s : ℕ} (hs : s ∈ bucketSlots X.allPush o.1) :
    X.enc (X.decI s) = s - 1 := by
  obtain ⟨i, hi, rfl⟩ := mem_slots.mp hs
  rw [decI_enc (X.isItem_of_isParI hi), Nat.add_sub_cancel]

lemma nodup_slotItems (o : Fin X.D.k) : (X.slotItems o.1).Nodup := by
  refine (nodup_slots o.1).map_on fun s hs s' hs' h => ?_
  have h1 := enc_decI_of_mem hs
  have h2 := enc_decI_of_mem hs'
  have hb1 := (X.allPush_bounds (s, o.1) (mem_bucketSlots.mp hs)).1
  have hb2 := (X.allPush_bounds (s', o.1) (mem_bucketSlots.mp hs')).1
  rw [h] at h1
  wr_omega

lemma toFinset_slotItems {o : Fin X.D.k} : (X.slotItems o.1).toFinset = X.kidsI o := by
  ext i; rw [List.mem_toFinset, mem_slotItems, X.mem_kidsI]

lemma length_slots {o : Fin X.D.k} : (bucketSlots X.allPush o.1).length = (X.kidsI o).card := by
  rw [← toFinset_slotItems, List.toFinset_card_of_nodup (nodup_slotItems o), slotItems,
    List.length_map]

lemma copyVals_slots (ar : List ℕ) (o : Fin X.D.k) :
    copyVals ar (bucketSlots X.allPush o.1) =
      (X.slotItems o.1).map fun i => ar.getD (X.enc i) 0 := by
  simp only [copyVals, slotItems, List.map_map]
  apply List.map_congr_left
  intro s hs
  simp only [Function.comp, enc_decI_of_mem hs]


/-! ## The work of all splits -/

variable (G : Graph) (X) in
/-- The number of boundary vertices of the leaves of item `i`. -/
@[expose] noncomputable def bdI (i : ℕ ⊕ Fin X.D.k) : ℕ := ((HGraph.ofGraphNat G).bd (X.leafSetI i)).card

variable (G : Graph) (X) in
/-- The size of the edges split off at `b`: the boundary sizes of the children of `b`. -/
@[expose] noncomputable def wB (b : Fin X.D.k) : ℕ := ∑ i ∈ X.kidsI b, X.bdI G i

open Classical in
variable (X) in
/-- The value of `g` at the node of place `j` of `ord`, when it is split. -/
@[expose] noncomputable def splitW (c : Fin X.D.k) (g : Fin X.D.k → ℕ) (j : ℕ) : ℕ :=
  if h : j < X.D.k then (if X.IsBr (X.ordNode h) ∧ X.ordNode h ≠ c then g (X.ordNode h) else 0)
  else 0

variable (X) in
/-- The sum of `g` over the nodes split at the places before `j`. -/
@[expose] noncomputable def remW (c : Fin X.D.k) (g : Fin X.D.k → ℕ) (j : ℕ) : ℕ :=
  ∑ j' ∈ range j, X.splitW c g j'

lemma remW_succ (g : Fin X.D.k → ℕ) (j : ℕ) :
    X.remW c g (j + 1) = X.remW c g j + X.splitW c g j := sum_range_succ _ _

lemma splitW_split {g : Fin X.D.k → ℕ} {j : ℕ} (hj : j < X.D.k)
    (hb : X.IsBr (X.ordNode hj) ∧ X.ordNode hj ≠ c) : X.splitW c g j = g (X.ordNode hj) := by
  unfold splitW; rw [dite_eq_left_of_eq_true (eq_true hj)]
  split_ifs with h
  · rfl
  · exact absurd hb h

lemma splitW_skip {g : Fin X.D.k → ℕ} {j : ℕ} (hj : j < X.D.k)
    (hb : ¬ (X.IsBr (X.ordNode hj) ∧ X.ordNode hj ≠ c)) : X.splitW c g j = 0 := by
  unfold splitW; rw [dite_eq_left_of_eq_true (eq_true hj)]
  split_ifs with h
  · exact absurd h hb
  · rfl

lemma remW_mono (g : Fin X.D.k → ℕ) {j j' : ℕ} (h : j ≤ j') : X.remW c g j ≤ X.remW c g j' :=
  sum_le_sum_of_subset (range_mono h)

lemma remW_add (g g' : Fin X.D.k → ℕ) (j : ℕ) :
    X.remW c (fun b => g b + g' b) j = X.remW c g j + X.remW c g' j := by
  unfold remW; rw [← sum_add_distrib]
  refine sum_congr rfl fun j' _ => ?_
  unfold splitW; split_ifs <;> simp

variable (X) in
/-- The nodes that the loop splits. -/
noncomputable def splitSet (c : Fin X.D.k) : Finset (Fin X.D.k) := by
  classical exact univ.filter fun b => X.IsBr b ∧ b ≠ c

/-- Over all places of `ord`, `remW` is the sum over the split nodes. -/
private lemma remW_k (g : Fin X.D.k → ℕ) : X.remW c g X.D.k = ∑ b ∈ X.splitSet c, g b := by
  classical
  wr_set F : Fin X.D.k → ℕ := fun b => if X.IsBr b ∧ b ≠ c then g b else 0 with hF
  have h1 : ∀ j ∈ range X.D.k, X.splitW c g j = X.liftF F (X.ord.getD j 0) := by
    intro j hj
    have hj' := mem_range.mp hj
    unfold splitW; rw [dite_eq_left_of_eq_true (eq_true hj')]
    simp only [liftF, X.ordAt_lt hj', dite_true, hF, ordNode]
    rfl
  have h2 : ∑ j ∈ range X.D.k, X.liftF F (X.ord.getD j 0) = ∑ u ∈ range X.D.k, X.liftF F u :=
    sum_nbij' (fun j => X.ord.getD j 0) (fun u => X.ord.idxOf u)
      (fun j hj => mem_range.mpr (X.ordAt_lt (mem_range.mp hj)))
      (fun u hu => mem_range.mpr (X.hR.idxOf_lt ⟨u, mem_range.mp hu⟩))
      (fun j hj => X.hR.idxOf_getD (mem_range.mp hj))
      (fun u hu => X.hR.getD_idxOf ⟨u, mem_range.mp hu⟩) (fun _ _ => rfl)
  have h3 : ∑ u ∈ range X.D.k, X.liftF F u = ∑ b : Fin X.D.k, F b := by
    rw [← Fin.sum_univ_eq_sum_range]
    exact sum_congr rfl fun b _ => X.liftF_val F b
  unfold remW
  rw [sum_congr rfl h1, h2, h3, hF, ← sum_filter]
  rfl

private lemma kidsI_disjoint {b b' : Fin X.D.k} (h : b ≠ b') : Disjoint (X.kidsI b) (X.kidsI b') :=
  disjoint_left.mpr fun _i h1 h2 =>
    h (X.isParI_unique (X.mem_kidsI.mp h1) (X.mem_kidsI.mp h2))

private lemma biUnion_kidsI_subset (s : Finset (Fin X.D.k)) : s.biUnion X.kidsI ⊆ X.items := by
  intro i hi
  obtain ⟨b, -, hb⟩ := mem_biUnion.mp hi
  exact X.mem_items.mpr (X.isItem_of_isParI (X.mem_kidsI.mp hb))

lemma card_items_le : X.items.card ≤ X.N + X.D.k := by
  classical
  unfold items
  rw [card_disjSum, card_range]
  have : X.brItems.card ≤ X.D.k := (card_le_univ _).trans (by simp)
  wr_omega

lemma remW_kids_le : X.remW c (fun b => (X.kidsI b).card) X.D.k ≤ X.N + X.D.k := by
  rw [remW_k, ← card_biUnion fun b _ b' _ h => kidsI_disjoint h]
  exact (card_le_card (biUnion_kidsI_subset _)).trans card_items_le

lemma remW_one_le : X.remW c (fun _ => 1) X.D.k ≤ X.D.k := by
  rw [remW_k]; simp only [sum_const, smul_eq_mul, mul_one]
  exact (card_le_univ _).trans (by simp)

private lemma bdI_inl_le {G : Graph} (hG : G.IsValid) (hN : X.N = G.n + G.m) {e : ℕ} (he : e < X.N) :
    X.bdI G (.inl e) ≤ 2 := by
  unfold bdI leafSetI
  rw [← starBdList_toFinset hG (by wr_omega)]
  exact (List.toFinset_card_le _).trans (starBdList_length_le G e)

private lemma bdI_inr_le {G : Graph} (hD : X.D.IsTreeDecomposition G) (hN : X.N = G.n + G.m)
    (hatt : ∀ e < X.N, (HGraph.ofGraphNat G).inc e ⊆ X.D.bag (X.att e)) {a : ℕ}
    (hadh : ∀ s t : Fin X.D.k, X.D.tree.Adj s t → (X.D.bag s ∩ X.D.bag t).card ≤ a)
    {b : Fin X.D.k} (hb : X.IsBr b) (hbz : ¬ X.IsZ b) : X.bdI G (.inr b) ≤ a :=
  X.card_bd_leafSet_le hD hN hatt hadh (X.ne_root_of_isBr hb hbz)

lemma remW_wB_le {G : Graph} (hG : G.IsValid) (hD : X.D.IsTreeDecomposition G)
    (hN : X.N = G.n + G.m)
    (hatt : ∀ e < X.N, (HGraph.ofGraphNat G).inc e ⊆ X.D.bag (X.att e)) {a : ℕ}
    (hadh : ∀ s t : Fin X.D.k, X.D.tree.Adj s t → (X.D.bag s ∩ X.D.bag t).card ≤ a) :
    X.remW c (X.wB G) X.D.k ≤ 2 * X.N + X.D.k * a := by
  classical
  rw [remW_k]
  unfold wB
  rw [← sum_biUnion fun b _ b' _ h => kidsI_disjoint h]
  refine (sum_le_sum_of_subset (biUnion_kidsI_subset _)).trans ?_
  unfold items
  rw [sum_disjSum]
  have h1 : ∑ e ∈ range X.N, X.bdI G (.inl e) ≤ ∑ _e ∈ range X.N, 2 :=
    sum_le_sum fun e he => bdI_inl_le hG hN (mem_range.mp he)
  have h2 : ∑ b ∈ X.brItems, X.bdI G (.inr b) ≤ ∑ _b ∈ X.brItems, a := by
    refine sum_le_sum fun b hb => ?_
    simp only [brItems, mem_filter, mem_univ, true_and] at hb
    exact bdI_inr_le hD hN hatt hadh hb.1 hb.2
  have h3 : X.brItems.card ≤ X.D.k := (card_le_univ _).trans (by simp)
  simp only [sum_const, card_range, smul_eq_mul] at h1 h2
  have h4 : X.brItems.card * a ≤ X.D.k * a := Nat.mul_le_mul_right a h3
  wr_omega

end LeafCtx

/-! ## The size of an arena edge -/

lemma arena_inc_card {G : HGraph ℕ ℕ} {S : SBDState} (hVA : S.ValidAdh G)
    {tN : S.ActiveNode} (ht : 2 ≤ S.activeTree.degree tN) {e : ℕ} (he : e ∈ S.torsoEdgeSet tN.1) :
    (S.hg.toHGraph.inc e).card = ((hVA.1.toSBD).adh (arenaEdgeNbr hVA.1 tN ht e) tN).card := by
  rw [← arena_inc_image_eq_adh hVA ht he]
  refine (card_image_of_injOn fun a ha b hb hab => ?_).symm
  have hsub : S.hg.toHGraph.inc e ⊆ S.torsoVertSet tN.1 := fun lv hlv =>
    HGraph.mem_edgeVerts.mpr ⟨e, he, hlv⟩
  exact hVA.1.arena_vGlob_inj tN ht a (hsub ha) b (hsub hb) hab

lemma torsoEdge_mem_edges {G : HGraph ℕ ℕ} {S : SBDState} (hV : S.Valid G)
    {tN : S.ActiveNode} (ht : 2 ≤ S.activeTree.degree tN) {e : ℕ} (he : e ∈ S.torsoEdgeSet tN.1) :
    e ∈ S.hg.toHGraph.edges := by
  simp only [SBDState.torsoEdgeSet, List.mem_toFinset, List.mem_map] at he
  obtain ⟨h, hh, rfl⟩ := he
  exact (hV.arena_edge_of_half tN ht h hh).1

end MinorDecomp
