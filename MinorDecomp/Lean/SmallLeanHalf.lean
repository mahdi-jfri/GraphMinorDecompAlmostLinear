module

public import MinorDecomp.Lean.Existence
public import MinorDecomp.Lean.SmallLeanWit
import MinorDecomp.Wram.FastArithHook

/-!
# The two halves of a refinement (Korhonen, Lemmas 15.23, 15.24 and 15.27)

Korhonen's refinement splits a tree decomposition `𝒯 = (T, bag)` along a
minimal non-`k`-lean-witness `(C₁, C₂, t₁, t₂)` with `S = C₁ ∩ C₂`. For `i ∈ {1, 2}` and
`j = 3 - i`, it roots `T` at `t_j` and sets `bag^i(t) = (bag(t) ∩ C_i) ∪ pull^i(t)`, where
`pull^i(t)` is the set of `v ∈ S` whose forget-node is a strict descendant of `t`.

`MinorDecomp/Lean/Existence.lean` proves the facts about these bags (`halfBag`) for its abstract
decompositions `AbsTD`, but for witnesses that are minimal among *all* witnesses at the least
distance. The paper's minimality, which the algorithm of Lemma 15.22
gives, compares only witnesses on the same two nodes `t₁, t₂`, after the least distance. This
file states that minimality (`IsLocMinWit`) and proves the two lemmas that use it:

* `halfBag_adhesion_le_loc`, **Lemma 15.24**: the adhesion of `bag^1` on an edge `xy` of `T` is at
  most the adhesion of `bag`.
* `halfBag_card_le_loc`, **Lemma 15.27** (`lem:bdanalysis`): `|bag^1(t)| ≤ |bag(t)|`, and
  equality holds only if `bag^1(t) = bag(t) ⊆ C₁`.
* `halfPot_lt`, the count of **Lemma 15.31** (`lem:smallleanpotanal`): the bag `S` and the bags of
  the two halves that are not inside `S` have less potential than `D`.

The proofs are those of `Existence.lean`: the only change is that the step "`S'` is smaller than
`S`, a contradiction" now uses that `S` is a least `(bag(t₁) ∩ C₁, bag(t₂) ∩ C₂)`-separator, and
the step "a witness at a smaller distance" uses the least distance.

`TreeDecomp.toAbs` views a tree decomposition as an `AbsTD`, and
`TreeDecomp.IsMinNonLeanWitness.toAbs` turns the minimal witness of Lemma 15.22
(`SmallLeanWit.lean`) into an `IsLocMinWit` of that view.
-/

public section

open Finset

namespace MinorDecomp

/-- A non-`h`-lean-witness `(C₁, C₂, t₁, t₂)` of `D` that is minimal as in Korhonen: `t₁, t₂` are at
the least distance among all witnesses, `C₁ ∩ C₂` is a least
`(bag(t₁) ∩ C₁, bag(t₂) ∩ C₂)`-separator, and among those of the same size it has the least sum of
`d_{t₁,t₂}`. -/
@[expose] def IsLocMinWit {G : Graph} (D : AbsTD G) (h : ℕ) (C₁ C₂ : Finset ℕ) (t₁ t₂ : Fin D.k) : Prop :=
  IsNonLeanWit D h C₁ C₂ t₁ t₂ ∧
  (∀ C₁' C₂' t₁' t₂', IsNonLeanWit D h C₁' C₂' t₁' t₂' → D.tree.dist t₁ t₂ ≤ D.tree.dist t₁' t₂') ∧
  (∀ S', G.IsSeparator (D.bag t₁ ∩ C₁) (D.bag t₂ ∩ C₂) S' → (C₁ ∩ C₂).card ≤ S'.card) ∧
  (∀ S', G.IsSeparator (D.bag t₁ ∩ C₁) (D.bag t₂ ∩ C₂) S' → S'.card = (C₁ ∩ C₂).card →
    ∑ v ∈ C₁ ∩ C₂, vDist D t₁ t₂ v ≤ ∑ v ∈ S', vDist D t₁ t₂ v)

/-- A separator of `(X₁, X₂)` is a separator of `(X₂, X₁)`: reverse the paths. -/
lemma Graph.IsSeparator.symm' {G : Graph} {X₁ X₂ S : Finset ℕ} (hS : G.IsSeparator X₁ X₂ S) :
    G.IsSeparator X₂ X₁ S := by
  refine ⟨hS.1, fun u hu v hv p hp => ?_⟩
  obtain ⟨w, hw, hwS⟩ := hS.2 v hv u hu p.reverse hp.reverse
  exact ⟨w, by simpa using hw, hwS⟩

/-- A vertex on a walk inside an induced subgraph lies in the induced set. -/
private lemma mem_of_mem_support_map_induce {V : Type*} {T : SimpleGraph V} {P : V → Prop}
    {a b : ↑{x : V | P x}} (w : (T.induce {x | P x}).Walk a b) {z : V}
    (hz : z ∈ (w.map (SimpleGraph.Embedding.induce {x | P x}).toHom).support) : P z := by
  induction w with
  | @nil x =>
    simp only [SimpleGraph.Walk.map_nil, SimpleGraph.Walk.support_nil, List.mem_singleton] at hz
    subst hz; exact x.2
  | @cons x y d _ wt ih =>
    simp only [SimpleGraph.Walk.map_cons, SimpleGraph.Walk.support_cons, List.mem_cons] at hz
    rcases hz with rfl | hz'
    · exact x.2
    · exact ih hz'

/-- The minimality is symmetric: `(C₂, C₁, t₂, t₁)` is minimal too. -/
lemma IsLocMinWit.symm {G : Graph} {D : AbsTD G} {h : ℕ} {C₁ C₂ : Finset ℕ} {t₁ t₂ : Fin D.k}
    (hw : IsLocMinWit D h C₁ C₂ t₁ t₂) : IsLocMinWit D h C₂ C₁ t₂ t₁ := by
  refine ⟨hw.1.symm, fun C₁' C₂' t₁' t₂' hw' => ?_, fun S' hS' => ?_, fun S' hS' hc => ?_⟩
  · rw [SimpleGraph.dist_comm]; exact hw.2.1 C₁' C₂' t₁' t₂' hw'
  · rw [Finset.inter_comm]; exact hw.2.2.1 S' hS'.symm'
  · rw [Finset.inter_comm] at hc ⊢
    have e : ∀ X : Finset ℕ, ∑ v ∈ X, vDist D t₂ t₁ v = ∑ v ∈ X, vDist D t₁ t₂ v :=
      fun X => Finset.sum_congr rfl fun v _ => vDist_symm D t₁ t₂ v
    rw [e, e]
    exact hw.2.2.2 S' hS'.symm' hc

lemma halfBag_adhesion_le_loc {G : Graph} (hG : G.IsValid) {D : AbsTD G} {h : ℕ}
    {C₁ C₂ : Finset ℕ} {t₁ t₂ : Fin D.k} (hmin : IsLocMinWit D h C₁ C₂ t₁ t₂)
    {x y : Fin D.k} (hxy : D.tree.Adj x y) :
    (halfBag D C₁ C₂ t₂ x ∩ halfBag D C₁ C₂ t₂ y).card ≤ (D.bag x ∩ D.bag y).card := by
  classical
  -- Orient `(x, y)` so `t₂ ∈ treeBranch D.tree x y` (`y` is parent of `x`).
  suffices hord : ∀ a b : Fin D.k, D.tree.Adj a b → t₂ ∈ treeBranch D.tree a b →
      (halfBag D C₁ C₂ t₂ a ∩ halfBag D C₁ C₂ t₂ b).card ≤ (D.bag a ∩ D.bag b).card by
    rcases mem_treeBranch_or_symm D.isTree hxy t₂ with ht2_y | ht2_x
    · exact hord x y hxy ht2_y
    · rw [Finset.inter_comm (halfBag D C₁ C₂ t₂ x), Finset.inter_comm (D.bag x)]
      exact hord y x hxy.symm ht2_x
  intro a b hab ht2_b
  set S := C₁ ∩ C₂
  set A := D.bag a ∩ D.bag b
  set X₁ := D.bag t₁ ∩ C₁
  set X₂ := D.bag t₂ ∩ C₂
  let Q : Finset ℕ := S.filter fun v => ∀ z : Fin D.k, v ∈ D.bag z → z ∈ treeBranch D.tree b a
  -- Step 1: `halfBag a ∩ halfBag b ⊆ (A ∩ C₁) ∪ Q`.
  have hsub : halfBag D C₁ C₂ t₂ a ∩ halfBag D C₁ C₂ t₂ b ⊆ (A ∩ C₁) ∪ Q := by
    intro v hv
    have hva := (Finset.mem_inter.mp hv).1
    have hvb := (Finset.mem_inter.mp hv).2
    have hvC₁ : v ∈ C₁ := halfBag_subset_C₁ D C₁ C₂ t₂ a hva
    by_cases hvA : v ∈ A
    · exact Finset.mem_union_left Q (Finset.mem_inter.mpr ⟨hvA, hvC₁⟩)
    · apply Finset.mem_union_right
      -- Either `v ∉ D.bag a` or `v ∉ D.bag b`; in both cases `v ∈ Q`.
      by_cases hvb_bag : v ∈ D.bag b
      · have hva_not : v ∉ D.bag a := fun ha => hvA (Finset.mem_inter.mpr ⟨ha, hvb_bag⟩)
        have hva_pull : v ∈ pullSet D S t₂ a :=
          (Finset.mem_union.mp hva).resolve_left fun h => hva_not (Finset.mem_inter.mp h).1
        have hdesc := (Finset.mem_filter.mp hva_pull).2 b hvb_bag
        -- `b` cannot be a strict descendant of `a` since `t₂ ∈ treeBranch D.tree a b`!
        exfalso
        obtain ⟨c, hac, ht2_c, hb_c⟩ := exists_child_of_isStrictDesc D.isTree hdesc
        have hc_eq : c = b := by
          by_contra hne
          exact treeBranch_disjoint_of_ne D.isTree hab hac (Ne.symm hne) (adj_mem_treeBranch D.isTree hab) hb_c
        subst hc_eq
        exact notMem_treeBranch_symm ht2_b ht2_c
      · have hvb_pull : v ∈ pullSet D S t₂ b :=
          (Finset.mem_union.mp hvb).resolve_left fun h => hvb_bag (Finset.mem_inter.mp h).1
        have hvS : v ∈ S := (Finset.mem_filter.mp hvb_pull).1
        have hv_lt : v < G.n := Finset.mem_range.mp (hmin.1.1.inter_subset_range hvS)
        refine Finset.mem_filter.mpr ⟨hvS, fun z hz => ?_⟩
        -- Find some bag `z₀` of `v` in `treeBranch D.tree b a`.
        have hz₀_ex : ∃ z₀ : Fin D.k, v ∈ D.bag z₀ ∧ z₀ ∈ treeBranch D.tree b a := by
          rcases Finset.mem_union.mp hva with ha1 | ha2
          · exact ⟨a, (Finset.mem_inter.mp ha1).1, adj_mem_treeBranch D.isTree hab.symm⟩
          · obtain ⟨z₀, hz₀⟩ := D.cover v hv_lt
            have hdesc := (Finset.mem_filter.mp ha2).2 z₀ hz₀
            obtain ⟨c, hac, ht2_c, hz₀_c⟩ := exists_child_of_isStrictDesc D.isTree hdesc
            have hc_ne : c ≠ b := fun h => by
              subst h; exact notMem_treeBranch_symm ht2_b ht2_c
            exact ⟨z₀, hz₀, treeBranch_subset_of_adj_ne D.isTree hab.symm hac hc_ne hz₀_c⟩
        obtain ⟨z₀, hz₀_bag, hz₀_br⟩ := hz₀_ex
        obtain ⟨w⟩ := D.conn v hv_lt ⟨z₀, hz₀_bag⟩ ⟨z, hz⟩
        let w' : D.tree.Walk z₀ z := w.map (SimpleGraph.Embedding.induce {t : Fin D.k | v ∈ D.bag t}).toHom
        have hb_not : b ∉ w'.support := fun hb_in => hvb_bag (mem_of_mem_support_map_induce w hb_in)
        exact mem_treeBranch_of_walk_avoiding D.isTree hab.symm hz₀_br w' hb_not
  -- Step 2: `S' = (S \ Q) ∪ (A \ C₁)` is an `(X₁, X₂)`-separator.
  let S' : Finset ℕ := (S \ Q) ∪ (A \ C₁)
  have hS'_sep : G.IsSeparator X₁ X₂ S' := by
    rw [Graph.isSeparator_iff_walk]
    refine ⟨?_, fun u hu v hv p => ?_⟩
    · intro w hw
      rcases Finset.mem_union.mp hw with hw1 | hw2
      · exact hmin.1.1.inter_subset_range (Finset.mem_sdiff.mp hw1).1
      · exact D.sub_range a (Finset.mem_inter.mp (Finset.mem_sdiff.mp hw2).1).1
    · obtain ⟨w, q, hwS, hq_sub, hq_tail⟩ :=
        walk_last_mem_sep hG hmin.1.1 (Finset.mem_inter.mp hu).2 (Finset.mem_inter.mp hv).2 p
      by_cases hwQ : w ∈ Q
      · have hw_lt : w < G.n := Finset.mem_range.mp (hmin.1.1.inter_subset_range hwS)
        obtain ⟨z₀, hz₀⟩ := D.cover w hw_lt
        have hz₀_br : z₀ ∈ treeBranch D.tree b a := (Finset.mem_filter.mp hwQ).2 z₀ hz₀
        have hA_sep := D.edge_isSeparator hG hab hz₀_br ht2_b
          (Finset.singleton_subset_iff.mpr hz₀)
          (Finset.singleton_subset_iff.mpr (Finset.mem_inter.mp hv).1)
        obtain ⟨z, hz_q, hzA⟩ :=
          (Graph.isSeparator_iff_walk.mp hA_sep).2 w (Finset.mem_singleton_self w) v
            (Finset.mem_singleton_self v) q
        have hzw : z ≠ w := by
          rintro rfl
          have hb_bag : z ∈ D.bag b := (Finset.mem_inter.mp hzA).2
          exact self_notMem_treeBranch D.tree b a ((Finset.mem_filter.mp hwQ).2 b hb_bag)
        have hz_tail : z ∈ q.support.tail := by
          cases q with
          | nil =>
            simp only [SimpleGraph.Walk.support_nil, List.mem_singleton] at hz_q
            exact absurd hz_q hzw
          | cons _ q' =>
            simp only [SimpleGraph.Walk.support_cons, List.mem_cons, List.tail_cons] at hz_q ⊢
            exact hz_q.resolve_left hzw
        have hz_notC₁ : z ∉ C₁ := (Finset.mem_sdiff.mp (hq_tail z hz_tail)).2
        exact ⟨z, hq_sub z hz_q, Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hzA, hz_notC₁⟩)⟩
      · exact ⟨w, hq_sub w q.start_mem_support,
          Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hwS, hwQ⟩)⟩
  -- Step 3: Minimality of `S` gives `S.card ≤ S'.card`, hence `Q.card ≤ (A \ C₁).card`.
  have hS_le_S' : S.card ≤ S'.card := hmin.2.2.1 S' hS'_sep
  have hQ_sub_S : Q ⊆ S := Finset.filter_subset _ S
  have hS'_card : S'.card ≤ (S \ Q).card + (A \ C₁).card := Finset.card_union_le _ _
  have hSQ : (S \ Q).card + Q.card = S.card := Finset.card_sdiff_add_card_eq_card hQ_sub_S
  have hQ_le : Q.card ≤ (A \ C₁).card := by omega
  have hAC : (A \ C₁).card + (A ∩ C₁).card = A.card := Finset.card_sdiff_add_card_inter A C₁
  have hfinal := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
  omega

/-- Key bag-size lemma (Korhonen Lemma 15.27): `|halfBag t| ≤ |D.bag t|`, and equality holds
only when `pullSet t = ∅` and `D.bag t ⊆ C₁`. In particular, if `D.bag t` meets `C₂ \ C₁`, then
`|halfBag t| < |D.bag t|`. -/

lemma halfBag_card_le_loc {G : Graph} (hG : G.IsValid) {D : AbsTD G} {h : ℕ}
    {C₁ C₂ : Finset ℕ} {t₁ t₂ : Fin D.k} (hmin : IsLocMinWit D h C₁ C₂ t₁ t₂)
    (t : Fin D.k) :
    (halfBag D C₁ C₂ t₂ t).card ≤ (D.bag t).card ∧
      ((halfBag D C₁ C₂ t₂ t).card = (D.bag t).card →
        halfBag D C₁ C₂ t₂ t = D.bag t ∧ D.bag t ⊆ C₁) := by
  classical
  set S := C₁ ∩ C₂
  set P := pullSet D S t₂ t
  set X₁ := D.bag t₁ ∩ C₁
  set X₂ := D.bag t₂ ∩ C₂
  have hdisj : Disjoint (D.bag t ∩ C₁) P :=
    (pullSet_disjoint_bag D S t₂ t).symm.mono_left Finset.inter_subset_left
  have hcard_half : (halfBag D C₁ C₂ t₂ t).card = (D.bag t ∩ C₁).card + P.card :=
    Finset.card_union_of_disjoint hdisj
  have hbag_split : (D.bag t \ C₁).card + (D.bag t ∩ C₁).card = (D.bag t).card :=
    Finset.card_sdiff_add_card_inter (D.bag t) C₁
  -- Main claim: either `P = ∅` or `P.card < (D.bag t \ C₁).card`.
  suffices hmain : P = ∅ ∨ P.card < (D.bag t \ C₁).card by
    rcases hmain with hP0 | hPlt
    · have heq : halfBag D C₁ C₂ t₂ t = D.bag t ∩ C₁ := by
        change (D.bag t ∩ C₁) ∪ P = D.bag t ∩ C₁
        rw [hP0, Finset.union_empty]
      refine ⟨by rw [heq]; exact Finset.card_le_card Finset.inter_subset_left, fun hcard => ?_⟩
      have hsub : D.bag t ⊆ C₁ := by
        have h0 : (D.bag t \ C₁).card = 0 := by rw [heq] at hcard; omega
        rw [Finset.card_eq_zero, Finset.sdiff_eq_empty_iff_subset] at h0
        exact h0
      exact ⟨by rw [heq, Finset.inter_eq_left.mpr hsub], hsub⟩
    · exact ⟨by omega, fun hcard => by omega⟩
  by_contra hbad
  push Not at hbad
  obtain ⟨hPnonempty, hPle⟩ := hbad
  -- Define `S' = (S \ P) ∪ (D.bag t \ C₁)`.
  let S' : Finset ℕ := (S \ P) ∪ (D.bag t \ C₁)
  -- Claim: `S'` separates `C₁` from `X₂` (hence both `X₁` and `D.bag t` from `X₂`).
  have hS'_sep_C₁ : G.IsSeparator C₁ X₂ S' := by
    rw [Graph.isSeparator_iff_walk]
    refine ⟨?_, fun a ha b hb p => ?_⟩
    · intro w hw
      rcases Finset.mem_union.mp hw with hw1 | hw2
      · exact hmin.1.1.inter_subset_range (Finset.mem_sdiff.mp hw1).1
      · exact D.sub_range t (Finset.mem_sdiff.mp hw2).1
    · obtain ⟨u, q, huS, hq_sub, hq_tail⟩ :=
        walk_last_mem_sep hG hmin.1.1 ha (Finset.mem_inter.mp hb).2 p
      by_cases huP : u ∈ P
      · have hu_lt : u < G.n := Finset.mem_range.mp (hmin.1.1.inter_subset_range huS)
        obtain ⟨z₀, hz₀⟩ := D.cover u hu_lt
        have hdesc := (Finset.mem_filter.mp huP).2 z₀ hz₀
        obtain ⟨c, htc, ht₂_c, hz₀_c⟩ := exists_child_of_isStrictDesc D.isTree hdesc
        have hA_sep := D.edge_isSeparator hG htc.symm hz₀_c ht₂_c
          (Finset.singleton_subset_iff.mpr hz₀)
          (Finset.singleton_subset_iff.mpr (Finset.mem_inter.mp hb).1)
        obtain ⟨w, hw_q, hwA⟩ :=
          (Graph.isSeparator_iff_walk.mp hA_sep).2 u (Finset.mem_singleton_self u) b
            (Finset.mem_singleton_self b) q
        have hwt : w ∈ D.bag t := (Finset.mem_inter.mp hwA).2
        have hwu : w ≠ u := fun h =>
          Finset.disjoint_left.mp (pullSet_disjoint_bag D S t₂ t) huP (h ▸ hwt)
        have hw_tail : w ∈ q.support.tail := by
          cases q with
          | nil =>
            simp only [SimpleGraph.Walk.support_nil, List.mem_singleton] at hw_q
            exact absurd hw_q hwu
          | cons _ q' =>
            simp only [SimpleGraph.Walk.support_cons, List.mem_cons, List.tail_cons] at hw_q ⊢
            exact hw_q.resolve_left hwu
        have hw_notC₁ : w ∉ C₁ := (Finset.mem_sdiff.mp (hq_tail w hw_tail)).2
        exact ⟨w, hq_sub w hw_q, Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hwt, hw_notC₁⟩)⟩
      · exact ⟨u, hq_sub u q.start_mem_support,
          Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨huS, huP⟩)⟩
  have hS'_sep_X₁ : G.IsSeparator X₁ X₂ S' :=
    ⟨hS'_sep_C₁.1, fun a ha b hb p hp => hS'_sep_C₁.2 a (Finset.mem_inter.mp ha).2 b hb p hp⟩
  have hS'_sep_bag : G.IsSeparator (D.bag t) X₂ S' := by
    refine ⟨hS'_sep_C₁.1, fun a ha b hb p hp => ?_⟩
    by_cases haC₁ : a ∈ C₁
    · exact hS'_sep_C₁.2 a haC₁ b hb p hp
    · exact ⟨a, p.start_mem_support, Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨ha, haC₁⟩)⟩
  -- Size comparison: `S'.card ≤ S.card`.
  have hP_sub_S : P ⊆ S := Finset.filter_subset _ S
  have hSP : (S \ P).card + P.card = S.card := Finset.card_sdiff_add_card_eq_card hP_sub_S
  have hS'_le_S : S'.card ≤ S.card := by
    have : S'.card ≤ (S \ P).card + (D.bag t \ C₁).card := Finset.card_union_le (S \ P) (D.bag t \ C₁)
    omega
  -- `S'.card` cannot be strictly less than `S.card` by minimality of `S`.
  have hS'_eq_S : S'.card = S.card := le_antisymm hS'_le_S (hmin.2.2.1 S' hS'_sep_X₁)
  -- Hence `(D.bag t \ C₁).card = P.card` and `S \ P` is disjoint from `D.bag t \ C₁`.
  have hdisj_S' : Disjoint (S \ P) (D.bag t \ C₁) := by
    rw [Finset.disjoint_left]
    intro v hv1 hv2
    exact (Finset.mem_sdiff.mp hv2).2 (Finset.mem_inter.mp (Finset.mem_sdiff.mp hv1).1).1
  have hbagdiff_eq_P : (D.bag t \ C₁).card = P.card := by
    have hu := Finset.card_union_of_disjoint hdisj_S'
    change S'.card = (S \ P).card + (D.bag t \ C₁).card at hu
    omega
  -- Split into Case 1 (`t ≠ t₁` and `t ∈ path(t₁, t₂)`) and Case 2 (`t ∉ path(t₁, t₂) ∨ t = t₁`).
  set Path12 := (D.isTree.existsUnique_path t₁ t₂).choose
  have hPath12 : Path12.IsPath := (D.isTree.existsUnique_path t₁ t₂).choose_spec.1
  by_cases hcase : t ∈ Path12.support ∧ t ≠ t₁
  · -- Case 1: `(C₁', C₂', t, t₂)` is a non-`h`-lean-witness with strictly smaller `dist t t₂`.
    obtain ⟨htP, htt₁⟩ := hcase
    obtain ⟨C₁', C₂', hsep', hbag', hX₂', hCinter'⟩ :=
      exists_separation_of_isSeparator hG (D.sub_range t)
        (Finset.inter_subset_left.trans (D.sub_range t₂)) hS'_sep_bag
    have hdist_lt : D.tree.dist t t₂ < D.tree.dist t₁ t₂ := by
      have hadd := dist_add_of_mem_path D.isTree hPath12 htP
      have hpos : 0 < D.tree.dist t₁ t := by
        by_contra h0
        have hd0 : D.tree.dist t₁ t = 0 := by omega
        exact htt₁ ((SimpleGraph.dist_eq_zero_iff_eq_or_not_reachable.mp hd0).resolve_right
          (not_not.mpr (D.isTree.connected t₁ t))).symm
      omega
    -- Every `(t, t₂)`-adhesion is a `(t₁, t₂)`-adhesion (since `dropUntil` is the unique `(t, t₂)`-path).
    have hadh_sub : ∀ A, D.IsPathAdh t t₂ A → D.IsPathAdh t₁ t₂ A := by
      rintro A ⟨q, hq, u, v, he, hA⟩
      have hq_eq : q = Path12.dropUntil t htP :=
        (D.isTree.existsUnique_path t t₂).unique hq (hPath12.dropUntil htP)
      have he' : s(u, v) ∈ Path12.edges := by
        rw [← Path12.take_spec htP, SimpleGraph.Walk.edges_append, List.mem_append]
        exact Or.inr (hq_eq ▸ he)
      exact ⟨Path12, hPath12, u, v, he', hA⟩
    -- `|D.bag t| > |S| = |S'|`: `t` is on `Path12` and `t ≠ t₁`, so `Path12` has an edge incident to `t`.
    have hbag_gt : S.card < (D.bag t).card := by
      let p₁ := Path12.takeUntil t htP
      cases hrev : p₁.reverse with
      | nil => exact absurd rfl htt₁
      | @cons _ w _ htw q_w =>
        have hmem_e : s(t, w) ∈ Path12.edges := by
          have : s(t, w) ∈ p₁.reverse.edges := by rw [hrev]; simp
          rw [SimpleGraph.Walk.edges_reverse, List.mem_reverse] at this
          rw [← Path12.take_spec htP, SimpleGraph.Walk.edges_append, List.mem_append]
          exact Or.inl this
        have hgt := hmin.1.2.2.2.2 (D.bag t ∩ D.bag w) ⟨Path12, hPath12, t, w, hmem_e, rfl⟩
        exact lt_of_lt_of_le hgt (Finset.card_le_card Finset.inter_subset_left)
    have hSc : (C₁ ∩ C₂).card = S.card := rfl
    have hX2c : (D.bag t₂ ∩ C₂).card = X₂.card := rfl
    have hw' : IsNonLeanWit D h C₁' C₂' t t₂ := by
      refine ⟨hsep', by rw [hCinter']; have := hmin.1.2.1; rw [hSc] at this; omega, ?_, ?_, ?_⟩
      · have hsub1 : D.bag t ⊆ D.bag t ∩ C₁' := Finset.subset_inter (Finset.Subset.refl _) hbag'
        have := Finset.card_le_card hsub1; rw [hCinter']; omega
      · have hsub2 : X₂ ⊆ D.bag t₂ ∩ C₂' := Finset.subset_inter Finset.inter_subset_left hX₂'
        have := Finset.card_le_card hsub2; have := hmin.1.2.2.2.1; rw [hSc, hX2c] at this; rw [hCinter']; omega
      · intro A hA
        have := hmin.1.2.2.2.2 A (hadh_sub A hA); rw [hSc] at this; rw [hCinter']; omega
    have := hmin.2.1 C₁' C₂' t t₂ hw'
    omega
  · -- Case 2: `t ∉ Path12.support ∨ t = t₁`; then `∑_{v ∈ S'} vDist < ∑_{v ∈ S} vDist`.
    have ht_cond : t ∉ Path12.support ∨ t = t₁ := by
      by_cases h1 : t ∈ Path12.support
      · right; by_contra h2; exact hcase ⟨h1, h2⟩
      · exact Or.inl h1
    have hP_gt : ∀ v ∈ P, pathDist D.tree D.isTree t₁ t₂ t < vDist D t₁ t₂ v := by
      intro v hvP
      have hvS : v ∈ S := (Finset.mem_filter.mp hvP).1
      have hv_lt : v < G.n := Finset.mem_range.mp (hmin.1.1.inter_subset_range hvS)
      obtain ⟨z₀, hz₀⟩ := D.cover v hv_lt
      have hne_f : (Finset.univ.filter fun x : Fin D.k => v ∈ D.bag x).Nonempty :=
        ⟨z₀, Finset.mem_filter.mpr ⟨Finset.mem_univ z₀, hz₀⟩⟩
      obtain ⟨z, hz_mem, hz_eq⟩ :=
        Finset.exists_mem_eq_inf' hne_f (pathDist D.tree D.isTree t₁ t₂)
      have hvdist_eq : vDist D t₁ t₂ v = pathDist D.tree D.isTree t₁ t₂ z := by
        unfold vDist; simp only [hne_f, ↓reduceDIte]; exact hz_eq
      rw [hvdist_eq]
      exact pathDist_lt_of_isStrictDesc D.isTree ht_cond
        ((Finset.mem_filter.mp hvP).2 z (Finset.mem_filter.mp hz_mem).2)
    have hbag_le : ∀ u ∈ D.bag t \ C₁, vDist D t₁ t₂ u ≤ pathDist D.tree D.isTree t₁ t₂ t :=
      fun u hu => vDist_le_pathDist D t₁ t₂ t (Finset.mem_sdiff.mp hu).1
    have hsum_bag : ∑ u ∈ D.bag t \ C₁, vDist D t₁ t₂ u ≤
        (D.bag t \ C₁).card * pathDist D.tree D.isTree t₁ t₂ t := by
      calc ∑ u ∈ D.bag t \ C₁, vDist D t₁ t₂ u
          ≤ ∑ _u ∈ D.bag t \ C₁, pathDist D.tree D.isTree t₁ t₂ t :=
            Finset.sum_le_sum hbag_le
        _ = (D.bag t \ C₁).card * pathDist D.tree D.isTree t₁ t₂ t := by simp
    have hsum_P : P.card * pathDist D.tree D.isTree t₁ t₂ t < ∑ v ∈ P, vDist D t₁ t₂ v := by
      calc P.card * pathDist D.tree D.isTree t₁ t₂ t
          = ∑ _v ∈ P, pathDist D.tree D.isTree t₁ t₂ t := by simp
        _ < ∑ v ∈ P, vDist D t₁ t₂ v := Finset.sum_lt_sum_of_nonempty hPnonempty hP_gt
    have hsum_S' : ∑ v ∈ S', vDist D t₁ t₂ v =
        ∑ v ∈ S \ P, vDist D t₁ t₂ v + ∑ u ∈ D.bag t \ C₁, vDist D t₁ t₂ u :=
      Finset.sum_union hdisj_S'
    have hsum_S : ∑ v ∈ S, vDist D t₁ t₂ v =
        ∑ v ∈ S \ P, vDist D t₁ t₂ v + ∑ v ∈ P, vDist D t₁ t₂ v := by
      rw [← Finset.sum_union Finset.sdiff_disjoint, Finset.sdiff_union_of_subset hP_sub_S]
    have hsum_lt : ∑ v ∈ S', vDist D t₁ t₂ v < ∑ v ∈ S, vDist D t₁ t₂ v := by
      rw [hsum_S', hsum_S, ← hbagdiff_eq_P] at *; omega
    have h3 := hmin.2.2.2 S' hS'_sep_X₁ hS'_eq_S
    change ∑ v ∈ S, _ ≤ ∑ v ∈ S', _ at h3
    omega


/-! ## The potential drops (Lemma 15.31) -/

/-- **Korhonen, Lemma 15.31** (`lem:smallleanpotanal`), the count of the potential. Keep the node
`S = C₁ ∩ C₂` and the nodes of the two halves whose bags are not inside `S`; then the sum of the
potentials `Φ` of these bags is less than the potential of `D`. The split nodes lose at least
`4^{min(|bag(t)|, h)} / 2` each (Lemma 15.29, `bagPot_split_drop`), some split node has a bag
larger than `S` (Lemma 15.30, `exists_split_node`), and the other nodes keep one half equal to
their bag and the other half inside `S` (Lemma 15.27). -/
theorem halfPot_lt {G : Graph} (hG : G.IsValid) {D : AbsTD G} {h : ℕ} (hh : 1 ≤ h)
    {C₁ C₂ : Finset ℕ} {t₁ t₂ : Fin D.k} (hmin : IsLocMinWit D h C₁ C₂ t₁ t₂) :
    bagPot h (C₁ ∩ C₂) +
      ∑ t ∈ Finset.univ.filter (fun t => ¬ halfBag D C₁ C₂ t₂ t ⊆ C₁ ∩ C₂),
        bagPot h (halfBag D C₁ C₂ t₂ t) +
      ∑ t ∈ Finset.univ.filter (fun t => ¬ halfBag D C₂ C₁ t₁ t ⊆ C₁ ∩ C₂),
        bagPot h (halfBag D C₂ C₁ t₁ t) <
      ∑ t : Fin D.k, bagPot h (D.bag t) := by
  classical
  set S := C₁ ∩ C₂
  have hS_lt : S.card < h := hmin.1.2.1
  let keptL : Finset (Fin D.k) := Finset.univ.filter fun t => ¬ halfBag D C₁ C₂ t₂ t ⊆ S
  let keptR : Finset (Fin D.k) := Finset.univ.filter fun t => ¬ halfBag D C₂ C₁ t₁ t ⊆ S
  -- Node-by-node comparison of `keptL` and `keptR` against the potential of `D`.
  let splitNodes : Finset (Fin D.k) :=
    Finset.univ.filter fun t => (D.bag t ∩ (C₁ \ C₂)).Nonempty ∧ (D.bag t ∩ (C₂ \ C₁)).Nonempty
  have hcontrib : ∀ t : Fin D.k,
      (if t ∈ keptL then bagPot h (halfBag D C₁ C₂ t₂ t) else 0) +
      (if t ∈ keptR then bagPot h (halfBag D C₂ C₁ t₁ t) else 0) ≤
        if t ∈ splitNodes then bagPot h (halfBag D C₁ C₂ t₂ t) + bagPot h (halfBag D C₂ C₁ t₁ t)
        else bagPot h (D.bag t) := by
    intro t
    by_cases hsp : t ∈ splitNodes
    · simp only [hsp, ↓reduceIte]
      split_ifs <;> omega
    · simp only [hsp, ↓reduceIte]
      -- Not split: either `D.bag t ⊆ C₁` or `D.bag t ⊆ C₂`.
      have hsub12 : D.bag t ⊆ C₁ ∨ D.bag t ⊆ C₂ := by
        simp only [splitNodes, Finset.mem_filter, Finset.mem_univ, true_and, not_and_or,
          Finset.not_nonempty_iff_eq_empty] at hsp
        rcases hsp with h1 | h2
        · right
          intro v hv
          by_contra hv2
          have hv_un : v ∈ C₁ ∪ C₂ := by rw [hmin.1.1.1]; exact D.sub_range t hv
          have hv1 : v ∈ C₁ := (Finset.mem_union.mp hv_un).resolve_right hv2
          have : v ∈ D.bag t ∩ (C₁ \ C₂) := Finset.mem_inter.mpr ⟨hv, Finset.mem_sdiff.mpr ⟨hv1, hv2⟩⟩
          rw [h1] at this; exact Finset.notMem_empty v this
        · left
          intro v hv
          by_contra hv1
          have hv_un : v ∈ C₁ ∪ C₂ := by rw [hmin.1.1.1]; exact D.sub_range t hv
          have hv2 : v ∈ C₂ := (Finset.mem_union.mp hv_un).resolve_left hv1
          have : v ∈ D.bag t ∩ (C₂ \ C₁) := Finset.mem_inter.mpr ⟨hv, Finset.mem_sdiff.mpr ⟨hv2, hv1⟩⟩
          rw [h2] at this; exact Finset.notMem_empty v this
      rcases hsub12 with hsub1 | hsub2
      · -- `D.bag t ⊆ C₁`, so `halfBag R ⊆ S` (hence `t ∉ keptR`), and `|halfBag L| ≤ |D.bag t|`.
        have hnotR : t ∉ keptR := by
          simp only [keptR, Finset.mem_filter, Finset.mem_univ, true_and, not_not]
          intro v hv
          rcases Finset.mem_union.mp hv with hv1 | hv2
          · exact Finset.mem_inter.mpr ⟨hsub1 (Finset.mem_inter.mp hv1).1, (Finset.mem_inter.mp hv1).2⟩
          · have := (Finset.mem_filter.mp hv2).1
            exact Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp this).2, (Finset.mem_inter.mp this).1⟩
        simp only [hnotR, ↓reduceIte, add_zero]
        split_ifs
        · have hle := (halfBag_card_le_loc hG hmin t).1
          unfold bagPot
          split_ifs with ha hb
          · exact Nat.mul_le_mul_left _ (by omega)
          · omega
          · have : 4 ^ (halfBag D C₁ C₂ t₂ t).card ≤ 4 ^ (4 * h) :=
              Nat.pow_le_pow_right (by omega) (by omega)
            have : 4 ^ (4 * h) ≤ 4 ^ (4 * h) * ((D.bag t).card - 3 * h) := by
              calc 4 ^ (4 * h) = 4 ^ (4 * h) * 1 := (Nat.mul_one _).symm
                _ ≤ 4 ^ (4 * h) * ((D.bag t).card - 3 * h) := Nat.mul_le_mul_left _ (by omega)
            omega
          · exact Nat.pow_le_pow_right (by omega) hle
        · exact Nat.zero_le _
      · -- Symmetric: `D.bag t ⊆ C₂`, so `t ∉ keptL`, and `|halfBag R| ≤ |D.bag t|`.
        have hnotL : t ∉ keptL := by
          simp only [keptL, Finset.mem_filter, Finset.mem_univ, true_and, not_not]
          intro v hv
          rcases Finset.mem_union.mp hv with hv1 | hv2
          · exact Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hv1).2, hsub2 (Finset.mem_inter.mp hv1).1⟩
          · exact (Finset.mem_filter.mp hv2).1
        simp only [hnotL, ↓reduceIte, zero_add]
        split_ifs
        · have hle := (halfBag_card_le_loc hG hmin.symm t).1
          unfold bagPot
          split_ifs with ha hb
          · exact Nat.mul_le_mul_left _ (by omega)
          · omega
          · have : 4 ^ (halfBag D C₂ C₁ t₁ t).card ≤ 4 ^ (4 * h) :=
              Nat.pow_le_pow_right (by omega) (by omega)
            have : 4 ^ (4 * h) ≤ 4 ^ (4 * h) * ((D.bag t).card - 3 * h) := by
              calc 4 ^ (4 * h) = 4 ^ (4 * h) * 1 := (Nat.mul_one _).symm
                _ ≤ 4 ^ (4 * h) * ((D.bag t).card - 3 * h) := Nat.mul_le_mul_left _ (by omega)
            omega
          · exact Nat.pow_le_pow_right (by omega) hle
        · exact Nat.zero_le _
  -- At every split node `t ∈ splitNodes`, apply `bagPot_split_drop`!
  have hsplit_drop : ∀ t ∈ splitNodes,
      2 * (bagPot h (halfBag D C₁ C₂ t₂ t) + bagPot h (halfBag D C₂ C₁ t₁ t)) +
        4 ^ (min (D.bag t).card h) ≤ 2 * bagPot h (D.bag t) := by
    intro t ht
    have ht' := (Finset.mem_filter.mp ht).2
    have hlt1 : (halfBag D C₁ C₂ t₂ t).card < (D.bag t).card := by
      obtain ⟨hle, heq⟩ := halfBag_card_le_loc hG hmin t
      rcases lt_or_eq_of_le hle with hlt | he
      · exact hlt
      · exfalso
        obtain ⟨v, hv⟩ := ht'.2
        exact (Finset.mem_sdiff.mp (Finset.mem_inter.mp hv).2).2
          ((heq he).2 (Finset.mem_inter.mp hv).1)
    have hlt2 : (halfBag D C₂ C₁ t₁ t).card < (D.bag t).card := by
      obtain ⟨hle, heq⟩ := halfBag_card_le_loc hG hmin.symm t
      rcases lt_or_eq_of_le hle with hlt | he
      · exact hlt
      · exfalso
        obtain ⟨v, hv⟩ := ht'.1
        exact (Finset.mem_sdiff.mp (Finset.mem_inter.mp hv).2).2
          ((heq he).2 (Finset.mem_inter.mp hv).1)
    have hun : halfBag D C₁ C₂ t₂ t ∪ halfBag D C₂ C₁ t₁ t ⊆ D.bag t ∪ S := by
      intro v hv
      rcases Finset.mem_union.mp hv with h1 | h2
      · rcases Finset.mem_union.mp h1 with h1a | h1b
        · exact Finset.mem_union_left S (Finset.mem_inter.mp h1a).1
        · exact Finset.mem_union_right _ (Finset.mem_filter.mp h1b).1
      · rcases Finset.mem_union.mp h2 with h2a | h2b
        · exact Finset.mem_union_left S (Finset.mem_inter.mp h2a).1
        · have := (Finset.mem_filter.mp h2b).1
          exact Finset.mem_union_right _ (Finset.mem_inter.mpr
            ⟨(Finset.mem_inter.mp this).2, (Finset.mem_inter.mp this).1⟩)
    have hint : halfBag D C₁ C₂ t₂ t ∩ halfBag D C₂ C₁ t₁ t ⊆ S := fun v hv =>
      Finset.mem_inter.mpr
        ⟨halfBag_subset_C₁ D C₁ C₂ t₂ t (Finset.mem_inter.mp hv).1,
         halfBag_subset_C₁ D C₂ C₁ t₁ t (Finset.mem_inter.mp hv).2⟩
    exact bagPot_split_drop hh hlt1 hlt2 hun hint hS_lt
  -- Pick the witness split node `t*` with `S.card < (D.bag t*).card`.
  obtain ⟨t_star, ht_gt, ht_m1, ht_m2⟩ := exists_split_node hmin.1
  have ht_star_mem : t_star ∈ splitNodes :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ t_star, ht_m1, ht_m2⟩
  -- Sum over all nodes `t`.
  have hsum_kept :
      ∑ t ∈ keptL, bagPot h (halfBag D C₁ C₂ t₂ t) +
      ∑ t ∈ keptR, bagPot h (halfBag D C₂ C₁ t₁ t) =
      ∑ t : Fin D.k,
        ((if t ∈ keptL then bagPot h (halfBag D C₁ C₂ t₂ t) else 0) +
         (if t ∈ keptR then bagPot h (halfBag D C₂ C₁ t₁ t) else 0)) := by
    rw [Finset.sum_add_distrib, ← Finset.sum_filter, ← Finset.sum_filter]
    simp
  have h2sum :
      2 * (∑ t ∈ keptL, bagPot h (halfBag D C₁ C₂ t₂ t) +
           ∑ t ∈ keptR, bagPot h (halfBag D C₂ C₁ t₁ t)) +
        4 ^ (min (D.bag t_star).card h) ≤
      2 * ∑ t : Fin D.k, bagPot h (D.bag t) := by
    rw [hsum_kept]
    rw [Finset.mul_sum, Finset.mul_sum]
    have hpt : ∀ t : Fin D.k,
        2 * ((if t ∈ keptL then bagPot h (halfBag D C₁ C₂ t₂ t) else 0) +
             (if t ∈ keptR then bagPot h (halfBag D C₂ C₁ t₁ t) else 0)) +
          (if t = t_star then 4 ^ (min (D.bag t_star).card h) else 0) ≤
        2 * bagPot h (D.bag t) := by
      intro t
      have hc := hcontrib t
      by_cases hteq : t = t_star
      · subst hteq
        simp only [ht_star_mem, ↓reduceIte] at hc ⊢
        have hd := hsplit_drop t ht_star_mem
        omega
      · simp only [hteq, ↓reduceIte, add_zero]
        by_cases hsp : t ∈ splitNodes
        · simp only [hsp, ↓reduceIte] at hc
          have hd := hsplit_drop t hsp
          exact (Nat.mul_le_mul_left 2 hc).trans (le_trans (Nat.le_add_right _ _) hd)
        · simp only [hsp, ↓reduceIte] at hc
          omega
    have htot := Finset.sum_le_sum fun t (_ : t ∈ Finset.univ) => hpt t
    rw [Finset.sum_add_distrib, Finset.sum_ite_eq' Finset.univ t_star] at htot
    simpa using htot
  have hbagPot_S : bagPot h S = 4 ^ S.card := by
    unfold bagPot; exact ite_eq_right_iff.mpr fun h' => absurd h' (by omega)
  have hSc : (C₁ ∩ C₂).card = S.card := rfl
  have h4_big : 4 * 4 ^ S.card ≤ 4 ^ (min (D.bag t_star).card h) := by
    have hle : S.card + 1 ≤ min (D.bag t_star).card h := by rw [hSc] at ht_gt; omega
    calc 4 * 4 ^ S.card = 4 ^ (S.card + 1) := by rw [Nat.pow_succ, Nat.mul_comm]
      _ ≤ 4 ^ (min (D.bag t_star).card h) := Nat.pow_le_pow_right (by omega) hle
  have h4S_pos : 1 ≤ 4 ^ S.card := Nat.one_le_pow _ _ (by omega)
  change bagPot h S + ∑ t ∈ keptL, _ + ∑ t ∈ keptR, _ < _
  omega

/-! ## Tree decompositions as abstract decompositions -/

/-- A tree decomposition `D` of `G` as an `AbsTD`: the same tree and the same bags. -/
@[expose] noncomputable def TreeDecomp.toAbs {G : Graph} (D : TreeDecomp) (hD : D.IsTreeDecomposition G) :
    AbsTD G where
  k := D.k
  tree := D.tree
  bag t := D.bag t
  isTree := hD.2.2.1
  sub_range t := fun v hv => Finset.mem_range.mpr (hD.2.2.2.2.1 t v hv)
  cover v hv := hD.2.2.2.2.2.1 v hv
  edge_cover e he := hD.2.2.2.2.2.2.1 e he
  conn v hv := hD.2.2.2.2.2.2.2 v hv

/-- The two definitions of `d_{t₁,t₂}(v)` agree. -/
lemma TreeDecomp.vDist_toAbs {G : Graph} {D : TreeDecomp} (hD : D.IsTreeDecomposition G)
    (t₁ t₂ : Fin D.k) (v : ℕ) : MinorDecomp.vDist (D.toAbs hD) t₁ t₂ v = D.vDist t₁ t₂ v := by
  have hT : D.tree.IsTree := hD.2.2.1
  set P := (hT.existsUnique_path t₁ t₂).choose
  have hP : P.IsPath := (hT.existsUnique_path t₁ t₂).choose_spec.1
  have honP : ∀ x : Fin D.k, D.OnPath t₁ t₂ x ↔ x ∈ P.support := by
    intro x
    constructor
    · rintro ⟨p, hp, hx⟩
      have : p = P := (hT.existsUnique_path t₁ t₂).unique hp hP
      exact this ▸ hx
    · exact fun hx => ⟨P, hP, hx⟩
  unfold MinorDecomp.vDist TreeDecomp.vDist
  by_cases hv : (Finset.univ.filter fun t : Fin (D.toAbs hD).k => v ∈ (D.toAbs hD).bag t).Nonempty
  · simp only [hv, ↓reduceDIte]
    apply le_antisymm
    · obtain ⟨t, x, htv, hx, hd⟩ := Nat.sInf_mem (s := {d | ∃ t x : Fin D.k, v ∈ D.bag t ∧
          D.OnPath t₁ t₂ x ∧ D.tree.dist t x = d}) (by
        obtain ⟨t, ht⟩ := hv
        obtain ⟨z, hz, -⟩ := exists_mem_path_pathDist_eq hT t₁ t₂ t
        exact ⟨_, t, z, (Finset.mem_filter.mp ht).2, (honP z).mpr hz, rfl⟩)
      rw [← hd]
      refine (Finset.inf'_le _ ?_).trans (pathDist_le_dist_of_mem hT ((honP x).mp hx))
      classical
      convert (Finset.mem_filter (s := Finset.univ) (p := fun t : Fin D.k => v ∈ D.bag t)).mpr
        ⟨Finset.mem_univ t, htv⟩ using 2
      exact Iff.rfl
    · obtain ⟨t, ht, hte⟩ := Finset.exists_mem_eq_inf' hv (pathDist (D.toAbs hD).tree
        (D.toAbs hD).isTree t₁ t₂)
      rw [hte]
      obtain ⟨z, hz, hze⟩ := exists_mem_path_pathDist_eq hT t₁ t₂ t
      change _ ≤ pathDist D.tree hT t₁ t₂ t
      rw [← hze]
      exact Nat.sInf_le ⟨t, z, (Finset.mem_filter.mp ht).2, (honP z).mpr hz, rfl⟩
  · simp only [hv, ↓reduceDIte]
    have : {d | ∃ t x : Fin D.k, v ∈ D.bag t ∧ D.OnPath t₁ t₂ x ∧ D.tree.dist t x = d} = ∅ := by
      ext d
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      rintro ⟨t, x, htv, -, -⟩
      exact hv ⟨t, Finset.mem_filter.mpr ⟨Finset.mem_univ t, htv⟩⟩
    rw [this, Nat.sInf_empty]

/-- The minimal witness of Lemma 15.22 is minimal in the sense of `IsLocMinWit` for the view. -/
lemma TreeDecomp.IsMinNonLeanWitness.toAbs {G : Graph} {D : TreeDecomp}
    (hD : D.IsTreeDecomposition G) {k : ℕ} {A B : Finset ℕ} {t₁ t₂ : Fin D.k}
    (hw : D.IsMinNonLeanWitness G k A B t₁ t₂) : IsLocMinWit (D.toAbs hD) k A B t₁ t₂ := by
  refine ⟨hw.1, fun A' B' x y h' => hw.2.1 A' B' x y h', fun S' hS' => hw.2.2.1 S' hS',
    fun S' hS' hc => ?_⟩
  have e : ∀ X : Finset ℕ, ∑ v ∈ X, MinorDecomp.vDist (D.toAbs hD) t₁ t₂ v =
      ∑ v ∈ X, D.vDist t₁ t₂ v :=
    fun X => Finset.sum_congr rfl fun v _ => TreeDecomp.vDist_toAbs hD t₁ t₂ v
  rw [e, e]
  exact hw.2.2.2 S' hS' hc

end MinorDecomp
