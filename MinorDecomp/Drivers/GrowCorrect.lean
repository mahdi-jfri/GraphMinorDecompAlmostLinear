module

public import MinorDecomp.Drivers.GrowBuckets
public import MinorDecomp.Drivers.GrowOutputStreams
public import MinorDecomp.Drivers.GrowRelabel
public import MinorDecomp.Drivers.DecomposeBagCount
public import MinorDecomp.TreeDecomp.FibreExpansion
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Data.Finset.Prod
import MinorDecomp.Wram.FastArithHook

/-!
# Correctness and linear output size of saved Grow trees

Each recursive call of `Grow` appends a nonempty list of `GrowSavedNode`
records whose first entry is the call's root and whose later entries point
to earlier parents within the same subtree. This file proves:

1. Any parent-pointer list with `parent < index` defines a tree (`parentTree_isTree`).
2. `GrowSubtree` is preserved by attaching bucketed children from `Split`
   (`growSubtree_step`, Lemma 5.2).
3. Joining the component subtrees at parent `0` yields a valid `Decomposition`
   of `G` with adhesion at most `6 * R` and exact torsos (`growForest_valid`).
4. The total encoded length of the joined decomposition is bounded linearly in
   `G.size + 1` with an explicit computable coefficient (`growForest_output_le`,
   proof of Theorem 2.1).
-/

@[expose] public section

namespace MinorDecomp

open scoped BigOperators

/-! ## Counting undirected torso edges -/

/-- Number of undirected edges `{u, v}` (`u < v`) of `F` with both ends in `V`. -/
noncomputable def torsoEdgeCard (F : SimpleGraph ℕ) (V : Finset ℕ) : ℕ :=
  (@Finset.filter _ (fun p : ℕ × ℕ => p.1 < p.2 ∧ F.Adj p.1 p.2) (Classical.decPred _) (V ×ˢ V)).card

/-- An injective relabeling preserves `torsoEdgeCard`. -/
theorem torsoEdgeCard_relabel {F F' : SimpleGraph ℕ} {V : Finset ℕ}
    (f : ℕ ≃ ℕ) (hAdj : ∀ u v, F'.Adj (f u) (f v) ↔ F.Adj u v) :
    torsoEdgeCard F' (V.image f) = torsoEdgeCard F V := by
  classical
  unfold torsoEdgeCard
  let S := (V ×ˢ V).filter fun p => p.1 < p.2 ∧ F.Adj p.1 p.2
  let S' := ((V.image f) ×ˢ (V.image f)).filter fun p => p.1 < p.2 ∧ F'.Adj p.1 p.2
  let orient (p : ℕ × ℕ) : ℕ × ℕ := if f p.1 < f p.2 then (f p.1, f p.2) else (f p.2, f p.1)
  have hmem : ∀ p ∈ S, orient p ∈ S' := by
    intro p hp
    simp only [S, Finset.mem_filter, Finset.mem_product] at hp
    obtain ⟨⟨h1, h2⟩, hlt, hadj⟩ := hp
    have hne : f p.1 ≠ f p.2 := fun heq => Nat.ne_of_lt hlt (f.injective heq)
    have hadj' : F'.Adj (f p.1) (f p.2) := (hAdj p.1 p.2).mpr hadj
    simp only [S', Finset.mem_filter, Finset.mem_product, orient]
    split_ifs with h
    · exact ⟨⟨Finset.mem_image_of_mem f h1, Finset.mem_image_of_mem f h2⟩, h, hadj'⟩
    · exact ⟨⟨Finset.mem_image_of_mem f h2, Finset.mem_image_of_mem f h1⟩,
        by wr_omega, F'.adj_symm hadj'⟩
  have hinj : ∀ p₁ ∈ S, ∀ p₂ ∈ S, orient p₁ = orient p₂ → p₁ = p₂ := by
    intro p₁ hp₁ p₂ hp₂ heq
    simp only [S, Finset.mem_filter] at hp₁ hp₂
    dsimp only [orient] at heq
    split_ifs at heq with h₁ h₂ h₂
    · exact Prod.ext (f.injective (congrArg Prod.fst heq)) (f.injective (congrArg Prod.snd heq))
    · have h1 := f.injective (congrArg Prod.fst heq)
      have h2 := f.injective (congrArg Prod.snd heq)
      wr_omega
    · have h1 := f.injective (congrArg Prod.fst heq)
      have h2 := f.injective (congrArg Prod.snd heq)
      wr_omega
    · exact Prod.ext (f.injective (congrArg Prod.snd heq)) (f.injective (congrArg Prod.fst heq))
  have hsurj : ∀ q ∈ S', ∃ p ∈ S, orient p = q := by
    intro q hq
    simp only [S', Finset.mem_filter, Finset.mem_product, Finset.mem_image] at hq
    obtain ⟨⟨⟨u, hu, hfu⟩, ⟨v, hv, hfv⟩⟩, hlt, hadj'⟩ := hq
    have hadj : F.Adj u v := (hAdj u v).mp (hfu.symm ▸ hfv.symm ▸ hadj')
    have hne : u ≠ v := fun h => F.loopless.irrefl u (h ▸ hadj)
    by_cases huv : u < v
    · refine ⟨(u, v), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hu, hv⟩, huv, hadj⟩, ?_⟩
      dsimp only [orient]
      rw [hfu, hfv, ite_eq_left hlt]
    · refine ⟨(v, u), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hv, hu⟩, by wr_omega,
        F.adj_symm hadj⟩, ?_⟩
      dsimp only [orient]
      rw [hfu, hfv, ite_eq_right (by wr_omega)]
  have hcard : S.card = S'.card :=
    Finset.card_bij (fun p _ => orient p) hmem hinj
      (fun q hq => let ⟨p, hp, h⟩ := hsurj q hq; ⟨p, hp, h⟩)
  convert hcard.symm using 2 <;> apply Finset.filter_congr_decidable

/-- A deduplicated edge list representing `F` on `V` has length equal to `torsoEdgeCard F V`. -/
theorem edges_length_eq_torsoEdgeCard {F : SimpleGraph ℕ} {V : Finset ℕ} {edges : List (ℕ × ℕ)}
    (hnd : (edges.map fun e => s(e.1, e.2)).Nodup)
    (hloopless : ∀ e ∈ edges, e.1 ≠ e.2)
    (hV : ∀ u v, F.Adj u v → u ∈ V ∧ v ∈ V)
    (hiff : ∀ u v, F.Adj u v ↔ ∃ e ∈ edges, Joins e u v) :
    edges.length = torsoEdgeCard F V := by
  classical
  unfold torsoEdgeCard
  let S := (V ×ˢ V).filter fun p => p.1 < p.2 ∧ F.Adj p.1 p.2
  have hS_eq : (@Finset.filter _ (fun p : ℕ × ℕ => p.1 < p.2 ∧ F.Adj p.1 p.2)
      (Classical.decPred _) (V ×ˢ V)).card = S.card := by
    congr 1; apply Finset.filter_congr_decidable
  rw [hS_eq]
  let orient (e : ℕ × ℕ) : ℕ × ℕ := if e.1 < e.2 then (e.1, e.2) else (e.2, e.1)
  have hnodup_edges : edges.Nodup := hnd.of_map _
  have hcard_eq : edges.length = edges.toFinset.card := (List.toFinset_card_of_nodup hnodup_edges).symm
  rw [hcard_eq]
  refine Finset.card_bij (fun e _ => orient e) ?_ ?_ ?_
  · intro e he
    have heL : e ∈ edges := List.mem_toFinset.mp he
    have hne : e.1 ≠ e.2 := hloopless e heL
    have hadj : F.Adj e.1 e.2 := (hiff e.1 e.2).mpr ⟨e, heL, Or.inl ⟨rfl, rfl⟩⟩
    obtain ⟨h1, h2⟩ := hV e.1 e.2 hadj
    simp only [S, Finset.mem_filter, Finset.mem_product, orient]
    split_ifs with h
    · exact ⟨⟨h1, h2⟩, h, hadj⟩
    · exact ⟨⟨h2, h1⟩, by wr_omega, F.adj_symm hadj⟩
  · intro e₁ he₁ e₂ he₂ heq
    have h1L : e₁ ∈ edges := List.mem_toFinset.mp he₁
    have h2L : e₂ ∈ edges := List.mem_toFinset.mp he₂
    have hsym : s(e₁.1, e₁.2) = s(e₂.1, e₂.2) := by
      dsimp only [orient] at heq
      split_ifs at heq with h₁ h₂ h₂
      · rw [Sym2.eq_iff]; exact Or.inl ⟨congrArg Prod.fst heq, congrArg Prod.snd heq⟩
      · rw [Sym2.eq_iff]; exact Or.inr ⟨congrArg Prod.fst heq, congrArg Prod.snd heq⟩
      · rw [Sym2.eq_iff]; exact Or.inr ⟨congrArg Prod.snd heq, congrArg Prod.fst heq⟩
      · rw [Sym2.eq_iff]; exact Or.inl ⟨congrArg Prod.snd heq, congrArg Prod.fst heq⟩
    obtain ⟨i₁, hi₁, rfl⟩ := List.mem_iff_getElem.mp h1L
    obtain ⟨i₂, hi₂, rfl⟩ := List.mem_iff_getElem.mp h2L
    have hi : i₁ = i₂ :=
      (List.Nodup.getElem_inj_iff hnd (i := i₁) (j := i₂)
        (hi := by simp [hi₁]) (hj := by simp [hi₂])).mp
        (by rw [List.getElem_map, List.getElem_map]; exact hsym)
    subst hi; rfl
  · intro q hq
    simp only [S, Finset.mem_filter, Finset.mem_product] at hq
    obtain ⟨_, hlt, hadj⟩ := hq
    obtain ⟨e, heL, hjoin⟩ := (hiff q.1 q.2).mp hadj
    refine ⟨e, List.mem_toFinset.mpr heL, ?_⟩
    dsimp only [orient]
    rcases hjoin with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [h1, h2, ite_eq_left hlt]
    · rw [h1, h2, ite_eq_right (by wr_omega)]

/-- In any valid tree decomposition of `G` with adhesion at most `a`, the sum of
torso edge counts over all bags is at most `G.m + a * a * D.treeEdges.length`
(proof of Theorem 2.1). -/
theorem sum_torsoEdgeCard_le {G : Graph} {D : TreeDecomp} {a : ℕ}
    (_hG : G.IsValid) (hD : D.IsTreeDecomposition G) (ha : D.AdhesionAtMost a) :
    (∑ t : Fin D.k, torsoEdgeCard (D.torso G t) (D.bag t)) ≤
      G.m + a * a * D.treeEdges.length := by
  classical
  -- Split each bag's torso edges into non-adhesion edges (unique owner in G) and adhesion edges.
  let Ebag (t : Fin D.k) := (D.bag t ×ˢ D.bag t).filter fun p => p.1 < p.2 ∧ (D.torso G t).Adj p.1 p.2
  let isAdh (t : Fin D.k) (p : ℕ × ℕ) : Prop :=
    ∃ s : Fin D.k, D.tree.Adj t s ∧ p.1 ∈ D.bag s ∧ p.2 ∈ D.bag s
  let Eorig (t : Fin D.k) := (Ebag t).filter fun p => ¬ isAdh t p
  let Eadh (t : Fin D.k) := (Ebag t).filter fun p => isAdh t p
  have hsplit (t : Fin D.k) :
      torsoEdgeCard (D.torso G t) (D.bag t) = (Eorig t).card + (Eadh t).card := by
    have hEbag : torsoEdgeCard (D.torso G t) (D.bag t) = (Ebag t).card := by
      unfold torsoEdgeCard; congr 1; apply Finset.filter_congr_decidable
    have hunion : Eorig t ∪ Eadh t = Ebag t := by
      ext x; simp only [Eorig, Eadh, Finset.mem_union, Finset.mem_filter]; tauto
    have hdisj : Disjoint (Eorig t) (Eadh t) :=
      Finset.disjoint_filter.mpr fun _ _ h1 h2 => h1 h2
    rw [hEbag, ← hunion, Finset.card_union_of_disjoint hdisj]
  simp_rw [hsplit, Finset.sum_add_distrib]
  apply Nat.add_le_add
  · -- Non-adhesion pairs `(t, p)` inject into `G`'s edges (`Fin G.m`).
    have huniq : ∀ t₁ t₂ : Fin D.k, ∀ p, p ∈ Eorig t₁ → p ∈ Eorig t₂ → t₁ = t₂ := by
      intro t₁ t₂ p h1 h2
      by_contra hne
      simp only [Eorig, Ebag, Finset.mem_filter, Finset.mem_product] at h1 h2
      obtain ⟨⟨⟨hu1, hv1⟩, _, _⟩, hna1⟩ := h1
      obtain ⟨⟨⟨hu2, hv2⟩, _, _⟩, _⟩ := h2
      have hcu := hD.2.2.2.2.2.2.2 p.1 (hD.2.2.2.2.1 t₁ p.1 hu1)
      have hcv := hD.2.2.2.2.2.2.2 p.2 (hD.2.2.2.2.1 t₁ p.2 hv1)
      obtain ⟨wu⟩ := hcu.preconnected ⟨t₁, hu1⟩ ⟨t₂, hu2⟩
      obtain ⟨wv⟩ := hcv.preconnected ⟨t₁, hv1⟩ ⟨t₂, hv2⟩
      let pu := (wu.map (SimpleGraph.Embedding.induce _).toHom).toPath
      let pv := (wv.map (SimpleGraph.Embedding.induce _).toHom).toPath
      have hpeq : pu.1 = pv.1 := congrArg Subtype.val ((hD.2.2.1.2.subsingleton_path t₁ t₂).elim pu pv)
      cases hp : pu.1 with
      | nil => exact hne rfl
      | @cons _ s _ hadj rest =>
        have hs_pu : s ∈ pu.1.support := by
          rw [hp]
          exact List.mem_cons_of_mem _ (SimpleGraph.Walk.start_mem_support rest)
        have hs_pv : s ∈ pv.1.support := by
          rw [← hpeq, hp]
          exact List.mem_cons_of_mem _ (SimpleGraph.Walk.start_mem_support rest)
        have hsu : s ∈ (wu.map (SimpleGraph.Embedding.induce _).toHom).support :=
          SimpleGraph.Walk.support_toPath_subset_support _ hs_pu
        have hsv : s ∈ (wv.map (SimpleGraph.Embedding.induce _).toHom).support :=
          SimpleGraph.Walk.support_toPath_subset_support _ hs_pv
        rw [SimpleGraph.Walk.support_map] at hsu hsv
        obtain ⟨⟨s', hs'u⟩, _, rfl⟩ := List.mem_map.mp hsu
        obtain ⟨⟨s'', hs''v⟩, _, hsEq⟩ := List.mem_map.mp hsv
        have hmem_v : p.2 ∈ D.bag s' := by
          have hs'' : s'' = s' := hsEq
          rw [← hs'']; exact hs''v
        exact hna1 ⟨s', hadj, hs'u, hmem_v⟩
    -- Map each `(t, p)` in `Σ t, Eorig t` to an undirected edge index `< G.m`.
    let U := Finset.univ.sigma Eorig
    have hcardU : ∑ t : Fin D.k, (Eorig t).card = U.card := (Finset.card_sigma _ _).symm
    rw [hcardU]
    have hexEdge : ∀ x ∈ U, ∃ i : Fin G.m, Joins (G.edge i) x.2.1 x.2.2 := by
      intro x hx
      simp only [U, Finset.mem_sigma, Finset.mem_univ, true_and, Eorig, Ebag, Finset.mem_filter] at hx
      obtain ⟨⟨_, _, hadj⟩, hna⟩ := hx
      obtain ⟨_, _, _, hGadj | hadh⟩ := hadj
      · obtain ⟨_, e, he, hj⟩ := hGadj
        obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp he
        exact ⟨⟨i, hi⟩, hj⟩
      · exact (hna hadh).elim
    let pickNat (x : Σ _ : Fin D.k, ℕ × ℕ) : ℕ :=
      if h : x ∈ U then (hexEdge x h).choose.val else 0
    have hmaps : Set.MapsTo pickNat (U : Set _) (Finset.range G.m : Set ℕ) := by
      intro x hx
      have hx' : x ∈ U := Finset.mem_coe.mp hx
      simp only [Finset.mem_coe, Finset.mem_range, pickNat]
      rw [dite_eq_left_of_eq_true (eq_true hx')]
      exact (hexEdge x hx').choose.isLt
    have hinj : Set.InjOn pickNat (U : Set _) := by
      intro x₁ hx₁ x₂ hx₂ heq
      have hx₁' : x₁ ∈ U := Finset.mem_coe.mp hx₁
      have hx₂' : x₂ ∈ U := Finset.mem_coe.mp hx₂
      dsimp only [pickNat] at heq
      rw [dite_eq_left_of_eq_true (eq_true hx₁'), dite_eq_left_of_eq_true (eq_true hx₂')] at heq
      have hfin : (hexEdge x₁ hx₁').choose = (hexEdge x₂ hx₂').choose := Fin.ext heq
      have hj1 := (hexEdge x₁ hx₁').choose_spec
      have hj2 := (hexEdge x₂ hx₂').choose_spec
      rw [hfin] at hj1
      have hlt1 : x₁.2.1 < x₁.2.2 := (Finset.mem_filter.mp (Finset.mem_filter.mp
        (Finset.mem_sigma.mp hx₁').2).1).2.1
      have hlt2 : x₂.2.1 < x₂.2.2 := (Finset.mem_filter.mp (Finset.mem_filter.mp
        (Finset.mem_sigma.mp hx₂').2).1).2.1
      have hp : x₁.2 = x₂.2 := by
        rcases hj1 with ⟨a1, b1⟩ | ⟨a1, b1⟩ <;> rcases hj2 with ⟨a2, b2⟩ | ⟨a2, b2⟩
        · exact Prod.ext (a1.symm.trans a2) (b1.symm.trans b2)
        · wr_omega
        · wr_omega
        · exact Prod.ext (b1.symm.trans b2) (a1.symm.trans a2)
      have ht : x₁.1 = x₂.1 := huniq x₁.1 x₂.1 x₁.2 (Finset.mem_sigma.mp hx₁').2
        (hp ▸ (Finset.mem_sigma.mp hx₂').2)
      exact Sigma.ext ht (heq_of_eq hp)
    exact (Finset.card_le_card_of_injOn pickNat hmaps hinj).trans_eq (Finset.card_range G.m)
  · -- Adhesion pairs: cover by pairs `(s, p)` across all directed edges of `D.treeEdges`.
    let adhPairs (u v : ℕ) : Finset (ℕ × ℕ) :=
      ((D.bag u ∩ D.bag v) ×ˢ (D.bag u ∩ D.bag v)).filter fun p => p.1 < p.2
    have hEadh_sub (t : Fin D.k) :
        Eadh t ⊆ (Finset.univ.filter fun s : Fin D.k => D.tree.Adj t s).biUnion fun s =>
          adhPairs t.val s.val := by
      intro p hp
      simp only [Eadh, Ebag, Finset.mem_filter, Finset.mem_product] at hp
      obtain ⟨⟨⟨hu, hv⟩, hlt, _⟩, s, hadj, hus, hvs⟩ := hp
      refine Finset.mem_biUnion.mpr ⟨s, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hadj⟩, ?_⟩
      simp only [adhPairs, Finset.mem_filter, Finset.mem_product, Finset.mem_inter]
      exact ⟨⟨⟨hu, hus⟩, ⟨hv, hvs⟩⟩, hlt⟩
    -- Tighter bound: `2 * (adhPairs u v).card ≤ (B_u ∩ B_v).card * (B_u ∩ B_v).card`!
    have htwo (u v : ℕ) : 2 * (adhPairs u v).card ≤ (D.bag u ∩ D.bag v).card * (D.bag u ∩ D.bag v).card := by
      let A := D.bag u ∩ D.bag v
      let S1 := (A ×ˢ A).filter fun p => p.1 < p.2
      let S2 := (A ×ˢ A).filter fun p => p.2 < p.1
      have hdisj : Disjoint S1 S2 := by
        rw [Finset.disjoint_left]
        intro p h1 h2
        simp only [S1, S2, Finset.mem_filter] at h1 h2
        wr_omega
      have hsub : S1 ∪ S2 ⊆ A ×ˢ A := Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _)
      have hswap : S1.card = S2.card := by
        refine Finset.card_bij (fun p _ => (p.2, p.1)) ?_ ?_ ?_
        · intro p hp; simp only [S1, S2, Finset.mem_filter, Finset.mem_product] at hp ⊢
          exact ⟨⟨hp.1.2, hp.1.1⟩, hp.2⟩
        · intro p₁ _ p₂ _ heq; exact Prod.ext (congrArg Prod.snd heq) (congrArg Prod.fst heq)
        · intro q hq; simp only [S1, S2, Finset.mem_filter, Finset.mem_product] at hq ⊢
          exact ⟨(q.2, q.1), ⟨⟨hq.1.2, hq.1.1⟩, hq.2⟩, rfl⟩
      have hle := Finset.card_le_card hsub
      rw [Finset.card_union_of_disjoint hdisj, ← hswap, Finset.card_product] at hle
      change 2 * S1.card ≤ A.card * A.card
      wr_omega
    -- Sum over all directed edges `(t, s)` of `D.tree`: each undirected edge in `D.treeEdges`
    -- appears in both directions, contributing `2 * (adhPairs e.1 e.2).card ≤ a * a`.
    have hstep1 : ∑ t : Fin D.k, (Eadh t).card ≤
        ∑ t : Fin D.k, ∑ s ∈ Finset.univ.filter (fun s : Fin D.k => D.tree.Adj t s),
          (adhPairs t.val s.val).card := by
      apply Finset.sum_le_sum
      intro t _
      exact (Finset.card_le_card (hEadh_sub t)).trans Finset.card_biUnion_le
    -- Each `(t, s)` with `D.tree.Adj t s` corresponds to an entry `e ∈ D.treeEdges` with
    -- `(e.1 = t ∧ e.2 = s) ∨ (e.1 = s ∧ e.2 = t)`.
    let dirEdges := Finset.univ.sigma fun t : Fin D.k =>
      Finset.univ.filter fun s : Fin D.k => D.tree.Adj t s
    have hdir_sum : (∑ t : Fin D.k, ∑ s ∈ Finset.univ.filter (fun s : Fin D.k => D.tree.Adj t s),
        (adhPairs t.val s.val).card) =
        ∑ p ∈ dirEdges, (adhPairs p.1.val p.2.val).card :=
      (Finset.sum_sigma (s := Finset.univ)
        (t := fun t : Fin D.k => Finset.univ.filter fun s : Fin D.k => D.tree.Adj t s)
        (f := fun p => (adhPairs p.1.val p.2.val).card)).symm
    have hdir_le : (∑ p ∈ dirEdges, (adhPairs p.1.val p.2.val).card) ≤
        (D.treeEdges.map fun e => 2 * (adhPairs e.1 e.2).card).sum := by
      -- Map `D.treeEdges` to pairs `(e.1, e.2)` and `(e.2, e.1)` covering `dirEdges`.
      have hsym (u v : ℕ) : (adhPairs u v).card = (adhPairs v u).card := by
        simp only [adhPairs, Finset.inter_comm]
      have hrec : ∀ es : List (ℕ × ℕ),
          ∀ S : Finset (Σ _ : Fin D.k, Fin D.k),
            (∀ p ∈ S, ∃ e ∈ es, (e.1 = p.1.val ∧ e.2 = p.2.val) ∨ (e.1 = p.2.val ∧ e.2 = p.1.val)) →
            (∀ p ∈ S, p.1 ≠ p.2) →
            (∑ p ∈ S, (adhPairs p.1.val p.2.val).card) ≤
              (es.map fun e => 2 * (adhPairs e.1 e.2).card).sum := by
        intro es
        induction es with
        | nil =>
          intro S hcov _
          have hS : S = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun p hp => by
            obtain ⟨_, he, _⟩ := hcov p hp; simp at he
          simp [hS]
        | cons e es ih =>
          intro S hcov hne
          let Se := S.filter fun p => (e.1 = p.1.val ∧ e.2 = p.2.val) ∨ (e.1 = p.2.val ∧ e.2 = p.1.val)
          let Srest := S.filter fun p => ¬ ((e.1 = p.1.val ∧ e.2 = p.2.val) ∨ (e.1 = p.2.val ∧ e.2 = p.1.val))
          have hsplitS : ∑ p ∈ S, (adhPairs p.1.val p.2.val).card =
              (∑ p ∈ Se, (adhPairs p.1.val p.2.val).card) +
              (∑ p ∈ Srest, (adhPairs p.1.val p.2.val).card) :=
            (Finset.sum_filter_add_sum_filter_not S _ _).symm
          rw [hsplitS, List.map_cons, List.sum_cons]
          apply Nat.add_le_add
          · have hSe_card : Se.card ≤ 2 := by
              -- Every `p ∈ Se` is uniquely determined by whether `p.1.val = e.1` (at most 2 choices).
              let f : (Σ _ : Fin D.k, Fin D.k) → Bool := fun p => decide (p.1.val = e.1)
              have hinjSe : Set.InjOn f (Se : Set _) := by
                intro p₁ hp₁ p₂ hp₂ heqf
                have h1 := (Finset.mem_filter.mp hp₁).2
                have h2 := (Finset.mem_filter.mp hp₂).2
                have hne1 := hne p₁ (Finset.mem_filter.mp hp₁).1
                have hne2 := hne p₂ (Finset.mem_filter.mp hp₂).1
                have he12 : e.1 ≠ e.2 := by
                  rcases h1 with ⟨ha, hb⟩ | ⟨ha, hb⟩ <;> intro h <;> apply hne1 <;>
                    exact Fin.ext (by wr_omega)
                rcases h1 with ⟨ha1, hb1⟩ | ⟨ha1, hb1⟩ <;> rcases h2 with ⟨ha2, hb2⟩ | ⟨ha2, hb2⟩
                · exact Sigma.ext (Fin.ext (by wr_omega)) (heq_of_eq (Fin.ext (by wr_omega)))
                · dsimp only [f] at heqf; rw [← ha1, ← hb2] at heqf; simp [he12.symm] at heqf
                · dsimp only [f] at heqf; rw [← hb1, ← ha2] at heqf; simp [he12.symm] at heqf
                · exact Sigma.ext (Fin.ext (by wr_omega)) (heq_of_eq (Fin.ext (by wr_omega)))
              have := Finset.card_le_card_of_injOn f (fun _ _ => Finset.mem_univ _) hinjSe
              simpa using this
            calc ∑ p ∈ Se, (adhPairs p.1.val p.2.val).card
                = ∑ _p ∈ Se, (adhPairs e.1 e.2).card := by
                  apply Finset.sum_congr rfl
                  intro p hp
                  rcases (Finset.mem_filter.mp hp).2 with ⟨h1, h2⟩ | ⟨h1, h2⟩
                  · rw [← h1, ← h2]
                  · rw [← h1, ← h2, hsym]
              _ = Se.card * (adhPairs e.1 e.2).card := by simp
              _ ≤ 2 * (adhPairs e.1 e.2).card := Nat.mul_le_mul_right _ hSe_card
          · apply ih Srest
            · intro p hp
              obtain ⟨hpS, hnot⟩ := Finset.mem_filter.mp hp
              obtain ⟨e', he', hj⟩ := hcov p hpS
              rcases List.mem_cons.mp he' with rfl | hmem
              · exact (hnot hj).elim
              · exact ⟨e', hmem, hj⟩
            · intro p hp; exact hne p (Finset.mem_filter.mp hp).1
      apply hrec D.treeEdges dirEdges
      · intro p hp
        have hadj : D.tree.Adj p.1 p.2 := (Finset.mem_filter.mp (Finset.mem_sigma.mp hp).2).2
        obtain ⟨_, e, he, hj⟩ := hadj
        exact ⟨e, he, hj⟩
      · intro p hp
        have hadj : D.tree.Adj p.1 p.2 := (Finset.mem_filter.mp (Finset.mem_sigma.mp hp).2).2
        exact hadj.1
    have hsum_edges : (D.treeEdges.map fun e => 2 * (adhPairs e.1 e.2).card).sum ≤
        a * a * D.treeEdges.length := by
      have hEach : ∀ e ∈ D.treeEdges, 2 * (adhPairs e.1 e.2).card ≤ a * a := by
        intro e he
        obtain ⟨h1, h2, hne⟩ := hD.1 e he
        have hadj : D.tree.Adj ⟨e.1, h1⟩ ⟨e.2, h2⟩ :=
          ⟨fun h => hne (congrArg Fin.val h), e, he, Or.inl ⟨rfl, rfl⟩⟩
        have hc := ha _ _ hadj
        exact (htwo e.1 e.2).trans (Nat.mul_le_mul hc hc)
      clear hstep1 hdir_sum hdir_le
      generalize hEs : D.treeEdges = es at hEach ⊢
      clear hEs
      induction es with
      | nil => simp
      | cons e es ih =>
        have h1 := hEach e List.mem_cons_self
        have h2 := ih (fun f hf => hEach f (List.mem_cons_of_mem _ hf))
        simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.mul_add, Nat.mul_one]
        wr_omega
    exact hstep1.trans (hdir_sum.le.trans (hdir_le.trans hsum_edges))

/-! ## Subtree tree decomposition of saved Grow nodes -/

/-- The local tree decomposition of a slice of saved Grow nodes starting at global index `base`. -/
def growSavedSubtreeTD (base : ℕ) (xs : List GrowSavedNode) : TreeDecomp :=
  ⟨xs.map GrowSavedNode.bag, (xs.zipIdx.drop 1).map fun (x, i) => (x.parent - base, i)⟩

theorem growSavedSubtreeTD_k (base : ℕ) (xs : List GrowSavedNode) :
    (growSavedSubtreeTD base xs).k = xs.length := by
  simp [growSavedSubtreeTD, TreeDecomp.k]

theorem growSavedSubtreeTD_zero (xs : List GrowSavedNode) :
    growSavedSubtreeTD 0 xs = (growSavedDecomposition xs).td := by
  simp [growSavedSubtreeTD, growSavedDecomposition]

theorem growSavedSubtreeTD_bag (base : ℕ) (xs : List GrowSavedNode) {i : ℕ} (hi : i < xs.length) :
    (growSavedSubtreeTD base xs).bag i = (xs[i]'hi).bag.toFinset := by
  simp only [TreeDecomp.bag, growSavedSubtreeTD]
  rw [List.getD_eq_getElem _ _ (by simp [hi]), List.getElem_map]

theorem growSavedSubtreeTD_treeEdges_length (base : ℕ) (xs : List GrowSavedNode) :
    (growSavedSubtreeTD base xs).treeEdges.length = xs.length - 1 := by
  simp [growSavedSubtreeTD]

/-- Membership characterization for edges of `growSavedSubtreeTD`. -/
theorem mem_growSavedSubtreeTD_treeEdges {base : ℕ} {xs : List GrowSavedNode} {e : ℕ × ℕ} :
    e ∈ (growSavedSubtreeTD base xs).treeEdges ↔
      ∃ (k : ℕ) (hk : k < xs.length), 0 < k ∧ e = ((xs[k]'hk).parent - base, k) := by
  simp only [growSavedSubtreeTD, List.mem_map]
  constructor
  · rintro ⟨⟨x, i⟩, hmem, rfl⟩
    obtain ⟨j, hj, hget⟩ := List.mem_iff_getElem.mp hmem
    simp only [List.length_drop, List.length_zipIdx] at hj
    have hk : j + 1 < xs.length := by wr_omega
    rw [List.getElem_drop, List.getElem_zipIdx] at hget
    have hx : x = xs[1 + j]'(by wr_omega) := (congrArg Prod.fst hget).symm
    have hi : i = 1 + j := by
      have := (congrArg Prod.snd hget).symm
      wr_omega
    refine ⟨1 + j, by wr_omega, by wr_omega, ?_⟩
    subst hi; rw [hx]
  · rintro ⟨k, hk, hkpos, rfl⟩
    refine ⟨(xs[k]'hk, k), ?_, rfl⟩
    have hj : k - 1 < (xs.zipIdx.drop 1).length := by simp; wr_omega
    have hget : (xs.zipIdx.drop 1)[k - 1]'hj = (xs[k]'hk, k) := by
      rw [List.getElem_drop, List.getElem_zipIdx]
      simp [show 1 + (k - 1) = k by wr_omega]
    rw [← hget]
    exact List.getElem_mem hj

/-- Any nonempty list of nodes where each node `k > 0` points to a parent strictly before it
induces a valid tree in `growSavedSubtreeTD`. -/
theorem growSavedSubtreeTD_isTree {base : ℕ} {xs : List GrowSavedNode}
    (hne : 0 < xs.length)
    (hpar : ∀ k (hk : k < xs.length), 0 < k →
      base ≤ (xs[k]'hk).parent ∧ (xs[k]'hk).parent < base + k) :
    let D := growSavedSubtreeTD base xs
    (∀ e ∈ D.treeEdges, e.1 < D.k ∧ e.2 < D.k ∧ e.1 ≠ e.2) ∧
    (D.treeEdges.map fun e => s(e.1, e.2)).Nodup ∧
    D.tree.IsTree := by
  intro D
  have hDk : D.k = xs.length := growSavedSubtreeTD_k base xs
  have hvalid : ∀ e ∈ D.treeEdges, e.1 < D.k ∧ e.2 < D.k ∧ e.1 ≠ e.2 := by
    intro e he
    obtain ⟨k, hk, hkpos, rfl⟩ := mem_growSavedSubtreeTD_treeEdges.mp he
    obtain ⟨hlo, hhi⟩ := hpar k hk hkpos
    refine ⟨by wr_omega, by wr_omega, by wr_omega⟩
  have hnd : (D.treeEdges.map fun e => s(e.1, e.2)).Nodup := by
    rw [List.nodup_iff_injective_getElem]
    intro i j hij
    have hi : i.val < xs.length - 1 := by simpa [D, growSavedSubtreeTD] using i.isLt
    have hj : j.val < xs.length - 1 := by simpa [D, growSavedSubtreeTD] using j.isLt
    have hget (m : Fin (D.treeEdges.map fun e => s(e.1, e.2)).length)
        (hm : m.val < xs.length - 1) :
        (D.treeEdges.map fun e => s(e.1, e.2))[m.val] =
          s((xs[m.val + 1]'(by wr_omega)).parent - base, m.val + 1) := by
      simp [D, growSavedSubtreeTD, Nat.add_comm]
    dsimp only at hij
    rw [hget i hi, hget j hj, Sym2.eq_iff] at hij
    have hpi := hpar (i.val + 1) (by wr_omega) (by wr_omega)
    have hpj := hpar (j.val + 1) (by wr_omega) (by wr_omega)
    rcases hij with ⟨_, h2⟩ | ⟨h1, h2⟩
    · exact Fin.ext (by wr_omega)
    · exact Fin.ext (by wr_omega)
  -- Connectedness: every `i : Fin D.k` reaches `0`.
  have hreach0 : ∀ n (hn : n < D.k), D.tree.Reachable ⟨0, by wr_omega⟩ ⟨n, hn⟩ := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro hn
      by_cases h0 : n = 0
      · subst h0; exact .rfl
      · have hn_xs : n < xs.length := by wr_omega
        obtain ⟨hlo, hhi⟩ := hpar n hn_xs (by wr_omega)
        let p := (xs[n]'hn_xs).parent - base
        have hp_lt : p < n := by wr_omega
        have hp_k : p < D.k := by wr_omega
        have hadj : D.tree.Adj ⟨p, hp_k⟩ ⟨n, hn⟩ := by
          refine ⟨fun h => by have := congrArg Fin.val h; dsimp at this; wr_omega, (p, n), ?_, Or.inl ⟨rfl, rfl⟩⟩
          exact mem_growSavedSubtreeTD_treeEdges.mpr ⟨n, hn_xs, by wr_omega, rfl⟩
        exact (ih p hp_lt hp_k).trans ⟨.cons hadj .nil⟩
  have hconn : D.tree.Connected := by
    have : Nonempty (Fin D.k) := ⟨⟨0, by wr_omega⟩⟩
    exact { preconnected := fun u v => (hreach0 u.val u.isLt).symm.trans (hreach0 v.val v.isLt)
            nonempty := ‹_› }
  -- Edge count: bijection `Fin (xs.length - 1) ≃ D.tree.edgeSet`.
  have hcardE : Nat.card D.tree.edgeSet = xs.length - 1 := by
    let edgeOf (i : Fin (xs.length - 1)) : D.tree.edgeSet :=
      let k := i.val + 1
      have hk : k < xs.length := by wr_omega
      have hp := hpar k hk (by wr_omega)
      ⟨s(⟨(xs[k]'hk).parent - base, by wr_omega⟩, ⟨k, by wr_omega⟩), by
        rw [SimpleGraph.mem_edgeSet]
        exact ⟨fun h => by have := congrArg Fin.val h; dsimp at this; wr_omega,
          ((xs[k]'hk).parent - base, k),
          mem_growSavedSubtreeTD_treeEdges.mpr ⟨k, hk, by wr_omega, rfl⟩,
          Or.inl ⟨rfl, rfl⟩⟩⟩
    have hbij : Function.Bijective edgeOf := by
      constructor
      · intro i j hij
        have heq := congrArg Subtype.val hij
        dsimp only [edgeOf] at heq
        rw [Sym2.eq_iff] at heq
        have hpi := hpar (i.val + 1) (by wr_omega) (by wr_omega)
        have hpj := hpar (j.val + 1) (by wr_omega) (by wr_omega)
        rcases heq with ⟨_, h2⟩ | ⟨h1, h2⟩
        · exact Fin.ext (by have := congrArg Fin.val h2; dsimp at this; wr_omega)
        · have h1' := congrArg Fin.val h1; have h2' := congrArg Fin.val h2
          dsimp at h1' h2'; wr_omega
      · rintro ⟨e, he⟩
        induction e using Sym2.ind with
        | _ u v =>
          rw [SimpleGraph.mem_edgeSet] at he
          obtain ⟨_, ed, hed, hjoin⟩ := he
          obtain ⟨k, hk, hkpos, rfl⟩ := mem_growSavedSubtreeTD_treeEdges.mp hed
          refine ⟨⟨k - 1, by wr_omega⟩, Subtype.ext ?_⟩
          dsimp only [edgeOf]
          have hkk : k - 1 + 1 = k := by wr_omega
          have hpar_eq : (xs[k - 1 + 1]'(by wr_omega)).parent - base = (xs[k]'hk).parent - base := by
            simp only [hkk]
          rw [Sym2.eq_iff]
          rcases hjoin with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · exact Or.inl ⟨Fin.ext (by dsimp; rw [hpar_eq]; exact h1), Fin.ext (by dsimp; wr_omega)⟩
          · exact Or.inr ⟨Fin.ext (by dsimp; rw [hpar_eq]; exact h1), Fin.ext (by dsimp; wr_omega)⟩
    have h := Nat.card_congr (Equiv.ofBijective edgeOf hbij)
    simpa [Nat.card_fin] using h.symm
  have htree : D.tree.IsTree := by
    rw [SimpleGraph.isTree_iff_connected_and_card]
    refine ⟨hconn, ?_⟩
    rw [hcardE, Nat.card_fin, hDk]
    wr_omega
  exact ⟨hvalid, hnd, htree⟩

/-! ## Inductive invariant for a saved Grow subtree -/

/-- Exact torso of node `t` in a `GrowSubtree`: at the subtree root `0` we complete
the incoming boundary `X`, while at internal nodes `t > 0` the local torso is already final. -/
def growSubtreeTorso (G : Graph) (D : TreeDecomp) (X : Finset ℕ) (t : Fin D.k) : SimpleGraph ℕ :=
  if t.val = 0 then addClique (D.torso G t) X else D.torso G t

/-- The mathematical specification of the saved nodes appended by `Grow(U, X)` starting at
global node index `base` with parent `parent`. -/
def GrowSubtree (H G : Graph) (R β L base parent : ℕ)
    (U X : Finset ℕ) (xs : List GrowSavedNode) : Prop :=
  ∃ hne : 0 < xs.length,
    xs.length ≤ U.card ∧
    (xs[0]'hne).parent = parent ∧
    (∀ k (hk : k < xs.length), 0 < k →
      base ≤ (xs[k]'hk).parent ∧ (xs[k]'hk).parent < base + k) ∧
    (∀ x ∈ xs, x.bag.Nodup ∧ x.bag.toFinset ⊆ U ∪ X) ∧
    X ⊆ (xs[0]'hne).bag.toFinset ∧
    let D := growSavedSubtreeTD base xs
    D.IsTreeDecompositionOn (U ∪ X)
      ((TreeDecomp.edgesIn G (U ∪ X)).filter fun e => decide (e.1 ∈ U ∨ e.2 ∈ U)) ∧
    D.AdhesionAtMost (6 * R) ∧
    ∀ t : Fin D.k,
      let F := growSubtreeTorso G D X t
      let x := xs[t.val]'(by simpa [D, growSavedSubtreeTD_k] using t.isLt)
      match x.drawing with
      | none => (D.bag t).card ≤ β
      | some A =>
          A.IsAlmostEmbedding F (D.bag t) ∧ A.BoundedBy β ∧
          ¬ H.EmbedsIn A.map.eulerChar A.map.IsOrientable ∧
          A.encode.length ≤ L * ((D.bag t).card + torsoEdgeCard F (D.bag t) + 1)

/-! ## List offset helpers for concatenating child subtrees -/

/-- Starting global index of child `c` after `base0` and the preceding child lists. -/
def childOffset (subs : ℕ → List GrowSavedNode) (c : ℕ) : ℕ :=
  ((List.range c).map fun j => (subs j).length).sum

theorem childOffset_zero (subs : ℕ → List GrowSavedNode) :
    childOffset subs 0 = 0 := rfl

theorem childOffset_succ (subs : ℕ → List GrowSavedNode) (c : ℕ) :
    childOffset subs (c + 1) = childOffset subs c + (subs c).length := by
  simp [childOffset, List.range_succ]

/-- Concatenation of child lists `0, …, count - 1`. -/
def concatChildren (subs : ℕ → List GrowSavedNode) (count : ℕ) : List GrowSavedNode :=
  (List.range count).flatMap subs

theorem concatChildren_length (subs : ℕ → List GrowSavedNode) (count : ℕ) :
    (concatChildren subs count).length = childOffset subs count := by
  simp [concatChildren, childOffset, List.length_flatMap]

theorem concatChildren_succ (subs : ℕ → List GrowSavedNode) (count : ℕ) :
    concatChildren subs (count + 1) = concatChildren subs count ++ subs count := by
  simp [concatChildren, List.range_succ]

/-- Locate an element inside `concatChildren subs count` by its child index and local offset. -/
theorem concatChildren_getElem (subs : ℕ → List GrowSavedNode) {count c j : ℕ}
    (hc : c < count) (hj : j < (subs c).length) :
    ∃ hlt : childOffset subs c + j < (concatChildren subs count).length,
      (concatChildren subs count)[childOffset subs c + j]'hlt = (subs c)[j]'hj := by
  induction count with
  | zero => wr_omega
  | succ m ih =>
    by_cases hcm : c < m
    · obtain ⟨hlt, heq⟩ := ih hcm
      have hlt' : childOffset subs c + j < (concatChildren subs (m + 1)).length := by
        rw [concatChildren_succ, List.length_append]; wr_omega
      refine ⟨hlt', ?_⟩
      rw [List.getElem_of_eq (concatChildren_succ subs m) hlt', List.getElem_append_left hlt, heq]
    · have hce : c = m := by wr_omega
      subst hce
      have hlen : (concatChildren subs c).length = childOffset subs c := concatChildren_length subs c
      have hlt' : childOffset subs c + j < (concatChildren subs (c + 1)).length := by
        rw [concatChildren_succ, List.length_append, hlen]; wr_omega
      refine ⟨hlt', ?_⟩
      rw [List.getElem_of_eq (concatChildren_succ subs c) hlt',
        List.getElem_append_right (by wr_omega)]
      simp [hlen]

/-- Decompose any index into `concatChildren subs count` into a unique child `c` and offset `j`. -/
theorem concatChildren_locate (subs : ℕ → List GrowSavedNode) {count idx : ℕ}
    (hidx : idx < (concatChildren subs count).length) :
    ∃ (c : ℕ) (_ : c < count) (j : ℕ) (hj : j < (subs c).length),
      idx = childOffset subs c + j ∧
      (concatChildren subs count)[idx]'hidx = (subs c)[j]'hj := by
  induction count with
  | zero => simp [concatChildren] at hidx
  | succ m ih =>
    have hidx' : idx < (concatChildren subs m).length + (subs m).length := by
      simpa only [concatChildren_succ, List.length_append] using hidx
    rw [concatChildren_length] at hidx'
    by_cases hlt : idx < childOffset subs m
    · have hlt' : idx < (concatChildren subs m).length := by
        rwa [concatChildren_length]
      obtain ⟨c, hc, j, hj, hpos, heq⟩ := ih hlt'
      refine ⟨c, by wr_omega, j, hj, hpos, ?_⟩
      rw [List.getElem_of_eq (concatChildren_succ subs m) hidx, List.getElem_append_left hlt', heq]
    · refine ⟨m, Nat.lt_succ_self m, idx - childOffset subs m, by wr_omega, by wr_omega, ?_⟩
      rw [List.getElem_of_eq (concatChildren_succ subs m) hidx,
        List.getElem_append_right (by rw [concatChildren_length]; wr_omega)]
      simp [concatChildren_length]

theorem childOffset_mono (subs : ℕ → List GrowSavedNode) {a b : ℕ} (hab : a ≤ b) :
    childOffset subs a ≤ childOffset subs b := by
  induction b with
  | zero =>
    have ha0 : a = 0 := by wr_omega
    subst ha0
    exact le_rfl
  | succ m ih =>
    by_cases ham : a ≤ m
    · exact (ih ham).trans (by rw [childOffset_succ]; wr_omega)
    · have ha1 : a = m + 1 := by wr_omega
      subst ha1
      exact le_rfl

/-- Uniqueness of `(c, j)` in `concatChildren_locate`. -/
theorem childOffset_unique (subs : ℕ → List GrowSavedNode) {c₁ c₂ j₁ j₂ : ℕ}
    (hj₁ : j₁ < (subs c₁).length) (hj₂ : j₂ < (subs c₂).length)
    (heq : childOffset subs c₁ + j₁ = childOffset subs c₂ + j₂) :
    c₁ = c₂ ∧ j₁ = j₂ := by
  rcases Nat.lt_trichotomy c₁ c₂ with hlt | rfl | hgt
  · have h1 : childOffset subs (c₁ + 1) ≤ childOffset subs c₂ := childOffset_mono subs hlt
    rw [childOffset_succ] at h1; wr_omega
  · exact ⟨rfl, by wr_omega⟩
  · have h1 : childOffset subs (c₂ + 1) ≤ childOffset subs c₁ := childOffset_mono subs hgt
    rw [childOffset_succ] at h1; wr_omega

/-! ## Inductive step of `Grow` (Lemma 5.2) -/

/-- Attaching `count` valid child subtrees to the root emitted by `Split` produces a valid
`GrowSubtree` for the parent call `(U, X)` (Lemma 5.2, Section 5). -/
theorem growSubtree_step {H G : Graph} {R β L base parent count : ℕ}
    {U X P : Finset ℕ} {root : GrowSavedNode}
    {C Y : ℕ → Finset ℕ} {subs : ℕ → List GrowSavedNode}
    {F_root : SimpleGraph ℕ}
    (_hG : G.IsValid) (_hR : 0 < R)
    (_hUsub : U ⊆ Finset.range G.n) (_hXsub : X ⊆ Finset.range G.n)
    (_hUX : Disjoint U X)
    (hroot_parent : root.parent = parent)
    (hroot_bag_nd : root.bag.Nodup)
    (hroot_bag_eq : root.bag.toFinset = P)
    (hXP : X ⊆ P) (hPUX : P ⊆ U ∪ X)
    (hretained : (P ∩ U).Nonempty)
    (hC_sub : ∀ c < count, C c ⊆ U \ P)
    (hC_cover : ∀ u ∈ U, u ∉ P → ∃ c < count, u ∈ C c)
    (hC_disj : ∀ c₁ < count, ∀ c₂ < count, c₁ ≠ c₂ → Disjoint (C c₁) (C c₂))
    (hY_sub : ∀ c < count, Y c ⊆ P)
    (hY_card : ∀ c < count, (Y c).card ≤ 6 * R)
    (hnoCross : ∀ c < count, ∀ e ∈ G.edges,
      (e.1 ∈ C c → e.2 ∈ C c ∪ Y c) ∧ (e.2 ∈ C c → e.1 ∈ C c ∪ Y c))
    (hsubs : ∀ c < count,
      GrowSubtree H G R β L (base + 1 + childOffset subs c) base (C c) (Y c) (subs c))
    -- Exact torso identity for `root` (supplied by `Split` + relabeling):
    (hF_root : ∀ u v, F_root.Adj u v ↔
      u ≠ v ∧ u ∈ P ∧ v ∈ P ∧
      (G.adj.Adj u v ∨ (u ∈ X ∧ v ∈ X) ∨ ∃ c < count, u ∈ Y c ∧ v ∈ Y c))
    (hroot_draw : match root.drawing with
      | none => P.card ≤ β
      | some A =>
          A.IsAlmostEmbedding F_root P ∧ A.BoundedBy β ∧
          ¬ H.EmbedsIn A.map.eulerChar A.map.IsOrientable ∧
          A.encode.length ≤ L * (P.card + torsoEdgeCard F_root P + 1)) :
    GrowSubtree H G R β L base parent U X (root :: concatChildren subs count) := by
  classical
  let xs := root :: concatChildren subs count
  let D := growSavedSubtreeTD base xs
  have hne : 0 < xs.length := Nat.succ_pos _
  have hDk : D.k = xs.length := growSavedSubtreeTD_k base xs
  -- Size bound: `xs.length ≤ U.card` by charging root to `P ∩ U` and children to disjoint `C c`.
  have hlen_le : xs.length ≤ U.card := by
    have hC_sum : childOffset subs count ≤ (U \ P).card := by
      have hdisjF : (Finset.range count : Set ℕ).PairwiseDisjoint C := fun c₁ hc₁ c₂ hc₂ hne =>
        hC_disj c₁ (Finset.mem_range.mp hc₁) c₂ (Finset.mem_range.mp hc₂) hne
      have hbi : (Finset.range count).biUnion C ⊆ U \ P :=
        Finset.biUnion_subset.mpr fun c hc => hC_sub c (Finset.mem_range.mp hc)
      calc childOffset subs count
          = ∑ c ∈ Finset.range count, (subs c).length := by
            unfold childOffset
            rw [← List.sum_toFinset _ List.nodup_range, List.toFinset_range]
        _ ≤ ∑ c ∈ Finset.range count, (C c).card := by
            apply Finset.sum_le_sum
            intro c hc
            exact (hsubs c (Finset.mem_range.mp hc)).choose_spec.1
        _ = ((Finset.range count).biUnion C).card := (Finset.card_biUnion hdisjF).symm
        _ ≤ (U \ P).card := Finset.card_le_card hbi
    have hpart : (U \ P).card + (P ∩ U).card = U.card := by
      rw [Finset.inter_comm P U, Finset.card_sdiff_add_card_inter]
    have hpos : 0 < (P ∩ U).card := Finset.card_pos.mpr hretained
    change (concatChildren subs count).length + 1 ≤ U.card
    rw [concatChildren_length]
    wr_omega
  -- Parent bounds for `k > 0`.
  have hpar : ∀ k (hk : k < xs.length), 0 < k →
      base ≤ (xs[k]'hk).parent ∧ (xs[k]'hk).parent < base + k := by
    intro k hk hkpos
    have hidx : k - 1 < (concatChildren subs count).length := by simp [xs] at hk; wr_omega
    have hx_eq : xs[k]'hk = (concatChildren subs count)[k - 1]'hidx := by
      cases k with
      | zero => wr_omega
      | succ k' => rfl
    obtain ⟨c, hc, j, hj, hpos, hget⟩ := concatChildren_locate subs hidx
    rw [hx_eq, hget]
    obtain ⟨hne_c, _, hrp_c, hpar_c, _⟩ := hsubs c hc
    by_cases hj0 : j = 0
    · subst hj0
      rw [hrp_c]
      exact ⟨le_rfl, by wr_omega⟩
    · obtain ⟨hlo, hhi⟩ := hpar_c j hj (by wr_omega)
      exact ⟨by wr_omega, by wr_omega⟩
  -- Nodup and subset bounds for every node in `xs`.
  have hmem_xs : ∀ x ∈ xs, x.bag.Nodup ∧ x.bag.toFinset ⊆ U ∪ X := by
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hchild
    · exact ⟨hroot_bag_nd, hroot_bag_eq.symm ▸ hPUX⟩
    · obtain ⟨idx, hidx, rfl⟩ := List.mem_iff_getElem.mp hchild
      obtain ⟨c, hc, j, hj, _, hget⟩ := concatChildren_locate subs hidx
      rw [hget]
      obtain ⟨_, _, _, _, hbags_c, _⟩ := hsubs c hc
      obtain ⟨hnd_c, hsub_c⟩ := hbags_c _ (List.getElem_mem hj)
      refine ⟨hnd_c, hsub_c.trans (Finset.union_subset ?_ ((hY_sub c hc).trans hPUX))⟩
      exact (hC_sub c hc).trans (Finset.sdiff_subset.trans Finset.subset_union_left)
  -- Tree structure from `growSavedSubtreeTD_isTree`.
  obtain ⟨hD_edges, hD_nd, hD_tree⟩ := growSavedSubtreeTD_isTree hne hpar
  -- Helper: describe `D.tree.Adj` in terms of `root` (0) and the child trees.
  let base_c (c : ℕ) := base + 1 + childOffset subs c
  let Dc (c : ℕ) := growSavedSubtreeTD (base_c c) (subs c)
  have hchild_bag (c : ℕ) (hc : c < count) (j : ℕ) (hj : j < (subs c).length) :
      D.bag (1 + childOffset subs c + j) = (Dc c).bag j := by
    have ⟨hlt, hget⟩ := concatChildren_getElem subs hc hj
    have hlt' : 1 + childOffset subs c + j < xs.length := by simp [xs]; wr_omega
    rw [growSavedSubtreeTD_bag base xs hlt', growSavedSubtreeTD_bag (base_c c) (subs c) hj]
    have hx : xs[1 + childOffset subs c + j]'hlt' = (concatChildren subs count)[childOffset subs c + j]'hlt := by
      have : 1 + childOffset subs c + j = (childOffset subs c + j) + 1 := by wr_omega
      simp [xs, this]
    rw [hx, hget]
  have hroot_bag : D.bag 0 = P := by
    rw [growSavedSubtreeTD_bag base xs hne]
    exact hroot_bag_eq
  -- Exact characterization of `D.treeEdges`.
  have hedge_iff (e : ℕ × ℕ) :
      e ∈ D.treeEdges ↔
        (∃ c < count, e = (0, 1 + childOffset subs c)) ∨
        (∃ c < count, ∃ e' ∈ (Dc c).treeEdges,
          e = (1 + childOffset subs c + e'.1, 1 + childOffset subs c + e'.2)) := by
    rw [mem_growSavedSubtreeTD_treeEdges]
    constructor
    · rintro ⟨k, hk, hkpos, rfl⟩
      have hidx : k - 1 < (concatChildren subs count).length := by simp [xs] at hk; wr_omega
      have hx : xs[k]'hk = (concatChildren subs count)[k - 1]'hidx := by
        cases k with | zero => wr_omega | succ k' => rfl
      obtain ⟨c, hc, j, hj, hpos, hget⟩ := concatChildren_locate subs hidx
      rw [hx, hget]
      obtain ⟨hne_c, _, hrp_c, hpar_c, _⟩ := hsubs c hc
      by_cases hj0 : j = 0
      · subst hj0
        left
        refine ⟨c, hc, Prod.ext ?_ (by wr_omega)⟩
        rw [hrp_c, Nat.sub_self]
      · right
        obtain ⟨hlo, hhi⟩ := hpar_c j hj (by wr_omega)
        refine ⟨c, hc, (((subs c)[j]'hj).parent - base_c c, j),
          mem_growSavedSubtreeTD_treeEdges.mpr ⟨j, hj, by wr_omega, rfl⟩, ?_⟩
        exact Prod.ext (by dsimp [base_c]; wr_omega) (by wr_omega)
    · rintro (⟨c, hc, rfl⟩ | ⟨c, hc, e', he', rfl⟩)
      · obtain ⟨hne_c, _, hrp_c, _⟩ := hsubs c hc
        obtain ⟨hlt, hget⟩ := concatChildren_getElem subs hc hne_c
        refine ⟨1 + childOffset subs c, by simp [xs]; wr_omega, by wr_omega, ?_⟩
        have hx : xs[1 + childOffset subs c]'(by simp [xs]; wr_omega) =
            (concatChildren subs count)[childOffset subs c + 0]'hlt := by
          have : 1 + childOffset subs c = (childOffset subs c + 0) + 1 := by wr_omega
          simp [xs, this]
        rw [hx, hget, hrp_c, Nat.sub_self]
      · obtain ⟨j, hj, hjpos, rfl⟩ := mem_growSavedSubtreeTD_treeEdges.mp he'
        obtain ⟨hlt, hget⟩ := concatChildren_getElem subs hc hj
        obtain ⟨_, _, _, hpar_c, _⟩ := hsubs c hc
        obtain ⟨hlo, _⟩ := hpar_c j hj hjpos
        refine ⟨1 + childOffset subs c + j, by simp [xs]; wr_omega, by wr_omega, ?_⟩
        have hx : xs[1 + childOffset subs c + j]'(by simp [xs]; wr_omega) =
            (concatChildren subs count)[childOffset subs c + j]'hlt := by
          have : 1 + childOffset subs c + j = (childOffset subs c + j) + 1 := by wr_omega
          simp [xs, this]
        rw [hx, hget]
        exact Prod.ext (by dsimp [base_c]; wr_omega) rfl
  -- Exact characterization of `D.tree.Adj`:
  -- 1. Neighbors of `0` are precisely the child roots `1 + childOffset subs c`.
  have hadj_root (t : Fin D.k) :
      D.tree.Adj ⟨0, by wr_omega⟩ t ↔ ∃ c < count, t.val = 1 + childOffset subs c := by
    constructor
    · rintro ⟨hne0, e, he, hjoin⟩
      rcases (hedge_iff e).mp he with ⟨c, hc, rfl⟩ | ⟨c, hc, e', _, rfl⟩
      · rcases hjoin with ⟨_, h2⟩ | ⟨_, h2⟩
        · exact ⟨c, hc, h2.symm⟩
        · change 1 + childOffset subs c = 0 at h2; wr_omega
      · rcases hjoin with ⟨h1, _⟩ | ⟨_, h2⟩
        · change 1 + childOffset subs c + e'.1 = 0 at h1; wr_omega
        · change 1 + childOffset subs c + e'.2 = 0 at h2; wr_omega
    · rintro ⟨c, hc, ht⟩
      refine ⟨fun h => by have := congrArg Fin.val h; dsimp at this; wr_omega,
        (0, 1 + childOffset subs c), (hedge_iff _).mpr (Or.inl ⟨c, hc, rfl⟩),
        Or.inl ⟨rfl, ht.symm⟩⟩
  -- 2. For a child node `t = 1 + childOffset subs c + j`, its neighbors are:
  --    - internal neighbors inside `Dc c` (shifted), PLUS `0` iff `j = 0`.
  have hadj_child (c : ℕ) (hc : c < count) (j : ℕ) (hj : j < (subs c).length) (s : Fin D.k) :
      let t : Fin D.k := ⟨1 + childOffset subs c + j, by
        have := (concatChildren_getElem subs hc hj).choose
        simp [D, growSavedSubtreeTD_k, xs]; wr_omega⟩
      D.tree.Adj t s ↔
        (j = 0 ∧ s.val = 0) ∨
        ∃ j' : Fin (Dc c).k,
          (Dc c).tree.Adj ⟨j, by simpa [Dc, growSavedSubtreeTD_k] using hj⟩ j' ∧
          s.val = 1 + childOffset subs c + j'.val := by
    intro t
    have hDck : (Dc c).k = (subs c).length := growSavedSubtreeTD_k _ _
    constructor
    · rintro ⟨hnets, e, he, hjoin⟩
      rcases (hedge_iff e).mp he with ⟨c', hc', rfl⟩ | ⟨c', hc', e', he', rfl⟩
      · obtain ⟨hne_c', _⟩ := hsubs c' hc'
        rcases hjoin with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · dsimp [t] at h1; wr_omega
        · have hu := childOffset_unique subs (c₁ := c) (c₂ := c') (j₁ := j) (j₂ := 0) hj hne_c'
            (by dsimp [t] at h2; wr_omega)
          exact Or.inl ⟨hu.2, h1.symm⟩
      · obtain ⟨hne_c', _, _, _, _, _, hTD_c', _⟩ := hsubs c' hc'
        obtain ⟨he1, he2, hene⟩ := hTD_c'.1.1 e' he'
        have he1' : e'.1 < (subs c').length := by rw [growSavedSubtreeTD_k] at he1; exact he1
        have he2' : e'.2 < (subs c').length := by rw [growSavedSubtreeTD_k] at he2; exact he2
        rcases hjoin with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · have hu := childOffset_unique subs hj he1' (by dsimp [t] at h1; wr_omega)
          obtain ⟨rfl, rfl⟩ := hu
          right
          refine ⟨⟨e'.2, he2⟩, ⟨fun h => hene (congrArg Fin.val h), e', he', Or.inl ⟨rfl, rfl⟩⟩,
            h2.symm⟩
        · have hu := childOffset_unique subs hj he2' (by dsimp [t] at h2; wr_omega)
          obtain ⟨rfl, rfl⟩ := hu
          right
          refine ⟨⟨e'.1, he1⟩, ⟨fun h => hene (congrArg Fin.val h).symm, e', he', Or.inr ⟨rfl, rfl⟩⟩,
            h1.symm⟩
    · rintro (⟨rfl, hs0⟩ | ⟨j', hadj', hsEq⟩)
      · exact (hadj_root t).mpr ⟨c, hc, by simp [t]⟩ |> fun h =>
          by
            have hs : s = ⟨0, by wr_omega⟩ := Fin.ext hs0
            rw [hs]; exact D.tree.adj_symm h
      · obtain ⟨hjj', e', he', hj'⟩ := hadj'
        refine ⟨fun h => hjj' (Fin.ext (by
            have h' := congrArg Fin.val h
            change 1 + childOffset subs c + j = s.val at h'
            change j = j'.val; wr_omega)),
          (1 + childOffset subs c + e'.1, 1 + childOffset subs c + e'.2),
          (hedge_iff _).mpr (Or.inr ⟨c, hc, e', he', rfl⟩), ?_⟩
        rcases hj' with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · change e'.1 = j at h1; change e'.2 = j'.val at h2
          exact Or.inl ⟨by change 1 + childOffset subs c + e'.1 = 1 + childOffset subs c + j; wr_omega,
            by change 1 + childOffset subs c + e'.2 = s.val; wr_omega⟩
        · change e'.1 = j'.val at h1; change e'.2 = j at h2
          exact Or.inr ⟨by change 1 + childOffset subs c + e'.1 = s.val; wr_omega,
            by change 1 + childOffset subs c + e'.2 = 1 + childOffset subs c + j; wr_omega⟩
  -- Child bag inclusion in `C c ∪ Y c` and `P ∩ child_root = Y c`.
  have hchild_root_inter (c : ℕ) (hc : c < count) :
      P ∩ D.bag (1 + childOffset subs c) = Y c := by
    obtain ⟨hne_c, _, _, _, hbags_c, hY_in_root, _⟩ := hsubs c hc
    have hbr : D.bag (1 + childOffset subs c) = (Dc c).bag 0 := by
      simpa using hchild_bag c hc 0 hne_c
    rw [hbr, growSavedSubtreeTD_bag (base_c c) (subs c) hne_c]
    have hsub := (hbags_c _ (List.getElem_mem hne_c)).2
    ext v
    simp only [Finset.mem_inter]
    constructor
    · rintro ⟨hvP, hvR⟩
      rcases Finset.mem_union.mp (hsub hvR) with hvC | hvY
      · exact ((Finset.mem_sdiff.mp (hC_sub c hc hvC)).2 hvP).elim
      · exact hvY
    · intro hvY
      exact ⟨hY_sub c hc hvY, hY_in_root hvY⟩
  -- Now prove `D.IsTreeDecompositionOn (U ∪ X) ...`.
  have hTD : D.IsTreeDecompositionOn (U ∪ X)
      ((TreeDecomp.edgesIn G (U ∪ X)).filter fun e => decide (e.1 ∈ U ∨ e.2 ∈ U)) := by
    refine ⟨⟨hD_edges, hD_nd, hD_tree, ?_, ?_, ?_, ?_⟩, fun h => ?_⟩
    · -- Bag subset `U ∪ X`.
      intro t
      have ht : t.val < xs.length := by wr_omega
      rw [growSavedSubtreeTD_bag base xs ht]
      exact (hmem_xs _ (List.getElem_mem ht)).2
    · -- Vertex cover.
      intro v hv
      by_cases hvP : v ∈ P
      · exact ⟨⟨0, by wr_omega⟩, hroot_bag.symm ▸ hvP⟩
      · have hvU : v ∈ U := (Finset.mem_union.mp hv).resolve_right (fun hvX => hvP (hXP hvX))
        obtain ⟨c, hc, hvC⟩ := hC_cover v hvU hvP
        obtain ⟨hne_c, _, _, _, _, _, hTD_c, _⟩ := hsubs c hc
        obtain ⟨t', ht'⟩ := hTD_c.1.2.2.2.2.1 v (Finset.mem_union_left _ hvC)
        have hj : t'.val < (subs c).length := by simpa [Dc, growSavedSubtreeTD_k] using t'.isLt
        have hlt := (concatChildren_getElem subs hc hj).choose
        refine ⟨⟨1 + childOffset subs c + t'.val, by simp [D, growSavedSubtreeTD_k, xs]; wr_omega⟩, ?_⟩
        rw [hchild_bag c hc t'.val hj]
        exact ht'
    · -- Edge cover (edges of `G` in `U ∪ X` incident with `U`).
      intro e he
      obtain ⟨heIn, hinc⟩ := List.mem_filter.mp he
      obtain ⟨heG, h1UX, h2UX⟩ := TreeDecomp.mem_edgesIn.mp heIn
      by_cases hboth : e.1 ∈ P ∧ e.2 ∈ P
      · exact ⟨⟨0, by wr_omega⟩, hroot_bag.symm ▸ hboth.1, hroot_bag.symm ▸ hboth.2⟩
      · have hnot : (e.1 ∈ U ∧ e.1 ∉ P) ∨ (e.2 ∈ U ∧ e.2 ∉ P) := by
          by_cases h1P : e.1 ∈ P
          · have h2P : e.2 ∉ P := fun h => hboth ⟨h1P, h⟩
            exact Or.inr ⟨(Finset.mem_union.mp h2UX).resolve_right (fun h => h2P (hXP h)), h2P⟩
          · exact Or.inl ⟨(Finset.mem_union.mp h1UX).resolve_right (fun h => h1P (hXP h)), h1P⟩
        have ⟨c, hc, h1CY, h2CY, hincC⟩ :
            ∃ c < count, e.1 ∈ C c ∪ Y c ∧ e.2 ∈ C c ∪ Y c ∧ (e.1 ∈ C c ∨ e.2 ∈ C c) := by
          rcases hnot with ⟨h1U, h1P⟩ | ⟨h2U, h2P⟩
          · obtain ⟨c, hc, h1C⟩ := hC_cover e.1 h1U h1P
            exact ⟨c, hc, Finset.mem_union_left _ h1C, (hnoCross c hc e heG).1 h1C, Or.inl h1C⟩
          · obtain ⟨c, hc, h2C⟩ := hC_cover e.2 h2U h2P
            exact ⟨c, hc, (hnoCross c hc e heG).2 h2C, Finset.mem_union_left _ h2C, Or.inr h2C⟩
        obtain ⟨_, _, _, _, _, _, hTD_c, _⟩ := hsubs c hc
        have he_c : e ∈ (TreeDecomp.edgesIn G (C c ∪ Y c)).filter fun e => decide (e.1 ∈ C c ∨ e.2 ∈ C c) :=
          List.mem_filter.mpr ⟨TreeDecomp.mem_edgesIn.mpr ⟨heG, h1CY, h2CY⟩, decide_eq_true hincC⟩
        obtain ⟨t', ht1, ht2⟩ := hTD_c.1.2.2.2.2.2.1 e he_c
        have hj : t'.val < (subs c).length := by simpa [Dc, growSavedSubtreeTD_k] using t'.isLt
        have hlt := (concatChildren_getElem subs hc hj).choose
        refine ⟨⟨1 + childOffset subs c + t'.val, by simp [D, growSavedSubtreeTD_k, xs]; wr_omega⟩, ?_, ?_⟩
        · rw [hchild_bag c hc t'.val hj]; exact ht1
        · rw [hchild_bag c hc t'.val hj]; exact ht2
    · -- Connected occurrence subtrees.
      intro v hv
      -- Embed a child walk in `Dc c` into `D` preserving membership of `v`.
      have hlift (c : ℕ) (hc : c < count) (j₁ j₂ : Fin (Dc c).k)
          (hj₁ : v ∈ (Dc c).bag j₁) (hj₂ : v ∈ (Dc c).bag j₂) :
          (D.tree.induce {t : Fin D.k | v ∈ D.bag t}).Reachable
            ⟨⟨1 + childOffset subs c + j₁.val, by
              have h1 : j₁.val < (subs c).length := by simpa [Dc, growSavedSubtreeTD_k] using j₁.isLt
              have := (concatChildren_getElem subs hc h1).choose
              simp [D, growSavedSubtreeTD_k, xs]; wr_omega⟩, by
              have h1 : j₁.val < (subs c).length := by simpa [Dc, growSavedSubtreeTD_k] using j₁.isLt
              simpa [hchild_bag c hc j₁.val h1] using hj₁⟩
            ⟨⟨1 + childOffset subs c + j₂.val, by
              have h2 : j₂.val < (subs c).length := by simpa [Dc, growSavedSubtreeTD_k] using j₂.isLt
              have := (concatChildren_getElem subs hc h2).choose
              simp [D, growSavedSubtreeTD_k, xs]; wr_omega⟩, by
              have h2 : j₂.val < (subs c).length := by simpa [Dc, growSavedSubtreeTD_k] using j₂.isLt
              simpa [hchild_bag c hc j₂.val h2] using hj₂⟩ := by
        obtain ⟨_, _, _, _, _, _, hTD_c, _⟩ := hsubs c hc
        have hvCY : v ∈ C c ∪ Y c := hTD_c.1.2.2.2.1 j₁ v hj₁
        obtain ⟨w⟩ := (hTD_c.1.2.2.2.2.2.2 v hvCY).preconnected ⟨j₁, hj₁⟩ ⟨j₂, hj₂⟩
        let liftHom : ((Dc c).tree.induce {t : Fin (Dc c).k | v ∈ (Dc c).bag t}) →g
            (D.tree.induce {t : Fin D.k | v ∈ D.bag t}) :=
          ⟨fun a =>
            have ha : a.1.val < (subs c).length := by simpa [Dc, growSavedSubtreeTD_k] using a.1.isLt
            ⟨⟨1 + childOffset subs c + a.1.val, by
              have := (concatChildren_getElem subs hc ha).choose
              simp [D, growSavedSubtreeTD_k, xs]; wr_omega⟩,
              by show v ∈ D.bag (1 + childOffset subs c + a.1.val); rw [hchild_bag c hc a.1.val ha]; exact a.2⟩,
           fun {a b} hab => by
            have ha : a.1.val < (subs c).length := by simpa [Dc, growSavedSubtreeTD_k] using a.1.isLt
            exact (hadj_child c hc a.1.val ha _).mpr (Or.inr ⟨b.1, hab, rfl⟩)⟩
        exact ⟨w.map liftHom⟩
      by_cases hvP : v ∈ P
      · -- Every bag containing `v` reaches `0` inside `{t | v ∈ D.bag t}`.
        let r0 : {t : Fin D.k // v ∈ D.bag t} := ⟨⟨0, by wr_omega⟩, hroot_bag.symm ▸ hvP⟩
        have hto0 : ∀ x : {t : Fin D.k // v ∈ D.bag t},
            (D.tree.induce {t : Fin D.k | v ∈ D.bag t}).Reachable r0 x := by
          intro x
          by_cases hx0 : x.1.val = 0
          · have : x = r0 := Subtype.ext (Fin.ext hx0)
            rw [this]
          · have hidx : x.1.val - 1 < (concatChildren subs count).length := by
              have := x.1.isLt; simp [D, growSavedSubtreeTD_k, xs] at this; wr_omega
            obtain ⟨c, hc, j, hj, hpos, _⟩ := concatChildren_locate subs hidx
            have hxEq : x.1.val = 1 + childOffset subs c + j := by wr_omega
            have hDck : (Dc c).k = (subs c).length := growSavedSubtreeTD_k _ _
            have hxj : v ∈ (Dc c).bag j := by
              have hmem := x.2
              rw [show D.bag x.1 = D.bag (1 + childOffset subs c + j) from congrArg D.bag hxEq,
                hchild_bag c hc j hj] at hmem
              exact hmem
            obtain ⟨hne_c, _, _, _, hbags_c, hY_root, _⟩ := hsubs c hc
            have hvCY : v ∈ C c ∪ Y c := (hbags_c _ (List.getElem_mem hj)).2
              (by rwa [← growSavedSubtreeTD_bag (base_c c) (subs c) hj])
            have hvY : v ∈ Y c := (Finset.mem_union.mp hvCY).resolve_left fun hvC =>
              (Finset.mem_sdiff.mp (hC_sub c hc hvC)).2 hvP
            have hv_r : v ∈ (Dc c).bag 0 := by
              rw [growSavedSubtreeTD_bag (base_c c) (subs c) hne_c]
              exact hY_root hvY
            have hstep0 : (D.tree.induce {t : Fin D.k | v ∈ D.bag t}).Adj r0
                ⟨⟨1 + childOffset subs c + 0, by
                  have := (concatChildren_getElem subs hc hne_c).choose
                  simp [D, growSavedSubtreeTD_k, xs]; wr_omega⟩, by
                  show v ∈ D.bag (1 + childOffset subs c + 0)
                  rw [hchild_bag c hc 0 hne_c]
                  exact hv_r⟩ :=
              (hadj_root _).mpr ⟨c, hc, by change 1 + childOffset subs c + 0 = 1 + childOffset subs c; wr_omega⟩
            have hstep1 := hlift c hc ⟨0, by wr_omega⟩ ⟨j, by wr_omega⟩ hv_r hxj
            have hx_sub : ∀ (h1 : 1 + childOffset subs c + j < D.k) (h2 : v ∈ D.bag (1 + childOffset subs c + j)),
                (⟨⟨1 + childOffset subs c + j, h1⟩, h2⟩ : {t : Fin D.k // v ∈ D.bag t}) = x :=
              fun _ _ => Subtype.ext (Fin.ext hxEq.symm)
            rw [hx_sub] at hstep1
            exact (SimpleGraph.Reachable.trans ⟨.cons hstep0 .nil⟩ hstep1)
        exact { preconnected := fun a b => (hto0 a).symm.trans (hto0 b), nonempty := ⟨r0⟩ }
      · -- `v ∉ P`: `v` belongs to a unique child `c`, and every bag containing `v` lies in `c`.
        have hvU : v ∈ U := (Finset.mem_union.mp hv).resolve_right fun h => hvP (hXP h)
        obtain ⟨c, hc, hvC⟩ := hC_cover v hvU hvP
        obtain ⟨hne_c, _, _, _, _, _, hTD_c, _⟩ := hsubs c hc
        obtain ⟨t0, ht0⟩ := hTD_c.1.2.2.2.2.1 v (Finset.mem_union_left _ hvC)
        have hDck : (Dc c).k = (subs c).length := growSavedSubtreeTD_k _ _
        have h0lt : t0.val < (subs c).length := by simpa [Dc, growSavedSubtreeTD_k] using t0.isLt
        let base_node : {t : Fin D.k // v ∈ D.bag t} :=
          ⟨⟨1 + childOffset subs c + t0.val, by
            have := (concatChildren_getElem subs hc h0lt).choose
            simp [D, growSavedSubtreeTD_k, xs]; wr_omega⟩, by
            simpa [hchild_bag c hc t0.val h0lt] using ht0⟩
        have honly (x : {t : Fin D.k // v ∈ D.bag t}) :
            ∃ j : Fin (Dc c).k, x.1.val = 1 + childOffset subs c + j.val ∧ v ∈ (Dc c).bag j := by
          have hx0 : x.1.val ≠ 0 := fun h0 => hvP (by
            have hmem := x.2
            rw [show D.bag x.1 = D.bag 0 from congrArg D.bag h0, hroot_bag] at hmem
            exact hmem)
          have hidx : x.1.val - 1 < (concatChildren subs count).length := by
            have := x.1.isLt; simp [D, growSavedSubtreeTD_k, xs] at this; wr_omega
          obtain ⟨c', hc', j, hj, hpos, _⟩ := concatChildren_locate subs hidx
          have hxEq : x.1.val = 1 + childOffset subs c' + j := by wr_omega
          have hmem' : v ∈ (Dc c').bag j := by
            have hmem := x.2
            rwa [show D.bag x.1 = D.bag (1 + childOffset subs c' + j) from congrArg D.bag hxEq,
              hchild_bag c' hc' j hj] at hmem
          obtain ⟨_, _, _, _, hbags_c', _⟩ := hsubs c' hc'
          have hvCY' : v ∈ C c' ∪ Y c' := (hbags_c' _ (List.getElem_mem hj)).2
            (by rwa [← growSavedSubtreeTD_bag (base_c c') (subs c') hj])
          have hvC' : v ∈ C c' := (Finset.mem_union.mp hvCY').resolve_right fun h => hvP (hY_sub c' hc' h)
          have hcc' : c' = c := by
            by_contra hne'
            exact Finset.disjoint_left.mp (hC_disj c' hc' c hc hne') hvC' hvC
          subst hcc'
          exact ⟨⟨j, by wr_omega⟩, hxEq, hmem'⟩
        refine { preconnected := fun a b => ?_, nonempty := ⟨base_node⟩ }
        obtain ⟨ja, hja, hva⟩ := honly a
        obtain ⟨jb, hjb, hvb⟩ := honly b
        have hr := hlift c hc ja jb hva hvb
        have ha_eq : ∀ (h1 : 1 + childOffset subs c + ja.val < D.k)
            (h2 : v ∈ D.bag (1 + childOffset subs c + ja.val)),
            (⟨⟨1 + childOffset subs c + ja.val, h1⟩, h2⟩ : {t : Fin D.k // v ∈ D.bag t}) = a :=
          fun _ _ => Subtype.ext (Fin.ext hja.symm)
        have hb_eq : ∀ (h1 : 1 + childOffset subs c + jb.val < D.k)
            (h2 : v ∈ D.bag (1 + childOffset subs c + jb.val)),
            (⟨⟨1 + childOffset subs c + jb.val, h1⟩, h2⟩ : {t : Fin D.k // v ∈ D.bag t}) = b :=
          fun _ _ => Subtype.ext (Fin.ext hjb.symm)
        rwa [ha_eq, hb_eq] at hr
    · obtain ⟨w, hw⟩ := hretained
      have hwu : w ∈ U ∪ X := Finset.mem_union_left X (Finset.mem_inter.mp hw).2
      rw [h] at hwu
      exact (Finset.notMem_empty w hwu).elim
  -- Adhesion bound `≤ 6 * R`.
  have hadh_le : D.AdhesionAtMost (6 * R) := by
    intro s t hst
    by_cases hs0 : s.val = 0
    · have hs : s = ⟨0, by wr_omega⟩ := Fin.ext hs0
      rw [hs] at hst ⊢
      obtain ⟨c, hc, ht⟩ := (hadj_root t).mp hst
      rw [show D.bag t = D.bag (1 + childOffset subs c) from congrArg D.bag ht,
        hroot_bag, hchild_root_inter c hc]
      exact hY_card c hc
    · have hidx : s.val - 1 < (concatChildren subs count).length := by
        have := s.isLt; simp [D, growSavedSubtreeTD_k, xs] at this; wr_omega
      obtain ⟨c, hc, j, hj, hpos, _⟩ := concatChildren_locate subs hidx
      have hsEq : s = ⟨1 + childOffset subs c + j, by
          have := (concatChildren_getElem subs hc hj).choose
          simp only [D, growSavedSubtreeTD_k, xs, List.length_cons]; wr_omega⟩ :=
        Fin.ext (by change s.val = 1 + childOffset subs c + j; wr_omega)
      rw [hsEq] at hst
      rcases (hadj_child c hc j hj t).mp hst with ⟨rfl, ht0⟩ | ⟨j', hadj', htEq⟩
      · rw [show D.bag t = D.bag 0 from congrArg D.bag ht0,
          show D.bag s = D.bag (1 + childOffset subs c) from congrArg D.bag (by
            have := congrArg Fin.val hsEq; dsimp at this; wr_omega),
          Finset.inter_comm, hroot_bag, hchild_root_inter c hc]
        exact hY_card c hc
      · have hj' : j'.val < (subs c).length := by simpa [Dc, growSavedSubtreeTD_k] using j'.isLt
        rw [show D.bag s = (Dc c).bag j from by
            rw [show D.bag s = D.bag (1 + childOffset subs c + j) from congrArg D.bag (congrArg Fin.val hsEq)]
            exact hchild_bag c hc j hj,
          show D.bag t = (Dc c).bag j' from by
            rw [show D.bag t = D.bag (1 + childOffset subs c + j'.val) from congrArg D.bag htEq]
            exact hchild_bag c hc j'.val hj']
        exact (hsubs c hc).choose_spec.2.2.2.2.2.2.1 _ _ hadj'
  -- Torso agreement at every node `t : Fin D.k`.
  have htorsos : ∀ t : Fin D.k,
      let F := growSubtreeTorso G D X t
      let x := xs[t.val]'(by simpa [D, growSavedSubtreeTD_k] using t.isLt)
      match x.drawing with
      | none => (D.bag t).card ≤ β
      | some A =>
          A.IsAlmostEmbedding F (D.bag t) ∧ A.BoundedBy β ∧
          ¬ H.EmbedsIn A.map.eulerChar A.map.IsOrientable ∧
          A.encode.length ≤ L * ((D.bag t).card + torsoEdgeCard F (D.bag t) + 1) := by
    intro t
    by_cases ht0 : t.val = 0
    · have ht_eq : t = ⟨0, by wr_omega⟩ := Fin.ext ht0
      rw [ht_eq]
      have hFeq : growSubtreeTorso G D X ⟨0, by wr_omega⟩ = F_root := by
        ext u v
        simp only [growSubtreeTorso, ↓reduceIte, addClique_adj_iff, TreeDecomp.torso, hroot_bag,
          hF_root]
        constructor
        · rintro ⟨hneuv, ⟨_, hu, hv, hGadj | ⟨s, hadj, hus, hvs⟩⟩ | ⟨huX, hvX⟩⟩
          · exact ⟨hneuv, hu, hv, Or.inl hGadj⟩
          · obtain ⟨c, hc, hs⟩ := (hadj_root s).mp hadj
            have huY : u ∈ Y c := by
              rw [← hchild_root_inter c hc]
              exact Finset.mem_inter.mpr ⟨hu, by rwa [← show D.bag s = D.bag (1 + childOffset subs c) from congrArg D.bag hs]⟩
            have hvY : v ∈ Y c := by
              rw [← hchild_root_inter c hc]
              exact Finset.mem_inter.mpr ⟨hv, by rwa [← show D.bag s = D.bag (1 + childOffset subs c) from congrArg D.bag hs]⟩
            exact ⟨hneuv, hu, hv, Or.inr (Or.inr ⟨c, hc, huY, hvY⟩)⟩
          · exact ⟨hneuv, hXP huX, hXP hvX, Or.inr (Or.inl ⟨huX, hvX⟩)⟩
        · rintro ⟨hneuv, hu, hv, hGadj | ⟨huX, hvX⟩ | ⟨c, hc, huY, hvY⟩⟩
          · exact ⟨hneuv, Or.inl ⟨hneuv, hu, hv, Or.inl hGadj⟩⟩
          · exact ⟨hneuv, Or.inr ⟨huX, hvX⟩⟩
          · obtain ⟨hne_c, _⟩ := hsubs c hc
            have hlt := (concatChildren_getElem subs hc hne_c).choose
            let s : Fin D.k := ⟨1 + childOffset subs c, by simp [D, growSavedSubtreeTD_k, xs]; wr_omega⟩
            have hadj : D.tree.Adj ⟨0, by wr_omega⟩ s := (hadj_root s).mpr ⟨c, hc, rfl⟩
            have hus : u ∈ D.bag s := (Finset.mem_inter.mp ((hchild_root_inter c hc).symm ▸ huY)).2
            have hvs : v ∈ D.bag s := (Finset.mem_inter.mp ((hchild_root_inter c hc).symm ▸ hvY)).2
            exact ⟨hneuv, Or.inl ⟨hneuv, hu, hv, Or.inr ⟨s, hadj, hus, hvs⟩⟩⟩
      dsimp only
      rw [hFeq, hroot_bag]
      exact hroot_draw
    · -- Child node `t.val > 0`.
      have hidx : t.val - 1 < (concatChildren subs count).length := by
        have := t.isLt; simp [D, growSavedSubtreeTD_k, xs] at this; wr_omega
      obtain ⟨c, hc, j, hj, hpos, hget⟩ := concatChildren_locate subs hidx
      have ht_val : t.val = 1 + childOffset subs c + j := by wr_omega
      have ht_eq : t = ⟨1 + childOffset subs c + j, by
          have := (concatChildren_getElem subs hc hj).choose
          simp only [D, growSavedSubtreeTD_k, xs, List.length_cons]; wr_omega⟩ := Fin.ext ht_val
      have hDck : (Dc c).k = (subs c).length := growSavedSubtreeTD_k _ _
      let jfin : Fin (Dc c).k := ⟨j, by wr_omega⟩
      have hbag_eq : D.bag t = (Dc c).bag jfin := by
        rw [show D.bag t = D.bag (1 + childOffset subs c + j) from congrArg D.bag ht_val]
        exact hchild_bag c hc j hj
      have hxs_tail : ∀ (k : ℕ) (hk : k < xs.length) (hk0 : 0 < k),
          xs[k]'hk = (concatChildren subs count)[k - 1]'(by simp [xs] at hk; wr_omega) := by
        intro k hk hk0
        cases k with
        | zero => wr_omega
        | succ k' => rfl
      have hx_eq : xs[t.val]'(by simpa [D, growSavedSubtreeTD_k] using t.isLt) = (subs c)[j]'hj := by
        rw [hxs_tail t.val _ (by wr_omega), hget]
      have hFeq : growSubtreeTorso G D X t = growSubtreeTorso G (Dc c) (Y c) jfin := by
        ext u v
        simp only [growSubtreeTorso, ht0, ↓reduceIte]
        by_cases hj0 : j = 0
        · subst hj0
          have hchild0 : D.bag (1 + childOffset subs c) = (Dc c).bag 0 := by
            simpa only [Nat.add_zero] using hchild_bag c hc 0 hj
          simp only [jfin, ↓reduceIte, addClique_adj_iff, TreeDecomp.torso, hbag_eq]
          constructor
          · rintro ⟨hneuv, hu, hv, hGadj | ⟨s, hadj, hus, hvs⟩⟩
            · exact ⟨hneuv, Or.inl ⟨hneuv, hu, hv, Or.inl hGadj⟩⟩
            · rw [ht_eq] at hadj
              rcases (hadj_child c hc 0 hj s).mp hadj with ⟨_, hs0⟩ | ⟨j', hadj', hsEq⟩
              · have huP : u ∈ P := by
                  rwa [show D.bag s = D.bag 0 from congrArg D.bag hs0, hroot_bag] at hus
                have hvP : v ∈ P := by
                  rwa [show D.bag s = D.bag 0 from congrArg D.bag hs0, hroot_bag] at hvs
                have huB : u ∈ D.bag (1 + childOffset subs c) := hchild0.symm ▸ hu
                have hvB : v ∈ D.bag (1 + childOffset subs c) := hchild0.symm ▸ hv
                exact ⟨hneuv, Or.inr ⟨(hchild_root_inter c hc) ▸ Finset.mem_inter.mpr ⟨huP, huB⟩,
                  (hchild_root_inter c hc) ▸ Finset.mem_inter.mpr ⟨hvP, hvB⟩⟩⟩
              · have hj' : j'.val < (subs c).length := by wr_omega
                have hus' : u ∈ (Dc c).bag j' := by
                  rwa [show D.bag s = D.bag (1 + childOffset subs c + j'.val) from congrArg D.bag hsEq,
                    hchild_bag c hc j'.val hj'] at hus
                have hvs' : v ∈ (Dc c).bag j' := by
                  rwa [show D.bag s = D.bag (1 + childOffset subs c + j'.val) from congrArg D.bag hsEq,
                    hchild_bag c hc j'.val hj'] at hvs
                exact ⟨hneuv, Or.inl ⟨hneuv, hu, hv, Or.inr ⟨j', hadj', hus', hvs'⟩⟩⟩
          · rintro ⟨hneuv, ⟨_, hu, hv, hGadj | ⟨j', hadj', hus', hvs'⟩⟩ | ⟨huY, hvY⟩⟩
            · exact ⟨hneuv, hu, hv, Or.inl hGadj⟩
            · have hj' : j'.val < (subs c).length := by wr_omega
              have hlt := (concatChildren_getElem subs hc hj').choose
              let s : Fin D.k := ⟨1 + childOffset subs c + j'.val, by simp [D, growSavedSubtreeTD_k, xs]; wr_omega⟩
              have hadj : D.tree.Adj t s := by
                rw [ht_eq]
                exact (hadj_child c hc 0 hj s).mpr (Or.inr ⟨j', hadj', rfl⟩)
              exact ⟨hneuv, hu, hv, Or.inr ⟨s, hadj,
                by simpa [s, hchild_bag c hc j'.val hj'] using hus',
                by simpa [s, hchild_bag c hc j'.val hj'] using hvs'⟩⟩
            · have huB : u ∈ (Dc c).bag 0 :=
                hchild0 ▸ (Finset.mem_inter.mp ((hchild_root_inter c hc).symm ▸ huY)).2
              have hvB : v ∈ (Dc c).bag 0 :=
                hchild0 ▸ (Finset.mem_inter.mp ((hchild_root_inter c hc).symm ▸ hvY)).2
              let z : Fin D.k := ⟨0, hDk.symm ▸ hne⟩
              have hadj : D.tree.Adj t z := by
                rw [ht_eq]
                exact (hadj_child c hc 0 hj z).mpr (Or.inl ⟨rfl, rfl⟩)
              exact ⟨hneuv, huB, hvB, Or.inr ⟨z, hadj,
                hroot_bag.symm ▸ hY_sub c hc huY, hroot_bag.symm ▸ hY_sub c hc hvY⟩⟩
        · simp only [jfin, hj0, ↓reduceIte, TreeDecomp.torso, hbag_eq]
          constructor
          · rintro ⟨hneuv, hu, hv, hGadj | ⟨s, hadj, hus, hvs⟩⟩
            · exact ⟨hneuv, hu, hv, Or.inl hGadj⟩
            · rw [ht_eq] at hadj
              rcases (hadj_child c hc j hj s).mp hadj with ⟨h0, _⟩ | ⟨j', hadj', hsEq⟩
              · exact (hj0 h0).elim
              · have hj' : j'.val < (subs c).length := by wr_omega
                exact ⟨hneuv, hu, hv, Or.inr ⟨j', hadj',
                  by rwa [show D.bag s = D.bag (1 + childOffset subs c + j'.val) from congrArg D.bag hsEq,
                    hchild_bag c hc j'.val hj'] at hus,
                  by rwa [show D.bag s = D.bag (1 + childOffset subs c + j'.val) from congrArg D.bag hsEq,
                    hchild_bag c hc j'.val hj'] at hvs⟩⟩
          · rintro ⟨hneuv, hu, hv, hGadj | ⟨j', hadj', hus', hvs'⟩⟩
            · exact ⟨hneuv, hu, hv, Or.inl hGadj⟩
            · have hj' : j'.val < (subs c).length := by wr_omega
              have hlt := (concatChildren_getElem subs hc hj').choose
              let s : Fin D.k := ⟨1 + childOffset subs c + j'.val, by simp [D, growSavedSubtreeTD_k, xs]; wr_omega⟩
              have hadj : D.tree.Adj t s := by
                rw [ht_eq]
                exact (hadj_child c hc j hj s).mpr (Or.inr ⟨j', hadj', rfl⟩)
              exact ⟨hneuv, hu, hv, Or.inr ⟨s, hadj,
                by simpa [s, hchild_bag c hc j'.val hj'] using hus',
                by simpa [s, hchild_bag c hc j'.val hj'] using hvs'⟩⟩
      dsimp only
      rw [hx_eq, hFeq, hbag_eq]
      exact (hsubs c hc).choose_spec.2.2.2.2.2.2.2 jfin
  exact ⟨hne, hlen_le, hroot_parent, hpar, hmem_xs, hroot_bag_eq.symm ▸ hXP, hTD, hadh_le, htorsos⟩

/-! ## Joining component subtrees at empty adhesions and linear output bound -/

/-- Explicit linear output-size coefficient for the Grow branch of Theorem 2.1
(proof of Theorem 2.1). -/
def growOutputCoeff (R L : ℕ) : ℕ :=
  (L + 1) * (36 * R * R + 6 * R + 6) + 10

/-- Joining the component subtrees of a nonempty graph `G` at root `0` (empty adhesions)
produces a valid decomposition of `G` whose encoded tagged answer has length at most
`growOutputCoeff R L * (G.size + 1)` (proof of Theorem 2.1). -/
theorem growForest_valid {H G : Graph} {R β L count : ℕ}
    {C : ℕ → Finset ℕ} {subs : ℕ → List GrowSavedNode}
    (hG : G.IsValid) (hGn : 0 < G.n) (hmiss : ¬ H.HasMinor G)
    (hcount : 0 < count)
    (hC_sub : ∀ c < count, C c ⊆ Finset.range G.n)
    (hC_cover : ∀ v < G.n, ∃ c < count, v ∈ C c)
    (hC_disj : ∀ c₁ < count, ∀ c₂ < count, c₁ ≠ c₂ → Disjoint (C c₁) (C c₂))
    (hC_closed : ∀ c < count, ∀ e ∈ G.edges, (e.1 ∈ C c → e.2 ∈ C c) ∧ (e.2 ∈ C c → e.1 ∈ C c))
    (hsubs : ∀ c < count,
      GrowSubtree H G R β L (childOffset subs c) 0 (C c) ∅ (subs c)) :
    let xs := concatChildren subs count
    IsDecompositionAnswer H G (max (6 * R) β) (1 :: (growSavedDecomposition xs).encode) ∧
    (1 :: (growSavedDecomposition xs).encode).length ≤ growOutputCoeff R L * (G.size + 1) := by
  classical
  let xs := concatChildren subs count
  let D := growSavedSubtreeTD 0 xs
  have hDeq : (growSavedDecomposition xs).td = D := (growSavedSubtreeTD_zero xs).symm
  have hne0 : 0 < (subs 0).length := (hsubs 0 hcount).choose
  have hne : 0 < xs.length := by
    rw [concatChildren_length]
    have := childOffset_mono subs (Nat.succ_le_of_lt hcount)
    rw [childOffset_succ, childOffset_zero, zero_add] at this
    wr_omega
  have hDk : D.k = xs.length := growSavedSubtreeTD_k 0 xs
  have hDk_cc : D.k = (concatChildren subs count).length := hDk
  -- Total nodes `≤ G.n`.
  have hlen_le : xs.length ≤ G.n := by
    have hdisjF : (Finset.range count : Set ℕ).PairwiseDisjoint C := fun c₁ hc₁ c₂ hc₂ hne =>
      hC_disj c₁ (Finset.mem_range.mp hc₁) c₂ (Finset.mem_range.mp hc₂) hne
    have hbi : (Finset.range count).biUnion C ⊆ Finset.range G.n :=
      Finset.biUnion_subset.mpr fun c hc => hC_sub c (Finset.mem_range.mp hc)
    calc xs.length = ∑ c ∈ Finset.range count, (subs c).length := by
          rw [concatChildren_length]
          unfold childOffset
          rw [← List.sum_toFinset _ List.nodup_range, List.toFinset_range]
      _ ≤ ∑ c ∈ Finset.range count, (C c).card :=
          Finset.sum_le_sum fun c hc => (hsubs c (Finset.mem_range.mp hc)).choose_spec.1
      _ = ((Finset.range count).biUnion C).card := (Finset.card_biUnion hdisjF).symm
      _ ≤ (Finset.range G.n).card := Finset.card_le_card hbi
      _ = G.n := Finset.card_range G.n
  -- Parent bounds `0 ≤ parent < k` for every `k > 0`.
  have hpar : ∀ k (hk : k < xs.length), 0 < k →
      0 ≤ (xs[k]'hk).parent ∧ (xs[k]'hk).parent < 0 + k := by
    intro k hk hkpos
    obtain ⟨c, hc, j, hj, hpos, hget⟩ := concatChildren_locate subs hk
    rw [hget]
    obtain ⟨_, _, hrp, hpar_c, _⟩ := hsubs c hc
    by_cases hj0 : j = 0
    · subst hj0; rw [hrp]; wr_omega
    · obtain ⟨_, hhi⟩ := hpar_c j hj (by wr_omega); wr_omega
  obtain ⟨hD_edges, hD_nd, hD_tree⟩ := growSavedSubtreeTD_isTree hne hpar
  let Dc (c : ℕ) := growSavedSubtreeTD (childOffset subs c) (subs c)
  have hchild_bag (c : ℕ) (hc : c < count) (j : ℕ) (hj : j < (subs c).length) :
      D.bag (childOffset subs c + j) = (Dc c).bag j := by
    obtain ⟨hlt, hget⟩ := concatChildren_getElem subs hc hj
    rw [growSavedSubtreeTD_bag 0 xs hlt, growSavedSubtreeTD_bag (childOffset subs c) (subs c) hj, hget]
  have hbag_sub (c : ℕ) (hc : c < count) (j : ℕ) (hj : j < (subs c).length) :
      (Dc c).bag j ⊆ C c := by
    obtain ⟨_, _, _, _, hbags_c, _⟩ := hsubs c hc
    rw [growSavedSubtreeTD_bag _ _ hj]
    simpa using (hbags_c _ (List.getElem_mem hj)).2
  have hedge_iff (e : ℕ × ℕ) :
      e ∈ D.treeEdges ↔
        (∃ c < count, 0 < c ∧ e = (0, childOffset subs c)) ∨
        (∃ c < count, ∃ e' ∈ (Dc c).treeEdges,
          e = (childOffset subs c + e'.1, childOffset subs c + e'.2)) := by
    rw [mem_growSavedSubtreeTD_treeEdges]
    constructor
    · rintro ⟨k, hk, hkpos, rfl⟩
      obtain ⟨c, hc, j, hj, hpos, hget⟩ := concatChildren_locate subs hk
      rw [hget]
      obtain ⟨_, _, hrp, hpar_c, _⟩ := hsubs c hc
      by_cases hj0 : j = 0
      · subst hj0
        have hcpos : 0 < c := by
          by_contra hc0
          have : c = 0 := by wr_omega
          subst this; simp [childOffset] at hpos; wr_omega
        left
        exact ⟨c, hc, hcpos, Prod.ext (by rw [hrp]) (by wr_omega)⟩
      · right
        obtain ⟨hlo, _⟩ := hpar_c j hj (by wr_omega)
        refine ⟨c, hc, (((subs c)[j]'hj).parent - childOffset subs c, j),
          mem_growSavedSubtreeTD_treeEdges.mpr ⟨j, hj, by wr_omega, rfl⟩,
          Prod.ext (by wr_omega) (by wr_omega)⟩
    · rintro (⟨c, hc, hcpos, rfl⟩ | ⟨c, hc, e', he', rfl⟩)
      · obtain ⟨hne_c, _, hrp, _⟩ := hsubs c hc
        obtain ⟨hlt, hget⟩ := concatChildren_getElem subs hc hne_c
        have hpos_off : 0 < childOffset subs c := by
          have := childOffset_mono subs (Nat.succ_le_of_lt hcpos)
          rw [childOffset_succ, childOffset_zero, zero_add] at this
          wr_omega
        refine ⟨childOffset subs c, by simpa using hlt, hpos_off, ?_⟩
        have hget0 : xs[childOffset subs c]'(by simpa using hlt) = (subs c)[0]'hne_c := by
          simpa using hget
        rw [hget0, hrp]
      · obtain ⟨j, hj, hjpos, rfl⟩ := mem_growSavedSubtreeTD_treeEdges.mp he'
        obtain ⟨hlt, hget⟩ := concatChildren_getElem subs hc hj
        obtain ⟨_, _, _, hpar_c, _⟩ := hsubs c hc
        obtain ⟨hlo, _⟩ := hpar_c j hj hjpos
        refine ⟨childOffset subs c + j, hlt, by wr_omega, ?_⟩
        rw [hget]
        exact Prod.ext (by wr_omega) rfl
  -- Adjacency in `D.tree`: component-internal edges, plus empty-adhesion edges `(0, childOffset subs c)`.
  have hadj_in (c : ℕ) (hc : c < count) (j : ℕ) (hj : j < (subs c).length) (s : Fin D.k) :
      let t : Fin D.k := ⟨childOffset subs c + j, by
        have := (concatChildren_getElem subs hc hj).choose; wr_omega⟩
      D.tree.Adj t s ↔
        (c = 0 ∧ j = 0 ∧ ∃ c' < count, 0 < c' ∧ s.val = childOffset subs c') ∨
        (0 < c ∧ j = 0 ∧ s.val = 0) ∨
        ∃ j' : Fin (Dc c).k,
          (Dc c).tree.Adj ⟨j, by simpa [Dc, growSavedSubtreeTD_k] using hj⟩ j' ∧
          s.val = childOffset subs c + j'.val := by
    intro t
    have hDck : (Dc c).k = (subs c).length := growSavedSubtreeTD_k _ _
    constructor
    · rintro ⟨hnets, e, he, hjoin⟩
      rcases (hedge_iff e).mp he with ⟨c', hc', hc'pos, rfl⟩ | ⟨c', hc', e', he', rfl⟩
      · obtain ⟨hne_c', _⟩ := hsubs c' hc'
        rcases hjoin with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · have hc0 : c = 0 ∧ j = 0 := by
            change 0 = childOffset subs c + j at h1
            have := childOffset_unique subs (c₁ := c) (c₂ := 0) (j₁ := j) (j₂ := 0) hj hne0
              (by rw [childOffset_zero]; wr_omega)
            exact this
          exact Or.inl ⟨hc0.1, hc0.2, c', hc', hc'pos, h2.symm⟩
        · have hu := childOffset_unique subs (c₁ := c) (c₂ := c') (j₁ := j) (j₂ := 0) hj hne_c'
            (by dsimp [t] at h2; wr_omega)
          obtain ⟨rfl, rfl⟩ := hu
          exact Or.inr (Or.inl ⟨hc'pos, rfl, h1.symm⟩)
      · obtain ⟨_, _, _, _, _, _, hTD_c', _⟩ := hsubs c' hc'
        obtain ⟨he1, he2, hene⟩ := hTD_c'.1.1 e' he'
        have hDc'k : (Dc c').k = (subs c').length := growSavedSubtreeTD_k _ _
        have he1' : e'.1 < (subs c').length := by dsimp [Dc] at hDc'k; wr_omega
        have he2' : e'.2 < (subs c').length := by dsimp [Dc] at hDc'k; wr_omega
        rcases hjoin with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · have hu := childOffset_unique subs hj he1' (by dsimp [t] at h1; wr_omega)
          obtain ⟨rfl, rfl⟩ := hu
          exact Or.inr (Or.inr ⟨⟨e'.2, he2⟩,
            ⟨fun h => hene (congrArg Fin.val h), e', he', Or.inl ⟨rfl, rfl⟩⟩, h2.symm⟩)
        · have hu := childOffset_unique subs hj he2' (by dsimp [t] at h2; wr_omega)
          obtain ⟨rfl, rfl⟩ := hu
          exact Or.inr (Or.inr ⟨⟨e'.1, he1⟩,
            ⟨fun h => hene (congrArg Fin.val h).symm, e', he', Or.inr ⟨rfl, rfl⟩⟩, h1.symm⟩)
    · rintro (⟨rfl, rfl, c', hc', hc'pos, hsEq⟩ | ⟨hcpos, rfl, hs0⟩ | ⟨j', hadj', hsEq⟩)
      · have hpos_off : 0 < childOffset subs c' := by
          have := childOffset_mono subs (Nat.succ_le_of_lt hc'pos)
          rw [childOffset_succ, childOffset_zero, zero_add] at this
          wr_omega
        refine ⟨fun h => by
            have h1 := congrArg Fin.val h
            change childOffset subs 0 + 0 = s.val at h1
            rw [childOffset_zero] at h1; wr_omega,
          (0, childOffset subs c'), (hedge_iff _).mpr (Or.inl ⟨c', hc', hc'pos, rfl⟩),
          Or.inl ⟨by simp [t, childOffset], hsEq.symm⟩⟩
      · have hpos_off : 0 < childOffset subs c := by
          have := childOffset_mono subs (Nat.succ_le_of_lt hcpos)
          rw [childOffset_succ, childOffset_zero, zero_add] at this
          wr_omega
        refine ⟨fun h => by
            have h1 := congrArg Fin.val h
            change childOffset subs c + 0 = s.val at h1; wr_omega,
          (0, childOffset subs c), (hedge_iff _).mpr (Or.inl ⟨c, hc, hcpos, rfl⟩),
          Or.inr ⟨hs0.symm, by simp [t]⟩⟩
      · obtain ⟨hjj', e', he', hj'⟩ := hadj'
        refine ⟨fun h => hjj' (Fin.ext (by have h' := congrArg Fin.val h; dsimp [t] at h' ⊢; wr_omega)),
          (childOffset subs c + e'.1, childOffset subs c + e'.2),
          (hedge_iff _).mpr (Or.inr ⟨c, hc, e', he', rfl⟩), ?_⟩
        rcases hj' with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · dsimp at h1 h2; exact Or.inl ⟨by dsimp [t]; wr_omega, by wr_omega⟩
        · dsimp at h1 h2; exact Or.inr ⟨by wr_omega, by dsimp [t]; wr_omega⟩
  -- Tree decomposition validity for `D` on `G`.
  have hTD : D.IsTreeDecomposition G := by
    refine ⟨hD_edges, hD_nd, hD_tree, fun h => by wr_omega, ?_, ?_, ?_, ?_⟩
    · intro t v hv
      have ht : t.val < xs.length := by wr_omega
      obtain ⟨c, hc, j, hj, hpos, _⟩ := concatChildren_locate subs ht
      have hvC : v ∈ C c := hbag_sub c hc j hj (by
        rwa [show D.bag t = D.bag (childOffset subs c + j) from congrArg D.bag hpos,
          hchild_bag c hc j hj] at hv)
      exact Finset.mem_range.mp (hC_sub c hc hvC)
    · intro v hv
      obtain ⟨c, hc, hvC⟩ := hC_cover v hv
      obtain ⟨_, _, _, _, _, _, hTD_c, _⟩ := hsubs c hc
      obtain ⟨t', ht'⟩ := hTD_c.1.2.2.2.2.1 v (by simpa using hvC)
      have hj : t'.val < (subs c).length := by simpa [Dc, growSavedSubtreeTD_k] using t'.isLt
      have hlt := (concatChildren_getElem subs hc hj).choose
      exact ⟨⟨childOffset subs c + t'.val, by wr_omega⟩, by simpa [hchild_bag c hc t'.val hj] using ht'⟩
    · intro e he
      have h1lt := (hG e he).1
      obtain ⟨c, hc, h1C⟩ := hC_cover e.1 h1lt
      have h2C : e.2 ∈ C c := (hC_closed c hc e he).1 h1C
      obtain ⟨_, _, _, _, _, _, hTD_c, _⟩ := hsubs c hc
      have he_c : e ∈ (TreeDecomp.edgesIn G (C c ∪ ∅)).filter fun e => decide (e.1 ∈ C c ∨ e.2 ∈ C c) :=
        List.mem_filter.mpr ⟨TreeDecomp.mem_edgesIn.mpr ⟨he, by simpa using h1C, by simpa using h2C⟩,
          decide_eq_true (Or.inl h1C)⟩
      obtain ⟨t', ht1, ht2⟩ := hTD_c.1.2.2.2.2.2.1 e he_c
      have hj : t'.val < (subs c).length := by simpa [Dc, growSavedSubtreeTD_k] using t'.isLt
      have hlt := (concatChildren_getElem subs hc hj).choose
      exact ⟨⟨childOffset subs c + t'.val, by wr_omega⟩,
        by simpa [hchild_bag c hc t'.val hj] using ht1,
        by simpa [hchild_bag c hc t'.val hj] using ht2⟩
    · intro v hv
      obtain ⟨c, hc, hvC⟩ := hC_cover v hv
      obtain ⟨_, _, _, _, _, _, hTD_c, _⟩ := hsubs c hc
      obtain ⟨t0, ht0⟩ := hTD_c.1.2.2.2.2.1 v (by simpa using hvC)
      have hDck : (Dc c).k = (subs c).length := growSavedSubtreeTD_k _ _
      have hj0 : t0.val < (subs c).length := by simpa [Dc, growSavedSubtreeTD_k] using t0.isLt
      let base_node : {t : Fin D.k // v ∈ D.bag t} :=
        ⟨⟨childOffset subs c + t0.val, by
          have := (concatChildren_getElem subs hc hj0).choose; wr_omega⟩,
          by simpa [hchild_bag c hc t0.val hj0] using ht0⟩
      have honly (x : {t : Fin D.k // v ∈ D.bag t}) :
          ∃ j : Fin (Dc c).k, x.1.val = childOffset subs c + j.val ∧ v ∈ (Dc c).bag j := by
        obtain ⟨c', hc', j, hj, hpos, _⟩ := concatChildren_locate subs (by wr_omega : x.1.val < xs.length)
        have hmem' : v ∈ (Dc c').bag j := by
          have hmem := x.2
          rwa [show D.bag x.1 = D.bag (childOffset subs c' + j) from congrArg D.bag hpos,
            hchild_bag c' hc' j hj] at hmem
        have hvC' : v ∈ C c' := hbag_sub c' hc' j hj hmem'
        have hcc' : c' = c := by
          by_contra hne'
          exact Finset.disjoint_left.mp (hC_disj c' hc' c hc hne') hvC' hvC
        subst hcc'
        exact ⟨⟨j, by wr_omega⟩, hpos, hmem'⟩
      refine { preconnected := fun a b => ?_, nonempty := ⟨base_node⟩ }
      obtain ⟨ja, hja, hva⟩ := honly a
      obtain ⟨jb, hjb, hvb⟩ := honly b
      obtain ⟨w⟩ := (hTD_c.1.2.2.2.2.2.2 v (by simpa using hvC)).preconnected ⟨ja, hva⟩ ⟨jb, hvb⟩
      let liftHom : ((Dc c).tree.induce {t : Fin (Dc c).k | v ∈ (Dc c).bag t}) →g
          (D.tree.induce {t : Fin D.k | v ∈ D.bag t}) :=
        ⟨fun x =>
          have hx : x.1.val < (subs c).length := by wr_omega
          have hlt := (concatChildren_getElem subs hc hx).choose
          ⟨⟨childOffset subs c + x.1.val, by change _ < xs.length at hlt; wr_omega⟩,
            by show v ∈ D.bag (childOffset subs c + x.1.val); rw [hchild_bag c hc x.1.val hx]; exact x.2⟩,
         fun {x y} hxy => by
          have hx : x.1.val < (subs c).length := by wr_omega
          exact (hadj_in c hc x.1.val hx _).mpr (Or.inr (Or.inr ⟨y.1, hxy, rfl⟩))⟩
      have hr : (D.tree.induce {t : Fin D.k | v ∈ D.bag t}).Reachable
          (liftHom ⟨ja, hva⟩) (liftHom ⟨jb, hvb⟩) := ⟨w.map liftHom⟩
      have ha_eq : liftHom ⟨ja, hva⟩ = a := Subtype.ext (Fin.ext hja.symm)
      have hb_eq : liftHom ⟨jb, hvb⟩ = b := Subtype.ext (Fin.ext hjb.symm)
      rwa [ha_eq, hb_eq] at hr
  -- Adhesion bound `≤ 6 * R` (inter-component edges have empty adhesion!).
  have hadh : D.AdhesionAtMost (6 * R) := by
    intro s t hst
    obtain ⟨c, hc, j, hj, hpos, _⟩ := concatChildren_locate subs (by wr_omega : s.val < xs.length)
    have hsEq : s = ⟨childOffset subs c + j, by
        have := (concatChildren_getElem subs hc hj).choose; wr_omega⟩ := Fin.ext hpos
    rw [hsEq] at hst
    rcases (hadj_in c hc j hj t).mp hst with
        ⟨rfl, rfl, c', hc', hc'pos, htEq⟩ | ⟨hcpos, rfl, ht0⟩ | ⟨j', hadj', htEq⟩
    · have hemp : D.bag s ∩ D.bag t = ∅ := by
        apply Finset.disjoint_iff_inter_eq_empty.mp
        have hne_c' := (hsubs c' hc').choose
        have hs' : D.bag s ⊆ C 0 := by
          rw [show D.bag s = D.bag (childOffset subs 0 + 0) from congrArg D.bag (by simpa [childOffset] using hpos),
            hchild_bag 0 hc 0 hj]; exact hbag_sub 0 hc 0 hj
        have ht' : D.bag t ⊆ C c' := by
          rw [show D.bag t = D.bag (childOffset subs c' + 0) from congrArg D.bag (by wr_omega),
            hchild_bag c' hc' 0 hne_c']; exact hbag_sub c' hc' 0 hne_c'
        exact (hC_disj 0 hc c' hc' (by wr_omega)).mono hs' ht'
      rw [hemp]; simp
    · have hemp : D.bag s ∩ D.bag t = ∅ := by
        apply Finset.disjoint_iff_inter_eq_empty.mp
        have hs' : D.bag s ⊆ C c := by
          rw [show D.bag s = D.bag (childOffset subs c + 0) from congrArg D.bag hpos,
            hchild_bag c hc 0 hj]; exact hbag_sub c hc 0 hj
        have ht' : D.bag t ⊆ C 0 := by
          rw [show D.bag t = D.bag (childOffset subs 0 + 0) from congrArg D.bag (by simp [childOffset]; wr_omega),
            hchild_bag 0 hcount 0 hne0]; exact hbag_sub 0 hcount 0 hne0
        exact (hC_disj c hc 0 hcount (by wr_omega)).mono hs' ht'
      rw [hemp]; simp
    · have hj' : j'.val < (subs c).length := by simpa [Dc, growSavedSubtreeTD_k] using j'.isLt
      rw [show D.bag s = (Dc c).bag j from by
          rw [show D.bag s = D.bag (childOffset subs c + j) from congrArg D.bag hpos]
          exact hchild_bag c hc j hj,
        show D.bag t = (Dc c).bag j' from by
          rw [show D.bag t = D.bag (childOffset subs c + j'.val) from congrArg D.bag htEq]
          exact hchild_bag c hc j'.val hj']
      exact (hsubs c hc).choose_spec.2.2.2.2.2.2.1 _ _ hadj'
  -- Exact torso identity `D.torso G t = growSubtreeTorso G (Dc c) ∅ j` (since empty adhesions add no edges).
  have htorsos : ∀ t : Fin D.k,
      let x := xs[t.val]'(by wr_omega)
      match x.drawing with
      | none => (D.bag t).card ≤ β
      | some A =>
          A.IsAlmostEmbedding (D.torso G t) (D.bag t) ∧ A.BoundedBy β ∧
          ¬ H.EmbedsIn A.map.eulerChar A.map.IsOrientable ∧
          A.encode.length ≤ L * ((D.bag t).card + torsoEdgeCard (D.torso G t) (D.bag t) + 1) := by
    intro t
    obtain ⟨c, hc, j, hj, hpos, hget⟩ := concatChildren_locate subs (by wr_omega : t.val < xs.length)
    have htEq : t = ⟨childOffset subs c + j, by
        have := (concatChildren_getElem subs hc hj).choose; wr_omega⟩ := Fin.ext hpos
    have hDck : (Dc c).k = (subs c).length := growSavedSubtreeTD_k _ _
    let jfin : Fin (Dc c).k := ⟨j, by wr_omega⟩
    have hbag_eq : D.bag t = (Dc c).bag jfin := by
      rw [show D.bag t = D.bag (childOffset subs c + j) from congrArg D.bag hpos]
      exact hchild_bag c hc j hj
    have htorso_eq : D.torso G t = growSubtreeTorso G (Dc c) ∅ jfin := by
      have hno_empty : growSubtreeTorso G (Dc c) ∅ jfin = (Dc c).torso G jfin := by
        unfold growSubtreeTorso
        split_ifs
        · ext u v; simp only [addClique_adj_iff, Finset.notMem_empty, and_false, or_false]
          exact ⟨fun h => h.2, fun h => ⟨h.1, h⟩⟩
        · rfl
      rw [hno_empty]
      ext u v
      simp only [TreeDecomp.torso, hbag_eq]
      constructor
      · rintro ⟨hneuv, hu, hv, hGadj | ⟨s, hadj, hus, hvs⟩⟩
        · exact ⟨hneuv, hu, hv, Or.inl hGadj⟩
        · rw [htEq] at hadj
          rcases (hadj_in c hc j hj s).mp hadj with
              ⟨rfl, rfl, c', hc', hc'pos, hsEq⟩ | ⟨hcpos, rfl, hs0⟩ | ⟨j', hadj', hsEq⟩
          · have hne_c' := (hsubs c' hc').choose
            have hu0 : u ∈ C 0 := hbag_sub 0 hc 0 hj hu
            have huc' : u ∈ C c' := hbag_sub c' hc' 0 hne_c' (by
              rwa [show D.bag s = D.bag (childOffset subs c' + 0) from congrArg D.bag (by wr_omega),
                hchild_bag c' hc' 0 hne_c'] at hus)
            exact (Finset.disjoint_left.mp (hC_disj 0 hc c' hc' (by wr_omega)) hu0 huc').elim
          · have huc : u ∈ C c := hbag_sub c hc 0 hj hu
            have hu0 : u ∈ C 0 := hbag_sub 0 hcount 0 hne0 (by
              rwa [show D.bag s = D.bag (childOffset subs 0 + 0) from congrArg D.bag (by simp [childOffset]; wr_omega),
                hchild_bag 0 hcount 0 hne0] at hus)
            exact (Finset.disjoint_left.mp (hC_disj c hc 0 hcount (by wr_omega)) huc hu0).elim
          · have hj' : j'.val < (subs c).length := by wr_omega
            exact ⟨hneuv, hu, hv, Or.inr ⟨j', hadj',
              by rwa [show D.bag s = D.bag (childOffset subs c + j'.val) from congrArg D.bag hsEq,
                hchild_bag c hc j'.val hj'] at hus,
              by rwa [show D.bag s = D.bag (childOffset subs c + j'.val) from congrArg D.bag hsEq,
                hchild_bag c hc j'.val hj'] at hvs⟩⟩
      · rintro ⟨hneuv, hu, hv, hGadj | ⟨j', hadj', hus', hvs'⟩⟩
        · exact ⟨hneuv, hu, hv, Or.inl hGadj⟩
        · have hj' : j'.val < (subs c).length := by wr_omega
          have hlt := (concatChildren_getElem subs hc hj').choose
          let s : Fin D.k := ⟨childOffset subs c + j'.val, by change _ < xs.length at hlt; wr_omega⟩
          have hadj : D.tree.Adj t s := by
            rw [htEq]; exact (hadj_in c hc j hj s).mpr (Or.inr (Or.inr ⟨j', hadj', rfl⟩))
          exact ⟨hneuv, hu, hv, Or.inr ⟨s, hadj,
            by simpa [s, hchild_bag c hc j'.val hj'] using hus',
            by simpa [s, hchild_bag c hc j'.val hj'] using hvs'⟩⟩
    dsimp only
    rw [hget, htorso_eq, hbag_eq]
    exact (hsubs c hc).choose_spec.2.2.2.2.2.2.2 jfin
  -- Part 1: `IsDecompositionAnswer H G (max (6 * R) β)`.
  have hans : IsDecompositionAnswer H G (max (6 * R) β) (1 :: (growSavedDecomposition xs).encode) := by
    refine Or.inr ⟨hmiss, growSavedDecomposition xs, ?_, rfl⟩
    have htd_eq : (growSavedDecomposition xs).td = D := hDeq
    have htree_adj : ∀ s t : Fin (growSavedDecomposition xs).td.k,
        (growSavedDecomposition xs).td.tree.Adj s t →
          D.tree.Adj ⟨s.val, by rw [← htd_eq]; exact s.isLt⟩ ⟨t.val, by rw [← htd_eq]; exact t.isLt⟩ := by
      intro s t ⟨hne_st, e, he, hj⟩
      exact ⟨fun h => hne_st (Fin.ext (congrArg Fin.val h)), e, htd_eq ▸ he, hj⟩
    have hbag_tr : ∀ n : ℕ, (growSavedDecomposition xs).td.bag n = D.bag n := by
      intro n; rw [htd_eq]
    refine ⟨htd_eq.symm ▸ hTD, fun s t hst => ?_,
      by simp [growSavedDecomposition, TreeDecomp.k], ?_⟩
    · rw [hbag_tr, hbag_tr]
      exact (hadh _ _ (htree_adj s t hst)).trans (le_max_left _ _)
    intro t
    have ht_lt : t.val < xs.length := by simpa [growSavedDecomposition, TreeDecomp.k] using t.isLt
    let tD : Fin D.k := ⟨t.val, by wr_omega⟩
    have hgetD : (growSavedDecomposition xs).embeddings.getD t.val none = (xs[t.val]'ht_lt).drawing := by
      simp only [growSavedDecomposition]
      rw [List.getD_eq_getElem _ _ (by simp [ht_lt]), List.getElem_map]
    rw [hgetD]
    have htd := htorsos tD
    dsimp only at htd
    have hbag_eq : (growSavedDecomposition xs).td.bag t = D.bag tD := hbag_tr t.val
    have htorso_eq : (growSavedDecomposition xs).td.torso G t = D.torso G tD := by
      ext u v
      simp only [TreeDecomp.torso, hbag_eq]
      constructor
      · rintro ⟨h1, h2, h3, h4 | ⟨s, hadj, hus, hvs⟩⟩
        · exact ⟨h1, h2, h3, Or.inl h4⟩
        · exact ⟨h1, h2, h3, Or.inr ⟨⟨s.val, by rw [← htd_eq]; exact s.isLt⟩,
            htree_adj t s hadj, hbag_tr s.val ▸ hus, hbag_tr s.val ▸ hvs⟩⟩
      · rintro ⟨h1, h2, h3, h4 | ⟨s, hadj, hus, hvs⟩⟩
        · exact ⟨h1, h2, h3, Or.inl h4⟩
        · refine ⟨h1, h2, h3, Or.inr ⟨⟨s.val, by rw [htd_eq]; exact s.isLt⟩, ?_,
            (hbag_tr s.val).symm ▸ hus, (hbag_tr s.val).symm ▸ hvs⟩⟩
          obtain ⟨hne_ts, e, he, hj⟩ := hadj
          exact ⟨fun h => hne_ts (Fin.ext (congrArg Fin.val h)), e, htd_eq.symm ▸ he, hj⟩
    cases hd : (xs[t.val]'ht_lt).drawing with
    | none =>
      rw [hd] at htd
      rw [hbag_eq]
      exact htd.trans (le_max_right _ _)
    | some A =>
      rw [hd] at htd
      obtain ⟨hAE, ⟨ha, hg, hv, hb⟩, hno, _⟩ := htd
      have hle : β ≤ max (6 * R) β := le_max_right _ _
      have hleZ : (β : ℤ) ≤ ((max (6 * R) β : ℕ) : ℤ) := Int.ofNat_le.mpr hle
      rw [htorso_eq, hbag_eq]
      exact ⟨hAE, ⟨ha.trans hle, hg.trans hleZ, hv.trans hle,
        fun W hW b hb' => (hb W hW b hb').trans hle⟩, hno⟩
  -- Part 2: Linear output length bound.
  have hlen_out : (1 :: (growSavedDecomposition xs).encode).length ≤ growOutputCoeff R L * (G.size + 1) := by
    rw [growSavedDecomposition_words xs]
    simp only [List.length_append, List.length_cons, List.length_nil]
    have hElen : (growEdgeStream 0 xs).length = 2 * (xs.length - 1) := by
      rw [growEdgeStream_eq, WordRAM.Std.length_edgeCells, growSavedTreeEdges_length]; wr_omega
    have hbag_nodup : ∀ t : Fin D.k, (D.bags.getD t []).Nodup := by
      intro t
      have ht : t.val < xs.length := by wr_omega
      simp only [D, growSavedSubtreeTD]
      rw [List.getD_eq_getElem _ _ (by simp [ht]), List.getElem_map]
      obtain ⟨c, hc, j, hj, _, hget⟩ := concatChildren_locate subs ht
      rw [hget]
      exact ((hsubs c hc).choose_spec.2.2.2.1 _ (List.getElem_mem hj)).1
    have hBcard_sum : ∑ t : Fin D.k, (D.bag t).card ≤ G.n + 6 * R * D.treeEdges.length :=
      decompose_bag_card_le hTD ⟨0, by wr_omega⟩ hadh
    have hEcard_sum : ∑ t : Fin D.k, torsoEdgeCard (D.torso G t) (D.bag t) ≤
        G.m + (6 * R) * (6 * R) * D.treeEdges.length :=
      sum_torsoEdgeCard_le hG hTD hadh
    have hDedges_le : D.treeEdges.length ≤ G.n := by
      rw [growSavedSubtreeTD_treeEdges_length]; wr_omega
    have hBstream : (growBagStream xs).length ≤ G.n + (6 * R + 1) * G.n := by
      have h1 : (growBagStream xs).length = xs.length + ∑ t : Fin D.k, (D.bag t).card := by
        unfold growBagStream
        rw [List.length_flatMap]
        have hmap : (xs.map fun x => (encList x.bag).length).sum =
            xs.length + (xs.map fun x => x.bag.length).sum := by
          have haux : ∀ l : List GrowSavedNode,
              (l.map fun x => (encList x.bag).length).sum = l.length + (l.map fun x => x.bag.length).sum := by
            intro l
            induction l with
            | nil => simp
            | cons y ys ih =>
              rw [List.map_cons, List.sum_cons, List.map_cons, List.sum_cons, List.length_cons, ih]
              simp only [encList, List.length_cons]
              wr_omega
          exact haux xs
        rw [hmap]
        congr 1
        rw [← List.ofFn_getElem_eq_map, List.sum_ofFn]
        refine Finset.sum_bij (fun (i : Fin xs.length) _ => (⟨i.val, by wr_omega⟩ : Fin D.k))
          (fun _ _ => Finset.mem_univ _)
          (fun _ _ _ _ h => Fin.ext (congrArg (fun t : Fin D.k => t.val) h))
          (fun t _ => ⟨⟨t.val, by wr_omega⟩, Finset.mem_univ _, Fin.ext rfl⟩) ?_
        intro i _
        have hnd := hbag_nodup ⟨i.val, by wr_omega⟩
        have hbagt : D.bag i.val = (xs[i.val]'i.isLt).bag.toFinset := growSavedSubtreeTD_bag 0 xs i.isLt
        have hnd' : (xs[i.val]'i.isLt).bag.Nodup := by
          simp only [D, growSavedSubtreeTD] at hnd
          rwa [List.getD_eq_getElem _ _ (by simp [i.isLt]), List.getElem_map] at hnd
        change (xs[i.val]'i.isLt).bag.length = (D.bag i.val).card
        rw [hbagt, List.toFinset_card_of_nodup hnd']
      rw [h1]
      have hR_le : 6 * R * D.treeEdges.length ≤ 6 * R * G.n := Nat.mul_le_mul_left _ hDedges_le
      wr_nlinarith only [hBcard_sum, hR_le, hlen_le]
    have hDstream : (growDrawingStream xs).length ≤
        xs.length + L * ((∑ t : Fin D.k, (D.bag t).card) +
          (∑ t : Fin D.k, torsoEdgeCard (D.torso G t) (D.bag t)) + xs.length) := by
      have h1 : (growDrawingStream xs).length =
          ∑ t : Fin D.k, (splitDrawingWords (xs[t.val]'(by wr_omega)).drawing).length := by
        unfold growDrawingStream
        rw [List.length_flatMap, ← List.ofFn_getElem_eq_map, List.sum_ofFn]
        exact Finset.sum_bij (fun (i : Fin xs.length) _ => (⟨i.val, by wr_omega⟩ : Fin D.k))
          (fun _ _ => Finset.mem_univ _)
          (fun _ _ _ _ h => Fin.ext (congrArg (fun t : Fin D.k => t.val) h))
          (fun t _ => ⟨⟨t.val, by wr_omega⟩, Finset.mem_univ _, Fin.ext rfl⟩)
          (fun _ _ => rfl)
      rw [h1]
      have hterm (t : Fin D.k) :
          (splitDrawingWords (xs[t.val]'(by wr_omega)).drawing).length ≤
            1 + L * ((D.bag t).card + torsoEdgeCard (D.torso G t) (D.bag t) + 1) := by
        have htd := htorsos t
        dsimp only at htd
        cases hd : (xs[t.val]'(by wr_omega)).drawing with
        | none => simp [splitDrawingWords]
        | some A =>
          rw [hd] at htd
          simp only [splitDrawingWords, Option.elim_some, List.length_cons]
          have := htd.2.2.2
          wr_omega
      calc ∑ t : Fin D.k, (splitDrawingWords (xs[t.val]'(by wr_omega)).drawing).length
          ≤ ∑ t : Fin D.k, (1 + L * ((D.bag t).card + torsoEdgeCard (D.torso G t) (D.bag t) + 1)) :=
            Finset.sum_le_sum fun t _ => hterm t
        _ = xs.length + L * ((∑ t : Fin D.k, (D.bag t).card) +
              (∑ t : Fin D.k, torsoEdgeCard (D.torso G t) (D.bag t)) + xs.length) := by
            simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const,
              Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one, hDk]
    have h6R : 6 * R * D.treeEdges.length ≤ 6 * R * G.n := Nat.mul_le_mul_left _ hDedges_le
    have h36R : 6 * R * (6 * R) * D.treeEdges.length ≤ 36 * R * R * G.n := by
      have : 6 * R * (6 * R) = 36 * R * R := by ring
      rw [this]
      exact Nat.mul_le_mul_left _ hDedges_le
    have hsum_inner : (∑ t : Fin D.k, (D.bag t).card) +
        (∑ t : Fin D.k, torsoEdgeCard (D.torso G t) (D.bag t)) + xs.length ≤
        (36 * R * R + 6 * R + 2) * (G.size + 1) := by
      have hGn_le : G.n ≤ G.size := Nat.le_add_right _ _
      have hGm_le : G.m ≤ G.size := Nat.le_add_left _ _
      have hsz : G.n + G.m = G.size := rfl
      wr_nlinarith only [hBcard_sum, hEcard_sum, h6R, h36R, hlen_le, hGn_le, hGm_le, hsz]
    have hDstream' : (growDrawingStream xs).length ≤
        G.n + L * ((36 * R * R + 6 * R + 2) * (G.size + 1)) :=
      hDstream.trans (Nat.add_le_add hlen_le (Nat.mul_le_mul_left L hsum_inner))
    unfold growOutputCoeff
    have hGn_le : G.n ≤ G.size := Nat.le_add_right _ _
    have hElen' : (growEdgeStream 0 xs).length ≤ 2 * G.n := by wr_omega
    have hBstream' : (growBagStream xs).length ≤ (6 * R + 2) * (G.size + 1) := by
      wr_nlinarith only [hBstream, hGn_le]
    have hElen'' : (growEdgeStream 0 xs).length ≤ 2 * (G.size + 1) := by wr_omega
    have hDstream'' : (growDrawingStream xs).length ≤
        (G.size + 1) + L * ((36 * R * R + 6 * R + 2) * (G.size + 1)) := by
      wr_nlinarith only [hDstream', hGn_le]
    have hcomb : 0 + 1 + 1 + (growBagStream xs).length + (0 + 1) +
        (growEdgeStream 0 xs).length + (0 + 1) + (growDrawingStream xs).length ≤
        4 + (6 * R + 5) * (G.size + 1) + L * ((36 * R * R + 6 * R + 2) * (G.size + 1)) := by
      have hmul : (6 * R + 2) * (G.size + 1) + 2 * (G.size + 1) + (G.size + 1) =
          (6 * R + 5) * (G.size + 1) := by ring
      wr_omega
    have hcoeff : 4 + (6 * R + 5) * (G.size + 1) +
        L * ((36 * R * R + 6 * R + 2) * (G.size + 1)) ≤
        ((L + 1) * (36 * R * R + 6 * R + 6) + 10) * (G.size + 1) := by
      have h1 : 4 ≤ 10 * (G.size + 1) := by wr_omega
      have h2 : (6 * R + 5) * (G.size + 1) ≤ (36 * R * R + 6 * R + 6) * (G.size + 1) :=
        Nat.mul_le_mul_right _ (by wr_omega)
      have h3 : L * ((36 * R * R + 6 * R + 2) * (G.size + 1)) ≤
          L * ((36 * R * R + 6 * R + 6) * (G.size + 1)) :=
        Nat.mul_le_mul_left L (Nat.mul_le_mul_right _ (by wr_omega))
      have hring : (36 * R * R + 6 * R + 6) * (G.size + 1) +
          L * ((36 * R * R + 6 * R + 6) * (G.size + 1)) + 10 * (G.size + 1) =
          ((L + 1) * (36 * R * R + 6 * R + 6) + 10) * (G.size + 1) := by ring
      wr_omega
    exact hcomb.trans hcoeff
  exact ⟨hans, hlen_out⟩

end MinorDecomp
