module

public import MinorDecomp.Lean.Bodlaender
public import MinorDecomp.Lean.UnbrLeanMergeEquiv
import MinorDecomp.Wram.FastArithHook

/-!
# Korhonen's Lemma 5.7, for the decomposition that the program builds

Lemma 5.7 (`lem:matchinguncontract`) takes a matching `M` of `G` and a
`k`-lean tree decomposition of `G / M`, and replaces each vertex `w_{uv}` of each bag by the two
vertices `u` and `v`. The result is a `(2k, k)`-unbreakable tree decomposition of `G` with
adhesion `≤ 2(k - 1)`. The program builds it with a fixed list form, so we prove these facts for
that form.

The map `π` from `V(G)` onto `V(G / M)` is given as a list `pl` (vertex `v` goes to `pl[v]`).

* `uncFib pl n y` lists the vertices `v < n` with `π v = y`, in increasing order. For a matching
  it has at most two entries (`IsContractMatching.fiber_card_le_two`).
* `uncBag pl n b` replaces each vertex `y` of the bag list `b` by the first two entries of
  `uncFib pl n y`. This is what the program writes, since it keeps at most two preimages.
* `uncTD pl n D` has the bags `uncBag pl n b` and the tree edges of `D`.

`uncTD_lift` is Lemma 5.7 for `uncTD`. The proof follows Korhonen's proof. The step on
unbreakability is `isUnbreakableSet_unc`: if a bag `X` is `(k, k)`-unbreakable in `G / M`, then its
preimage is `(2k, k)`-unbreakable in `G`.
-/

@[expose] public section

namespace MinorDecomp

/-- The vertices `v < n` with `pl[v] = y`, in increasing order. -/
def uncFib (pl : List ℕ) (n y : ℕ) : List ℕ := (List.range n).filter fun v => pl.getD v 0 = y

/-- A bag of `G`: each vertex `y` of the bag `b` of `G / M` replaced by its first two
preimages. -/
def uncBag (pl : List ℕ) (n : ℕ) (b : List ℕ) : List ℕ :=
  b.flatMap fun y => (uncFib pl n y).take 2

/-- The decomposition of Lemma 5.7: the bags `uncBag pl n b`, and the tree of `D`. -/
def uncTD (pl : List ℕ) (n : ℕ) (D : TreeDecomp) : TreeDecomp :=
  ⟨D.bags.map (uncBag pl n), D.treeEdges⟩

lemma uncTD_k (pl : List ℕ) (n : ℕ) (D : TreeDecomp) : (uncTD pl n D).k = D.k := by
  simp [uncTD, TreeDecomp.k]

lemma mem_uncFib {pl : List ℕ} {n y v : ℕ} : v ∈ uncFib pl n y ↔ v < n ∧ pl.getD v 0 = y := by
  simp [uncFib]

lemma length_uncFib (pl : List ℕ) (n y : ℕ) :
    (uncFib pl n y).length = ((Finset.range n).filter fun v => pl.getD v 0 = y).card := by
  have hnd : (uncFib pl n y).Nodup := List.Nodup.filter _ List.nodup_range
  rw [← List.toFinset_card_of_nodup hnd]
  congr 1
  ext v
  simp [mem_uncFib]

/-- With fibres of size at most two, a vertex is in `uncBag pl n b` when it is below `n` and its
image is in `b`. -/
lemma mem_uncBag {pl : List ℕ} {n : ℕ} (hfib : ∀ y, (uncFib pl n y).length ≤ 2) {b : List ℕ}
    {v : ℕ} : v ∈ uncBag pl n b ↔ v < n ∧ pl.getD v 0 ∈ b := by
  simp only [uncBag, List.mem_flatMap]
  constructor
  · rintro ⟨y, hy, hv⟩
    rw [List.take_of_length_le (hfib y)] at hv
    obtain ⟨hvn, rfl⟩ := mem_uncFib.mp hv
    exact ⟨hvn, hy⟩
  · rintro ⟨hv, hy⟩
    exact ⟨_, hy, by rw [List.take_of_length_le (hfib _)]; exact mem_uncFib.mpr ⟨hv, rfl⟩⟩

lemma uncTD_bag {pl : List ℕ} {n : ℕ} (hfib : ∀ y, (uncFib pl n y).length ≤ 2)
    (D : TreeDecomp) (t : ℕ) :
    (uncTD pl n D).bag t = (Finset.range n).filter fun v => pl.getD v 0 ∈ D.bag t := by
  have hget : (D.bags.map (uncBag pl n)).getD t [] = uncBag pl n (D.bags.getD t []) := by
    simp only [List.getD_eq_getElem?_getD, List.getElem?_map]
    cases D.bags[t]? <;> simp [uncBag]
  ext v
  simp only [TreeDecomp.bag, uncTD, hget, List.mem_toFinset, Finset.mem_filter, Finset.mem_range]
  exact mem_uncBag hfib

/-- The nodes of `uncTD pl n D` are the nodes of `D`. -/
def uncSigma (pl : List ℕ) (n : ℕ) (D : TreeDecomp) : Fin D.k ≃ Fin (uncTD pl n D).k :=
  finCongr (uncTD_k pl n D).symm

lemma uncTD_tree_adj (pl : List ℕ) (n : ℕ) (D : TreeDecomp) (i j : Fin D.k) :
    (uncTD pl n D).tree.Adj (uncSigma pl n D i) (uncSigma pl n D j) ↔ D.tree.Adj i j := by
  simp only [TreeDecomp.tree, uncSigma, finCongr_apply, ne_eq, Fin.ext_iff, Fin.val_cast]
  rfl

/-- **The step on unbreakability in Lemma 5.7.** If `X` is `(k, k)`-unbreakable in `G / M`, the
set of vertices of `G` that `π` maps into `X` is `(2k, k)`-unbreakable in `G`. This is the second
half of Korhonen's proof of Lemma 5.7. -/
theorem isUnbreakableSet_unc {G G' : Graph} {M : Finset (ℕ × ℕ)} {π : ℕ → ℕ} {k : ℕ}
    (hM : G.IsMatching M) (hc : G.IsContractMatching M G' π) {X : Finset ℕ}
    (hX : G'.IsUnbreakableSet k k X) :
    G.IsUnbreakableSet (2 * k) k ((Finset.range G.n).filter fun v => π v ∈ X) := by
  classical
  intro A B hAB hord
  set W := (Finset.range G.n).filter fun v => π v ∈ X with hW
  have hWsub : W ⊆ Finset.range G.n := Finset.filter_subset _ _
  let A' := A.image π
  let B's := B.image π
  have hAB' : G'.IsSeparation A' B's := by
    refine ⟨?_, ?_⟩
    · apply Finset.Subset.antisymm
      · refine Finset.union_subset ?_ ?_
        · intro y hy; obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hy
          exact Finset.mem_range.mpr (hc.2.1 v (Finset.mem_range.mp (hAB.subset_range_left hv)))
        · intro y hy; obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hy
          exact Finset.mem_range.mpr (hc.2.1 v (Finset.mem_range.mp (hAB.subset_range_right hv)))
      · intro y hy
        obtain ⟨v, hv, rfl⟩ := hc.2.2.1 y (Finset.mem_range.mp hy)
        rcases Finset.mem_union.mp (hAB.1.symm ▸ Finset.mem_range.mpr hv) with hA | hB
        · exact Finset.mem_union_left _ (Finset.mem_image_of_mem π hA)
        · exact Finset.mem_union_right _ (Finset.mem_image_of_mem π hB)
    · intro x hx y hy hadj'
      obtain ⟨_, u, hu, v, hv, rfl, rfl, hadjG⟩ := (hc.2.2.2.2 x y).mp hadj'
      have huNotB : u ∉ B := fun h => (Finset.mem_sdiff.mp hx).2 (Finset.mem_image_of_mem π h)
      have hvNotA : v ∉ A := fun h => (Finset.mem_sdiff.mp hy).2 (Finset.mem_image_of_mem π h)
      have huA : u ∈ A :=
        (Finset.mem_union.mp (hAB.1.symm ▸ Finset.mem_range.mpr hu)).resolve_right huNotB
      have hvB : v ∈ B :=
        (Finset.mem_union.mp (hAB.1.symm ▸ Finset.mem_range.mpr hv)).resolve_left hvNotA
      exact hAB.2 u (Finset.mem_sdiff.mpr ⟨huA, huNotB⟩) v (Finset.mem_sdiff.mpr ⟨hvB, hvNotA⟩)
        hadjG
  have hinter_eq : A' ∩ B's = (A ∩ B).image π := by
    apply Finset.Subset.antisymm
    · intro y hy
      obtain ⟨u, huA, hpu⟩ := Finset.mem_image.mp (Finset.mem_inter.mp hy).1
      obtain ⟨v, hvB, hpv⟩ := Finset.mem_image.mp (Finset.mem_inter.mp hy).2
      by_cases huv : u = v
      · subst huv; exact Finset.mem_image.mpr ⟨u, Finset.mem_inter.mpr ⟨huA, hvB⟩, hpu⟩
      · have hu_lt := Finset.mem_range.mp (hAB.subset_range_left huA)
        have hv_lt := Finset.mem_range.mp (hAB.subset_range_right hvB)
        obtain ⟨e, heM, hje⟩ := (hc.2.2.2.1 u hu_lt v hv_lt huv).mp (hpu.trans hpv.symm)
        have hadj : G.adj.Adj u v := by
          rcases hje with ⟨h1', h2'⟩ | ⟨h1', h2'⟩
          · rw [← h1', ← h2']; exact hM.1 e heM
          · rw [← h1', ← h2']; exact (hM.1 e heM).symm
        by_cases huB : u ∈ B
        · exact Finset.mem_image.mpr ⟨u, Finset.mem_inter.mpr ⟨huA, huB⟩, hpu⟩
        · by_cases hvA : v ∈ A
          · exact Finset.mem_image.mpr ⟨v, Finset.mem_inter.mpr ⟨hvA, hvB⟩, hpv⟩
          · exact (hAB.2 u (Finset.mem_sdiff.mpr ⟨huA, huB⟩)
              v (Finset.mem_sdiff.mpr ⟨hvB, hvA⟩) hadj).elim
    · intro y hy
      obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hy
      exact Finset.mem_inter.mpr ⟨Finset.mem_image_of_mem π (Finset.mem_inter.mp hv).1,
        Finset.mem_image_of_mem π (Finset.mem_inter.mp hv).2⟩
  have hord' : (A' ∩ B's).card < k := by
    rw [hinter_eq]; exact lt_of_le_of_lt Finset.card_image_le hord
  have hA_sub : (A ∩ W).image π ⊆ A' ∩ X := by
    intro y hy; obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hy
    exact Finset.mem_inter.mpr ⟨Finset.mem_image_of_mem π (Finset.mem_inter.mp hv).1,
      (Finset.mem_filter.mp (Finset.mem_inter.mp hv).2).2⟩
  have hB_sub : (B ∩ W).image π ⊆ B's ∩ X := by
    intro y hy; obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hy
    exact Finset.mem_inter.mpr ⟨Finset.mem_image_of_mem π (Finset.mem_inter.mp hv).1,
      (Finset.mem_filter.mp (Finset.mem_inter.mp hv).2).2⟩
  have hA_le := (hc.card_le_two_mul_image hM (Finset.inter_subset_right.trans hWsub)).trans
    (Nat.mul_le_mul_left 2 (Finset.card_le_card hA_sub))
  have hB_le := (hc.card_le_two_mul_image hM (Finset.inter_subset_right.trans hWsub)).trans
    (Nat.mul_le_mul_left 2 (Finset.card_le_card hB_sub))
  rcases hX A' B's hAB' hord' with h1 | h2
  · exact Or.inl (by omega)
  · exact Or.inr (by omega)

/-- **Korhonen, Lemma 5.7, for `uncTD`.** For a matching `M` of `G`, a map `π = pl[·]` onto
`G / M`, and a `k`-lean tree decomposition `D` of `G / M`, the decomposition `uncTD pl n D` is a
`(2k, k)`-unbreakable tree decomposition of `G` with adhesion `≤ 2(k - 1)`. -/
theorem uncTD_lift {G G' : Graph} {M : Finset (ℕ × ℕ)} {pl : List ℕ} {k : ℕ}
    (hG : G.IsValid) (hM : G.IsMatching M) (hc : G.IsContractMatching M G' fun v => pl.getD v 0)
    {D : TreeDecomp} (hlean : D.IsLean G' k) :
    (uncTD pl G.n D).IsTreeDecomposition G ∧ (uncTD pl G.n D).IsUnbreakable G (2 * k) k ∧
      ∀ s t : Fin (uncTD pl G.n D).k, (uncTD pl G.n D).tree.Adj s t →
        ((uncTD pl G.n D).bag s ∩ (uncTD pl G.n D).bag t).card ≤ 2 * (k - 1) := by
  classical
  have hD' : D.IsTreeDecomposition G' := hlean.1
  have hfib : ∀ y, (uncFib pl G.n y).length ≤ 2 := fun y => by
    rw [length_uncFib]; exact hc.fiber_card_le_two hM y
  have hk : (uncTD pl G.n D).k = D.k := uncTD_k pl G.n D
  let σ := uncSigma pl G.n D
  have hσ : ∀ i, ((σ i : Fin (uncTD pl G.n D).k) : ℕ) = i := fun _ => rfl
  have hbag := uncTD_bag hfib D
  have hadj : ∀ i j, (uncTD pl G.n D).tree.Adj (σ i) (σ j) ↔ D.tree.Adj i j :=
    uncTD_tree_adj pl G.n D
  have hmem : ∀ (t : ℕ) (v : ℕ), v < G.n →
      (v ∈ (uncTD pl G.n D).bag t ↔ pl.getD v 0 ∈ D.bag t) := fun t v hv => by
    rw [hbag]; simp [hv]
  refine ⟨⟨fun e he => ?_, hD'.2.1, (TreeDecomp.treeIsoOfEquiv σ hadj).isTree_iff.mp hD'.2.2.1,
    fun h0 => ?_, fun t v hv => ?_, fun v hv => ?_, fun e he => ?_, fun v hv => ?_⟩, ?_, ?_⟩
  · rw [hk]; exact hD'.1 e he
  · rw [hk]
    apply hD'.2.2.2.1
    by_contra hne
    obtain ⟨v, hv, _⟩ := hc.2.2.1 0 (Nat.pos_of_ne_zero hne)
    omega
  · rw [hbag] at hv
    exact Finset.mem_range.mp (Finset.mem_filter.mp hv).1
  · obtain ⟨t, ht⟩ := hD'.2.2.2.2.2.1 (pl.getD v 0) (hc.2.1 v hv)
    exact ⟨σ t, (hmem _ v hv).mpr ht⟩
  · have h1 := (hG e he).1
    have h2 := (hG e he).2
    by_cases hpi : pl.getD e.1 0 = pl.getD e.2 0
    · obtain ⟨t, ht⟩ := hD'.2.2.2.2.2.1 (pl.getD e.1 0) (hc.2.1 e.1 h1)
      exact ⟨σ t, (hmem _ _ h1).mpr ht, (hmem _ _ h2).mpr (hpi ▸ ht)⟩
    · have hne : e.1 ≠ e.2 := fun h => hpi (congrArg (fun v => pl.getD v 0) h)
      have hadjG : G.adj.Adj e.1 e.2 := ⟨hne, e, he, Or.inl ⟨rfl, rfl⟩⟩
      have hadj' : G'.adj.Adj (pl.getD e.1 0) (pl.getD e.2 0) :=
        (hc.2.2.2.2 _ _).mpr ⟨hpi, e.1, h1, e.2, h2, rfl, rfl, hadjG⟩
      obtain ⟨_, e', he', hj'⟩ := hadj'
      obtain ⟨t, ht1, ht2⟩ := hD'.2.2.2.2.2.2.1 e' he'
      refine ⟨σ t, (hmem _ _ h1).mpr ?_, (hmem _ _ h2).mpr ?_⟩
      · rcases hj' with ⟨ha, _⟩ | ⟨_, hb⟩
        · exact ha ▸ ht1
        · exact hb ▸ ht2
      · rcases hj' with ⟨_, hb⟩ | ⟨ha, _⟩
        · exact hb ▸ ht2
        · exact ha ▸ ht1
  · -- the nodes whose bags hold `v` are the nodes of `D` whose bags hold `π v`
    have hc' := hD'.2.2.2.2.2.2.2 (pl.getD v 0) (hc.2.1 v hv)
    let isoV : D.tree.induce {t : Fin D.k | pl.getD v 0 ∈ D.bag t} ≃g
        (uncTD pl G.n D).tree.induce {t : Fin (uncTD pl G.n D).k | v ∈ (uncTD pl G.n D).bag t} :=
      { toFun := fun t => ⟨σ t.1, (hmem _ v hv).mpr t.2⟩
        invFun := fun t => ⟨σ.symm t.1, by
          have := (hmem t.1 v hv).mp t.2
          exact this⟩
        left_inv := fun t => Subtype.ext (σ.symm_apply_apply t.1)
        right_inv := fun t => Subtype.ext (σ.apply_symm_apply t.1)
        map_rel_iff' := fun {a b} => hadj a.1 b.1 }
    exact isoV.connected_iff.mp hc'
  · intro t
    rw [hbag]
    exact isUnbreakableSet_unc hM hc ((hlean.isUnbreakable le_rfl) (σ.symm t))
  · intro s t hst
    have hst' : D.tree.Adj (σ.symm s) (σ.symm t) := by
      rw [← hadj, σ.apply_symm_apply, σ.apply_symm_apply]; exact hst
    have hlt : (D.bag (σ.symm s) ∩ D.bag (σ.symm t)).card < k := hlean.2.1 _ _ hst'
    rw [hbag, hbag]
    have hsub_img : (((Finset.range G.n).filter fun v => pl.getD v 0 ∈ D.bag s) ∩
        ((Finset.range G.n).filter fun v => pl.getD v 0 ∈ D.bag t)).image (fun v => pl.getD v 0) ⊆
        D.bag (σ.symm s) ∩ D.bag (σ.symm t) := by
      intro y hy
      obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hy
      exact Finset.mem_inter.mpr
        ⟨(Finset.mem_filter.mp (Finset.mem_inter.mp hv).1).2,
         (Finset.mem_filter.mp (Finset.mem_inter.mp hv).2).2⟩
    have hle1 := hc.card_le_two_mul_image hM
      (X := ((Finset.range G.n).filter fun v => pl.getD v 0 ∈ D.bag s) ∩
        ((Finset.range G.n).filter fun v => pl.getD v 0 ∈ D.bag t))
      (Finset.inter_subset_left.trans (Finset.filter_subset _ _))
    have hle2 := Finset.card_le_card hsub_img
    omega

end MinorDecomp
