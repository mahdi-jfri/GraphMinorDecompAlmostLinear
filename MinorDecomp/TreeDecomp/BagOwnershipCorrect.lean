module

public import MinorDecomp.TreeDecomp.BagOwnershipEmit
import MinorDecomp.Wram.FastArithHook

/-!
# Lemma 11.2 algorithm — Part 4: adhesion vertices and the number of tree edges

For **Lemma 11.2 (Bag ownership)** (Section 11), this file proves facts about the
adhesion vertices of a bag (`adhVertsOfBag_nodup`, `mem_adhVertsOfBag_iff`), a bijection between
the tree edges and the non-root nodes (`treeEdges_bijection`), and
`D.treeEdges.length + 1 = D.k` (`treeEdges_length_add_one`).
-/

@[expose] public section

open WordRAM.Std

namespace MinorDecomp

/-! ## Adhesion vertices and tree-edge count -/

lemma adhVertsOfBag_nodup {t : ℕ} {high vs : List ℕ} (hnd : vs.Nodup) :
    (adhVertsOfBag t high vs).Nodup :=
  hnd.filter _

lemma mem_adhVertsOfBag_iff {G : Graph} {D : TreeDecomp} (hD : D.IsTreeDecomposition G)
    (r : Fin D.k) {par high : List ℕ} (hpar : IsParentArray D r par)
    (hhigh : ∀ v (hv : v < G.n), high.getD v 0 = (highestBag hD r v hv).1)
    {t : Fin D.k} (ht : t ≠ r) (v : ℕ) :
    v ∈ adhVertsOfBag t.1 high (bagFun D t.1) ↔
      v ∈ D.bag t.1 ∩ D.bag (par.getD t.1 0) := by
  obtain ⟨hp_lt, hadj, hdist⟩ := hpar.2 t ht
  have hiff := mem_parent_adhesion_iff hD r hadj hdist v
  simp only [adhVertsOfBag, List.mem_filter, decide_eq_true_eq, ← mem_bag_iff_mem_bagFun]
  rw [hiff]
  constructor
  · rintro ⟨hv_bag, hne⟩
    have hv_lt : v < G.n := hD.2.2.2.2.1 t v hv_bag
    refine ⟨hv_lt, hv_bag, fun hEq => hne ?_⟩
    rw [hhigh v hv_lt, hEq]
  · rintro ⟨hv_lt, hv_bag, hne⟩
    refine ⟨hv_bag, fun hEq => hne ?_⟩
    exact Fin.ext (by rw [← hhigh v hv_lt, hEq])

/-- Every tree edge in `D.treeEdges` connects two distinct nodes at different distances from `r`;
the deeper node has the shallower node as its parent in `par`. -/
lemma parent_of_treeEdge {D : TreeDecomp} (he : ∀ e ∈ D.treeEdges, e.1 < D.k ∧ e.2 < D.k ∧ e.1 ≠ e.2)
    (hT : D.tree.IsTree) (r : Fin D.k) {par : List ℕ} (hpar : IsParentArray D r par)
    {e : ℕ × ℕ} (hmem : e ∈ D.treeEdges) :
    ∃ (t : Fin D.k) (_ht : t ≠ r),
      Joins e (par.getD t.1 0) t.1 := by
  obtain ⟨h1, h2, hne⟩ := he e hmem
  let a : Fin D.k := ⟨e.1, h1⟩
  let b : Fin D.k := ⟨e.2, h2⟩
  have hadj : D.tree.Adj a b := ⟨fun h => hne (congrArg Fin.val h), e, hmem, Or.inl ⟨rfl, rfl⟩⟩
  have hdne := hT.dist_ne_of_adj r hadj
  rcases Nat.lt_or_gt_of_ne hdne with hlt | hgt
  · have hbr : b ≠ r := by
      intro h; subst h; simp at hlt
    obtain ⟨hp_lt, hadj_p, hdist_p⟩ := hpar.2 b hbr
    obtain ⟨p, ⟨_, _⟩, huniq⟩ := exists_unique_parent hT r b hbr
    have ha_eq : a = p := huniq a ⟨hadj, hlt⟩
    have hp_eq : (⟨par.getD b.1 0, hp_lt⟩ : Fin D.k) = p := huniq _ ⟨hadj_p, by wr_omega⟩
    have hpar_b : par.getD b.1 0 = a.1 := congrArg Fin.val (hp_eq.trans ha_eq.symm)
    exact ⟨b, hbr, Or.inl ⟨hpar_b.symm, rfl⟩⟩
  · have har : a ≠ r := by
      intro h; subst h; simp at hgt
    obtain ⟨hp_lt, hadj_p, hdist_p⟩ := hpar.2 a har
    obtain ⟨p, ⟨_, _⟩, huniq⟩ := exists_unique_parent hT r a har
    have hb_eq : b = p := huniq b ⟨hadj.symm, hgt⟩
    have hp_eq : (⟨par.getD a.1 0, hp_lt⟩ : Fin D.k) = p := huniq _ ⟨hadj_p, by wr_omega⟩
    have hpar_a : par.getD a.1 0 = b.1 := congrArg Fin.val (hp_eq.trans hb_eq.symm)
    exact ⟨a, har, Or.inr ⟨rfl, hpar_a.symm⟩⟩

/-- In a valid tree decomposition, each non-root node corresponds bijectively to its parent tree
edge in `D.treeEdges`; consequently `D.treeEdges.length + 1 = D.k`. -/
lemma treeEdges_bijection {D : TreeDecomp}
    (he : ∀ e ∈ D.treeEdges, e.1 < D.k ∧ e.2 < D.k ∧ e.1 ≠ e.2)
    (hnd : (D.treeEdges.map fun e => s(e.1, e.2)).Nodup)
    (hT : D.tree.IsTree) (r : Fin D.k) {par : List ℕ} (hpar : IsParentArray D r par) :
    ∀ f : ℕ → ℕ → ℕ, (∀ a b, f a b = f b a) →
      (∑ t ∈ Finset.univ.filter (fun t : Fin D.k => t ≠ r), f t.1 (par.getD t.1 0)) =
        (D.treeEdges.map fun e => f e.1 e.2).sum := by
  intro f hsym
  have hmap_sum : (D.treeEdges.map fun e => f e.1 e.2).sum =
      ∑ j : Fin D.treeEdges.length, f D.treeEdges[j.1].1 D.treeEdges[j.1].2 := by
    have hgen : ∀ L : List (ℕ × ℕ),
        (L.map fun e => f e.1 e.2).sum = ∑ j : Fin L.length, f L[j.1].1 L[j.1].2 := by
      intro L
      induction L with
      | nil => simp
      | cons e rest ih =>
        simp only [List.map_cons, List.sum_cons, List.length_cons, Fin.sum_univ_succ,
          Fin.val_zero, List.getElem_cons_zero, Fin.val_succ, List.getElem_cons_succ, ih]
    exact hgen D.treeEdges
  rw [hmap_sum]
  -- Define the bijection `g : {t ≠ r} → Fin D.treeEdges.length` picking the unique edge joining
  -- `t` and `par[t]`.
  have hex : ∀ t : Fin D.k, t ≠ r →
      ∃ j : Fin D.treeEdges.length, Joins D.treeEdges[j.1] (par.getD t.1 0) t.1 := by
    intro t ht
    obtain ⟨_, hadj, _⟩ := hpar.2 t ht
    rcases hadj with ⟨_, e, he_mem, hj⟩
    obtain ⟨idx, hidx, rfl⟩ := List.getElem_of_mem he_mem
    exact ⟨⟨idx, hidx⟩, hj⟩
  have hsym2_eq : ∀ {e : ℕ × ℕ} {u v : ℕ}, Joins e u v ↔ s(e.1, e.2) = s(u, v) := by
    rintro ⟨e1, e2⟩ u v
    simp [Joins]
  refine Finset.sum_bij
    (fun t ht => Classical.choose (hex t (Finset.mem_filter.mp ht).2))
    (fun _ _ => Finset.mem_univ _)
    (fun t₁ ht₁ t₂ ht₂ heq => ?_)
    (fun j _ => ?_)
    (fun t ht => ?_)
  · have h1 := Classical.choose_spec (hex t₁ (Finset.mem_filter.mp ht₁).2)
    have h2 := Classical.choose_spec (hex t₂ (Finset.mem_filter.mp ht₂).2)
    rw [heq] at h1
    have hs : s(par.getD t₁.1 0, t₁.1) = s(par.getD t₂.1 0, t₂.1) :=
      (hsym2_eq.mp h1).symm.trans (hsym2_eq.mp h2)
    rw [Sym2.eq_iff] at hs
    obtain ⟨hp1, _, hd1⟩ := hpar.2 t₁ (Finset.mem_filter.mp ht₁).2
    obtain ⟨hp2, _, hd2⟩ := hpar.2 t₂ (Finset.mem_filter.mp ht₂).2
    rcases hs with ⟨_, hEq⟩ | ⟨hEq1, hEq2⟩
    · exact Fin.ext hEq
    · exfalso
      have ht1_eq : t₁ = ⟨par.getD t₂.1 0, hp2⟩ := Fin.ext hEq2
      have ht2_eq : t₂ = ⟨par.getD t₁.1 0, hp1⟩ := Fin.ext hEq1.symm
      rw [← ht2_eq] at hd1
      rw [← ht1_eq] at hd2
      wr_omega
  · obtain ⟨t, ht, hj⟩ := parent_of_treeEdge he hT r hpar (List.getElem_mem j.2)
    refine ⟨t, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ht⟩, ?_⟩
    have hj' := Classical.choose_spec (hex t ht)
    have hs : s(D.treeEdges[(Classical.choose (hex t ht)).1].1,
                D.treeEdges[(Classical.choose (hex t ht)).1].2) =
              s(D.treeEdges[j.1].1, D.treeEdges[j.1].2) :=
      (hsym2_eq.mp hj').trans (hsym2_eq.mp hj).symm
    have hidx : (⟨(Classical.choose (hex t ht)).1, by simp⟩ : Fin (D.treeEdges.map fun e => s(e.1, e.2)).length) =
        ⟨j.1, by simp⟩ :=
      List.nodup_iff_injective_getElem.mp hnd (by simpa only [List.getElem_map] using hs)
    exact Fin.ext (Fin.mk.inj hidx)
  · have hj := Classical.choose_spec (hex t (Finset.mem_filter.mp ht).2)
    rcases hj with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [h1, h2, hsym]
    · rw [h1, h2]

theorem treeEdges_length_add_one {G : Graph} {D : TreeDecomp} (hD : D.IsTreeDecomposition G)
    (r : Fin D.k) : D.treeEdges.length + 1 = D.k := by
  have he : ∀ e ∈ D.treeEdges, e.1 < D.k ∧ e.2 < D.k ∧ e.1 ≠ e.2 := hD.1
  let dist : List ℕ := (List.range D.k).map fun t =>
    if ht : t < D.k then D.tree.dist r ⟨t, ht⟩ else 0
  have hdist : ∀ t : Fin D.k, dist.getD t.1 0 = D.tree.dist r t := by
    intro t
    rw [List.getD_eq_getElem _ _ (by simp [dist])]
    simp [dist, t.2]
  have hpar := computeParents_isParent he hD.2.2.1 r hdist (List.length_replicate (n := D.k) (a := r.1))
  have hbij := treeEdges_bijection he hD.2.1 hD.2.2.1 r hpar (fun _ _ => 1) (fun _ _ => rfl)
  simp only [Finset.sum_const, smul_eq_mul, mul_one, List.map_const', List.sum_replicate] at hbij
  have hcard : (Finset.univ.filter (fun t : Fin D.k => t ≠ r)).card + 1 = D.k := by
    have hfilt : (Finset.univ.filter (fun t : Fin D.k => t ≠ r)) = Finset.univ.erase r := by
      ext t; simp [Finset.mem_erase]
    rw [hfilt, Finset.card_erase_of_mem (Finset.mem_univ r), Finset.card_univ, Fintype.card_fin]
    have : 0 < D.k := Fin.pos r
    wr_omega
  wr_omega

end MinorDecomp
