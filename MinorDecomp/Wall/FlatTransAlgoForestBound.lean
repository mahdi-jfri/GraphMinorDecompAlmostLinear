module

public import MinorDecomp.Wall.GallaiJumps
import MinorDecomp.Wram.FastArithHook

/-!
# Bounding the size of a Gallai forest certificate

The counting part of GSW Theorem 6.3 (arXiv:2504.02532v1, Section 6.1)
applies to every subcubic forest with its stated terminal conditions.
It does not need maximality. Applying the existing leaf-to-leaf path theorem
to each component gives either a linkage of order `q` or fewer than `4q`
leaves and degree-three vertices together. This bound controls the number
of extensions in the program used by GSW Lemma 7.1.
-/

namespace MinorDecomp.Wall

private lemma mem_of_head? {V : Type*} {P : List V} {u : V} (h : P.head? = some u) : u ∈ P := by
  cases P with
  | nil => simp at h
  | cons a t => simp at h; subst h; simp

private lemma mem_of_getLast? {V : Type*} {P : List V} {v : V} (h : P.getLast? = some v) :
    v ∈ P := by
  rw [List.getLast?_eq_some_iff] at h
  rcases h with ⟨l, rfl⟩
  simp

private lemma head?_ne_getLast?_of_nodup {V : Type*} {P : List V} {u v : V}
    (hnd : P.Nodup) (hlen : 2 ≤ P.length) (hu : P.head? = some u) (hv : P.getLast? = some v) :
    u ≠ v := by
  cases P with
  | nil => simp at hlen
  | cons a t =>
    simp at hu; subst hu
    cases t with
    | nil => simp at hlen
    | cons b t' =>
      rw [List.nodup_cons] at hnd
      have hv_in : v ∈ b :: t' := by
        have : (a :: b :: t').getLast? = (b :: t').getLast? := by simp
        rw [this] at hv
        exact mem_of_getLast? hv
      intro h; subst h; exact hnd.1 hv_in

private lemma mem_pathInner_iff {V : Type*} {P : List V} {u v x : V}
    (hnd : P.Nodup) (hu : P.head? = some u) (hv : P.getLast? = some v) :
    x ∈ pathInner P ↔ x ∈ P ∧ x ≠ u ∧ x ≠ v := by
  unfold pathInner
  cases P with
  | nil => simp at hu
  | cons a t =>
    simp only [List.head?_cons, Option.some.injEq] at hu
    subst hu
    rw [List.nodup_cons] at hnd
    simp only [List.tail_cons, List.mem_cons]
    cases t with
    | nil =>
      simp only [List.getLast?_singleton, Option.some.injEq] at hv
      subst hv
      simp
    | cons b t' =>
      have hlast : (a :: b :: t').getLast? = (b :: t').getLast? := rfl
      rw [hlast] at hv
      have hne : b :: t' ≠ [] := List.cons_ne_nil _ _
      have hdrop : (b :: t').dropLast ++ [v] = b :: t' := by
        have := List.dropLast_append_getLast hne
        have hgl : (b :: t').getLast hne = v := by
          rw [List.getLast?_eq_getLast_of_ne_nil hne] at hv
          exact Option.some.inj hv
        rwa [hgl] at this
      have hnd_t : (b :: t').Nodup := hnd.2
      rw [← hdrop, List.nodup_append] at hnd_t
      constructor
      · intro hx
        have hxt : x ∈ b :: t' := by rw [← hdrop]; exact List.mem_append_left _ hx
        refine ⟨Or.inr hxt, ?_, ?_⟩
        · intro h; subst h; exact hnd.1 hxt
        · intro h; rw [h] at hx; exact hnd_t.2.2 v hx v (List.mem_singleton_self v) rfl
      · rintro ⟨rfl | hxt, hxu, hxv⟩
        · exact absurd rfl hxu
        · rw [← hdrop, List.mem_append, List.mem_singleton] at hxt
          rcases hxt with h | rfl
          · exact h
          · exact absurd rfl hxv

private lemma isSimplePath_mono {V : Type*} {G₁ G₂ : SimpleGraph V} (hle : G₁ ≤ G₂)
    {P : List V} (hP : IsSimplePath G₁ P) : IsSimplePath G₂ P :=
  ⟨hP.1, hP.2.1, fun i hi => hle (hP.2.2 i hi)⟩

private lemma nodup_getElem_inj {V : Type*} {P : List V} (hnd : P.Nodup)
    {i j : ℕ} (hi : i < P.length) (hj : j < P.length) (h : P[i]'hi = P[j]'hj) : i = j := by
  have := (List.nodup_iff_injective_getElem.mp hnd) (a₁ := ⟨i, hi⟩) (a₂ := ⟨j, hj⟩) h
  exact congrArg Fin.val this

private lemma deg_eq_card_neighborFinset_induce {V : Type*} [DecidableEq V]
    {G : SimpleGraph V} (H : FinSubgraph G) (v : V) (hv : v ∈ H.verts)
    [DecidableRel (H.adj.induce (H.verts : Set V)).Adj] :
    H.deg v = (H.adj.induce (H.verts : Set V)).degree ⟨v, hv⟩ := by
  classical
  unfold FinSubgraph.deg
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  refine Finset.card_bij (fun u hu => ⟨u, (Finset.mem_filter.mp hu).1⟩) ?_ ?_ ?_
  · intro u hu
    rw [Finset.mem_filter] at hu
    rw [SimpleGraph.mem_neighborFinset]
    exact hu.2
  · intro u₁ _ u₂ _ h
    exact congrArg Subtype.val h
  · rintro ⟨u, hu⟩ hmem
    rw [SimpleGraph.mem_neighborFinset] at hmem
    exact ⟨u, Finset.mem_filter.mpr ⟨hu, hmem⟩, rfl⟩

/-! ## Handshaking for subcubic trees and Proposition 6.4 (`LeafToLeafPaths`) -/

/-- In a finite subcubic tree with `p` leaves, `n_3 + 2 = p` (where `n_3` is the number of
degree-3 vertices) and if `|V| ≥ 2` then `p ≥ 2`. -/
private lemma subcubic_tree_leaves_and_deg3 {V : Type*} [DecidableEq V]
    {G : SimpleGraph V} (H : FinSubgraph G) (htree : (H.adj.induce (H.verts : Set V)).IsTree)
    (hsub : H.MaxDegAtMost 3) (hcard : 2 ≤ H.verts.card) :
    H.deg3Verts.card + 2 = H.leaves.card ∧ 2 ≤ H.leaves.card := by
  classical
  let T := H.adj.induce (H.verts : Set V)
  have hdeg_pos : ∀ v : H.verts, 1 ≤ T.degree v := by
    intro v
    have hne : ∃ w : H.verts, w ≠ v := by
      have : 1 < Fintype.card H.verts := by rw [Fintype.card_coe]; omega
      obtain ⟨w, hw⟩ := Fintype.exists_ne_of_one_lt_card this v
      exact ⟨w, hw⟩
    obtain ⟨w, hw⟩ := hne
    obtain ⟨p⟩ := htree.connected v w
    cases p with
    | nil => exact absurd rfl hw
    | cons hadj _ =>
      have : (T.neighborFinset v).Nonempty := ⟨_, (SimpleGraph.mem_neighborFinset T v _).mpr hadj⟩
      rw [← SimpleGraph.card_neighborFinset_eq_degree]
      exact Finset.card_pos.mpr this
  have hdeg_eq : ∀ v : H.verts, T.degree v = H.deg v.1 := fun ⟨v, hv⟩ =>
    (deg_eq_card_neighborFinset_induce H v hv).symm
  have hsum := T.sum_degrees_eq_twice_card_edges
  have hcard_edges : T.edgeFinset.card + 1 = Fintype.card H.verts := by
    have h := (SimpleGraph.isTree_iff_connected_and_card.mp htree).2
    rw [SimpleGraph.edgeFinset_card, ← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card]
    exact h
  let V1 := H.leaves
  let V2 := H.verts.filter (fun v => H.deg v = 2)
  let V3 := H.deg3Verts
  have hsum_V : ∑ v ∈ H.verts, H.deg v = 2 * T.edgeFinset.card := by
    rw [← hsum, ← Finset.sum_coe_sort H.verts (fun v => H.deg v)]
    exact Finset.sum_congr rfl fun v _ => (hdeg_eq v).symm
  have hpart : ∀ v ∈ H.verts, H.deg v = 1 ∨ H.deg v = 2 ∨ H.deg v = 3 := by
    intro v hv
    have h1 : 1 ≤ H.deg v := by rw [← hdeg_eq ⟨v, hv⟩]; exact hdeg_pos ⟨v, hv⟩
    have h3 : H.deg v ≤ 3 := hsub v hv
    omega
  have h12 : Disjoint V1 V2 := Finset.disjoint_filter.mpr fun _ _ h1 h2 => by omega
  have h13 : Disjoint V1 V3 := Finset.disjoint_filter.mpr fun _ _ h1 h3 => by omega
  have h23 : Disjoint V2 V3 := Finset.disjoint_filter.mpr fun _ _ h2 h3 => by omega
  have hunion : V1 ∪ V2 ∪ V3 = H.verts := by
    ext v; simp only [V1, V2, V3, FinSubgraph.leaves, FinSubgraph.deg3Verts,
      Finset.mem_union, Finset.mem_filter]
    constructor
    · rintro ((⟨hv, _⟩ | ⟨hv, _⟩) | ⟨hv, _⟩) <;> exact hv
    · intro hv; rcases hpart v hv with h | h | h
      · exact Or.inl (Or.inl ⟨hv, h⟩)
      · exact Or.inl (Or.inr ⟨hv, h⟩)
      · exact Or.inr ⟨hv, h⟩
  have hcount : H.verts.card = V1.card + V2.card + V3.card := by
    rw [← hunion, Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨h13, h23⟩),
      Finset.card_union_of_disjoint h12]
  have hsum_split : ∑ v ∈ H.verts, H.deg v = V1.card + 2 * V2.card + 3 * V3.card := by
    rw [← hunion, Finset.sum_union (Finset.disjoint_union_left.mpr ⟨h13, h23⟩),
      Finset.sum_union h12]
    have s1 : ∑ v ∈ V1, H.deg v = V1.card := by
      calc ∑ v ∈ V1, H.deg v = ∑ _v ∈ V1, 1 := Finset.sum_congr rfl fun v hv => (Finset.mem_filter.mp hv).2
        _ = V1.card := by simp
    have s2 : ∑ v ∈ V2, H.deg v = 2 * V2.card := by
      calc ∑ v ∈ V2, H.deg v = ∑ _v ∈ V2, 2 := Finset.sum_congr rfl fun v hv => (Finset.mem_filter.mp hv).2
        _ = 2 * V2.card := by simp [mul_comm]
    have s3 : ∑ v ∈ V3, H.deg v = 3 * V3.card := by
      calc ∑ v ∈ V3, H.deg v = ∑ _v ∈ V3, 3 := Finset.sum_congr rfl fun v hv => (Finset.mem_filter.mp hv).2
        _ = 3 * V3.card := by simp [mul_comm]
    rw [s1, s2, s3]
  have hfc : Fintype.card H.verts = H.verts.card := Fintype.card_coe H.verts
  dsimp only [V1, V3] at hcount hsum_split
  omega

/-- The counting step of GSW Theorem 6.3: every forest satisfying its
terminal conditions has a linkage of order `q`, or its leaves and degree-three
vertices together number fewer than `4q`. Maximality is not needed here. -/
public theorem flatGallaiForest_packing_or_cut {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) (𝒜 : Finset (Finset V)) (q : ℕ) (F : FinSubgraph G)
    (hacyclic : F.adj.IsAcyclic)
    (hdegree : ∀ v ∈ F.verts, 1 ≤ F.deg v ∧ F.deg v ≤ 3)
    (hleaf : ∀ v ∈ F.verts, F.deg v = 1 ↔ v ∈ unionFamily 𝒜)
    (hfamily : ∀ X ∈ 𝒜, (F.leaves ∩ X).card ≤ 1) :
    (∃ ℛ : Finset (List V), IsFamilyLinkage G 𝒜 ℛ ∧ ℛ.card = q) ∨
      (F.leaves ∪ F.deg3Verts).card < 4 * q := by
  classical
  have hF_valid := And.intro hacyclic (And.intro hdegree (And.intro hleaf hfamily))
  let Z₁ : Finset V := F.leaves
  let Z₃ : Finset V := F.deg3Verts
  let Z : Finset V := Z₁ ∪ Z₃
  let TF := F.adj.induce (F.verts : Set V)
  let _ : Fintype TF.ConnectedComponent := Fintype.ofFinite _
  let compVerts : TF.ConnectedComponent → Finset V :=
    fun c => F.verts.filter (fun v => ∃ hv : v ∈ F.verts, TF.connectedComponentMk ⟨v, hv⟩ = c)
  let compSub : TF.ConnectedComponent → FinSubgraph G := fun c => {
    verts := compVerts c
    adj := {
      Adj := fun x y => x ∈ compVerts c ∧ y ∈ compVerts c ∧ F.adj.Adj x y
      symm := ⟨fun _ _ ⟨hx, hy, h⟩ => ⟨hy, hx, h.symm⟩⟩
      loopless := ⟨fun _ ⟨_, _, h⟩ => h.ne rfl⟩
    }
    le := fun _ _ ⟨_, _, h⟩ => F.le h
    mem_of_adj := fun ⟨hx, _, _⟩ => hx
  }
  have hcomp_deg : ∀ c (v : V), v ∈ compVerts c → (compSub c).deg v = F.deg v := by
    intro c v hv
    obtain ⟨hvF, hv_eq⟩ := (Finset.mem_filter.mp hv).2
    unfold FinSubgraph.deg
    congr 1
    ext u
    simp only [Finset.mem_filter, compSub, compVerts]
    constructor
    · rintro ⟨⟨huF, _⟩, _, _, hvu⟩; exact ⟨huF, hvu⟩
    · rintro ⟨huF, hvu⟩
      have hreach : TF.Reachable ⟨v, hvF⟩ ⟨u, huF⟩ := SimpleGraph.Adj.reachable hvu
      have hceq : TF.connectedComponentMk ⟨u, huF⟩ = c := by
        rw [← hv_eq]; exact SimpleGraph.ConnectedComponent.eq.mpr hreach.symm
      exact ⟨⟨huF, huF, hceq⟩, ⟨hvF, hvF, hv_eq⟩, ⟨huF, huF, hceq⟩, hvu⟩
  have hcomp_tree : ∀ c : TF.ConnectedComponent,
      ((compSub c).adj.induce ((compSub c).verts : Set V)).IsTree := by
    intro c
    obtain ⟨⟨v₀, hv₀F⟩, hv₀c⟩ := c.exists_rep
    have hv₀_in : v₀ ∈ compVerts c := Finset.mem_filter.mpr ⟨hv₀F, hv₀F, hv₀c⟩
    refine ⟨{ preconnected := ?_, nonempty := ⟨⟨v₀, hv₀_in⟩⟩ }, ?_⟩
    · intro ⟨x, hx⟩ ⟨y, hy⟩
      obtain ⟨hxF, hxc⟩ := (Finset.mem_filter.mp hx).2
      obtain ⟨hyF, hyc⟩ := (Finset.mem_filter.mp hy).2
      have hreach : TF.Reachable ⟨x, hxF⟩ ⟨y, hyF⟩ :=
        SimpleGraph.ConnectedComponent.exact (hxc.trans hyc.symm)
      obtain ⟨w⟩ := hreach
      have hlift : ∀ {a b : F.verts} (p : TF.Walk a b) (hac : TF.connectedComponentMk a = c),
          ((compSub c).adj.induce ((compSub c).verts : Set V)).Reachable
            ⟨a.1, Finset.mem_filter.mpr ⟨a.2, a.2, hac⟩⟩
            ⟨b.1, Finset.mem_filter.mpr ⟨b.2, b.2, by
              rw [← hac]
              exact SimpleGraph.ConnectedComponent.eq.mpr p.reachable.symm⟩⟩ := by
        intro a b p
        induction p with
        | nil => intro _; exact SimpleGraph.Reachable.refl _
        | @cons a₁ a₂ a₃ hadj rest ih =>
          intro ha₁c
          have ha₂c : TF.connectedComponentMk a₂ = c := by
            rw [← ha₁c]; exact SimpleGraph.ConnectedComponent.eq.mpr hadj.reachable.symm
          have hstep : ((compSub c).adj.induce ((compSub c).verts : Set V)).Adj
              ⟨a₁.1, Finset.mem_filter.mpr ⟨a₁.2, a₁.2, ha₁c⟩⟩
              ⟨a₂.1, Finset.mem_filter.mpr ⟨a₂.2, a₂.2, ha₂c⟩⟩ :=
            ⟨Finset.mem_filter.mpr ⟨a₁.2, a₁.2, ha₁c⟩,
             Finset.mem_filter.mpr ⟨a₂.2, a₂.2, ha₂c⟩, hadj⟩
          exact hstep.reachable.trans (ih ha₂c)
      exact hlift w hxc
    · intro v p hp
      let emb : ((compSub c).adj.induce ((compSub c).verts : Set V)) →g F.adj := {
        toFun := Subtype.val
        map_rel' := fun ⟨_, _, h⟩ => h
      }
      exact hF_valid.1 (p.map emb) (hp.map Subtype.val_injective)
  have hcomp_card2 : ∀ c : TF.ConnectedComponent, 2 ≤ (compVerts c).card := by
    intro c
    obtain ⟨⟨v, hvF⟩, hvc⟩ := c.exists_rep
    have hv_in : v ∈ compVerts c := Finset.mem_filter.mpr ⟨hvF, hvF, hvc⟩
    have hdeg1 : 1 ≤ (compSub c).deg v := by rw [hcomp_deg c v hv_in]; exact (hF_valid.2.1 v hvF).1
    have hpos : 0 < ((compSub c).verts.filter ((compSub c).adj.Adj v)).card := by
      unfold FinSubgraph.deg at hdeg1; convert Nat.lt_of_lt_of_le Nat.zero_lt_one hdeg1
    obtain ⟨u, hu⟩ := Finset.card_pos.mp hpos
    rcases Finset.mem_filter.mp hu with ⟨hu_in, hvu⟩
    have hne : u ≠ v := hvu.ne.symm
    have hsub2 : ({u, v} : Finset V) ⊆ compVerts c := by
      intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl <;> assumption
    have hc2 : ({u, v} : Finset V).card = 2 := by
      rw [Finset.card_insert_of_notMem (by simp [hne]), Finset.card_singleton]
    exact hc2 ▸ Finset.card_le_card hsub2
  have hcomp_sub : ∀ c : TF.ConnectedComponent, (compSub c).MaxDegAtMost 3 := fun c v hv => by
    rw [hcomp_deg c v hv]; exact (hF_valid.2.1 v (Finset.mem_filter.mp hv).1).2
  have hex_comp : ∀ c : TF.ConnectedComponent,
      ∃ ℛc : Finset (List V),
        (∀ P ∈ ℛc, IsSimplePath (compSub c).adj P ∧ 2 ≤ P.length ∧
          (∀ x ∈ P, x ∈ compVerts c) ∧
          (∃ u ∈ Z₁, P.head? = some u) ∧ (∃ v ∈ Z₁, P.getLast? = some v)) ∧
        PairwiseDisjointPaths ℛc ∧
        (compVerts c ∩ Z₁).card / 2 ≤ ℛc.card := by
    intro c
    obtain ⟨ℛc, hP, hD, hC⟩ := leaf_to_leaf_paths (compSub c) (hcomp_tree c) (hcomp_sub c) (hcomp_card2 c)
    have hL_eq : (compSub c).leaves = compVerts c ∩ Z₁ := by
      ext v; simp only [FinSubgraph.leaves, Finset.mem_filter, Finset.mem_inter, Z₁, compSub]
      constructor
      · rintro ⟨hv, hd⟩
        rw [hcomp_deg c v hv] at hd
        exact ⟨hv, (Finset.mem_filter.mp hv).1, hd⟩
      · rintro ⟨hv, _, hd⟩
        exact ⟨hv, by rw [hcomp_deg c v hv]; exact hd⟩
    refine ⟨ℛc, ?_, hD, by rwa [← hL_eq]⟩
    intro P hPm
    obtain ⟨hs, hlen, hmem, ⟨u, hu, huh⟩, ⟨v, hv, hvl⟩⟩ := hP P hPm
    rw [hL_eq] at hu hv
    exact ⟨hs, hlen, hmem, ⟨u, (Finset.mem_inter.mp hu).2, huh⟩, ⟨v, (Finset.mem_inter.mp hv).2, hvl⟩⟩
  choose ℛc hℛc_prop hℛc_disj hℛc_card using hex_comp
  let ℛ : Finset (List V) := Finset.univ.biUnion ℛc
  have hcomp_disj : ∀ c₁ c₂ : TF.ConnectedComponent, c₁ ≠ c₂ →
      Disjoint (compVerts c₁) (compVerts c₂) := by
    intro c₁ c₂ hne
    rw [Finset.disjoint_left]
    intro v hv₁ hv₂
    obtain ⟨hvF, h1⟩ := (Finset.mem_filter.mp hv₁).2
    obtain ⟨_, h2⟩ := (Finset.mem_filter.mp hv₂).2
    exact hne (h1.symm.trans h2)
  have hℛc_disj_sets : Set.PairwiseDisjoint (Finset.univ : Finset TF.ConnectedComponent) ℛc := by
    intro c₁ _ c₂ _ hne
    change Disjoint (ℛc c₁) (ℛc c₂)
    rw [Finset.disjoint_left]
    intro P hP1 hP2
    obtain ⟨hPs, _, hmem1, _⟩ := hℛc_prop c₁ P hP1
    obtain ⟨_, _, hmem2, _⟩ := hℛc_prop c₂ P hP2
    cases P with
    | nil => exact hPs.1 rfl
    | cons x _ =>
      exact Finset.disjoint_left.mp (hcomp_disj c₁ c₂ hne)
        (hmem1 x List.mem_cons_self) (hmem2 x List.mem_cons_self)
  have hℛ_link : IsFamilyLinkage G 𝒜 ℛ := by
    refine ⟨?_, ?_, ?_⟩
    · intro P hPm
      rcases Finset.mem_biUnion.mp hPm with ⟨c, _, hPc⟩
      obtain ⟨hPs, hlen, hmem, ⟨u, huZ₁, huh⟩, ⟨v, hvZ₁, hvl⟩⟩ := hℛc_prop c P hPc
      have hPsG : IsSimplePath G P := isSimplePath_mono (compSub c).le hPs
      have huF : u ∈ F.verts := (Finset.mem_filter.mp huZ₁).1
      have hvF : v ∈ F.verts := (Finset.mem_filter.mp hvZ₁).1
      have huA : u ∈ unionFamily 𝒜 := (hF_valid.2.2.1 u huF).mp (Finset.mem_filter.mp huZ₁).2
      have hvA : v ∈ unionFamily 𝒜 := (hF_valid.2.2.1 v hvF).mp (Finset.mem_filter.mp hvZ₁).2
      have huv : u ≠ v := head?_ne_getLast?_of_nodup hPs.2.1 hlen huh hvl
      refine ⟨hPsG, hlen, u, v, huh, hvl, huA, hvA, ?_, ?_⟩
      · -- Every internal vertex of `P` has degree `≥ 2` in `F`, hence `∉ unionFamily 𝒜`.
        intro x hx hxA
        rw [mem_pathInner_iff hPs.2.1 huh hvl] at hx
        rcases hx with ⟨hxP, hxu, hxv⟩
        have hxF : x ∈ F.verts := (Finset.mem_filter.mp (hmem x hxP)).1
        have hx_deg1 : F.deg x = 1 := (hF_valid.2.2.1 x hxF).mpr hxA
        rcases List.mem_iff_getElem.mp hxP with ⟨i, hi, rfl⟩
        have hi0 : 0 < i := by
          by_contra h0
          have hi0' : i = 0 := by omega
          subst hi0'
          have : P.head? = some (P[0]'hi) := by rw [List.head?_eq_getElem?]; simp [hi]
          exact hxu (Option.some.inj (this.symm.trans huh))
        have hi1 : i + 1 < P.length := by
          by_contra h1
          have hi1' : i = P.length - 1 := by omega
          have : P.getLast? = some (P[i]'hi) := by
            rw [List.getLast?_eq_getLast_of_ne_nil hPs.1, List.getLast_eq_getElem]
            congr 2
            exact hi1'.symm
          exact hxv (Option.some.inj (this.symm.trans hvl))
        have hadj1 : F.adj.Adj P[i] (P[i - 1]'(by omega)) :=
          ((hPs.2.2 (i - 1) (by omega)).2.2).symm |> fun h => by
            have heq : i - 1 + 1 = i := by omega
            simpa [heq] using h
        have hadj2 : F.adj.Adj P[i] (P[i + 1]'hi1) := (hPs.2.2 i hi1).2.2
        have hne_nb : P[i - 1]'(by omega) ≠ P[i + 1]'hi1 := fun heq => by
          have := nodup_getElem_inj hPs.2.1 (by omega) hi1 heq
          omega
        have h2_le : 2 ≤ F.deg (P[i]'hi) := by
          unfold FinSubgraph.deg
          have hsub2 : ({P[i - 1]'(by omega), P[i + 1]'hi1} : Finset V) ⊆
              F.verts.filter (F.adj.Adj (P[i]'hi)) := by
            intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
            rcases hz with rfl | rfl
            · exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp (hmem _ (List.getElem_mem _))).1, hadj1⟩
            · exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp (hmem _ (List.getElem_mem _))).1, hadj2⟩
          have hc2 : ({P[i - 1]'(by omega), P[i + 1]'hi1} : Finset V).card = 2 := by
            rw [Finset.card_insert_of_notMem (by simp [hne_nb]), Finset.card_singleton]
          exact hc2 ▸ Finset.card_le_card hsub2
        omega
      · intro X hX ⟨huX, hvX⟩
        have hsub2 : ({u, v} : Finset V) ⊆ Z₁ ∩ X := by
          intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
          rcases hz with rfl | rfl
          · exact Finset.mem_inter.mpr ⟨huZ₁, huX⟩
          · exact Finset.mem_inter.mpr ⟨hvZ₁, hvX⟩
        have hc2 : ({u, v} : Finset V).card = 2 := by
          rw [Finset.card_insert_of_notMem (by simp [huv]), Finset.card_singleton]
        have hle1 : (Z₁ ∩ X).card ≤ 1 := hF_valid.2.2.2 X hX
        have := Finset.card_le_card hsub2
        omega
    · intro P hP Q hQ hne x hxP hxQ
      rcases Finset.mem_biUnion.mp hP with ⟨c₁, _, hP1⟩
      rcases Finset.mem_biUnion.mp hQ with ⟨c₂, _, hQ2⟩
      by_cases hc : c₁ = c₂
      · subst hc; exact hℛc_disj c₁ P hP1 Q hQ2 hne x hxP hxQ
      · exact Finset.disjoint_left.mp (hcomp_disj c₁ c₂ hc)
          ((hℛc_prop c₁ P hP1).2.2.1 x hxP) ((hℛc_prop c₂ Q hQ2).2.2.1 x hxQ)
    · intro X hX P hP Q hQ hne u hu v hv ⟨huX, hvX⟩
      rcases Finset.mem_biUnion.mp hP with ⟨c₁, _, hP1⟩
      rcases Finset.mem_biUnion.mp hQ with ⟨c₂, _, hQ2⟩
      have huZ₁ : u ∈ Z₁ := by
        obtain ⟨_, _, _, ⟨u₁, hu₁, hh⟩, ⟨v₁, hv₁, hl⟩⟩ := hℛc_prop c₁ P hP1
        rcases hu with h | h
        · rw [hh] at h; exact (Option.some.inj h) ▸ hu₁
        · rw [hl] at h; exact (Option.some.inj h) ▸ hv₁
      have hvZ₁ : v ∈ Z₁ := by
        obtain ⟨_, _, _, ⟨u₂, hu₂, hh⟩, ⟨v₂, hv₂, hl⟩⟩ := hℛc_prop c₂ Q hQ2
        rcases hv with h | h
        · rw [hh] at h; exact (Option.some.inj h) ▸ hu₂
        · rw [hl] at h; exact (Option.some.inj h) ▸ hv₂
      have huP : u ∈ P := by rcases hu with h | h; exact mem_of_head? h; exact mem_of_getLast? h
      have hvQ : v ∈ Q := by rcases hv with h | h; exact mem_of_head? h; exact mem_of_getLast? h
      have huv : u ≠ v := by
        intro h; subst h
        by_cases hc : c₁ = c₂
        · subst hc; exact hℛc_disj c₁ P hP1 Q hQ2 hne u huP hvQ
        · exact Finset.disjoint_left.mp (hcomp_disj c₁ c₂ hc)
            ((hℛc_prop c₁ P hP1).2.2.1 u huP) ((hℛc_prop c₂ Q hQ2).2.2.1 u hvQ)
      have hsub2 : ({u, v} : Finset V) ⊆ Z₁ ∩ X := by
        intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl <;> exact Finset.mem_inter.mpr ⟨by assumption, by assumption⟩
      have hc2 : ({u, v} : Finset V).card = 2 := by
        rw [Finset.card_insert_of_notMem (by simp [huv]), Finset.card_singleton]
      have hle1 : (Z₁ ∩ X).card ≤ 1 := hF_valid.2.2.2 X hX
      have := Finset.card_le_card hsub2
      omega
  by_cases hq_le : q ≤ ℛ.card
  · left
    obtain ⟨ℛ', hℛ'_sub, hℛ'_card⟩ := Finset.exists_subset_card_eq hq_le
    refine ⟨ℛ', ⟨fun P hP => hℛ_link.1 P (hℛ'_sub hP),
      fun P hP Q hQ => hℛ_link.2.1 P (hℛ'_sub hP) Q (hℛ'_sub hQ),
      fun X hX P hP Q hQ => hℛ_link.2.2 X hX P (hℛ'_sub hP) Q (hℛ'_sub hQ)⟩, hℛ'_card⟩
  right
  change Z.card < 4 * q
  have hZ_part : ∀ v ∈ Z, ∃ c : TF.ConnectedComponent, v ∈ compVerts c := by
    intro v hv
    have hvF : v ∈ F.verts := by
      rcases Finset.mem_union.mp hv with h | h <;> exact (Finset.mem_filter.mp h).1
    exact ⟨TF.connectedComponentMk ⟨v, hvF⟩, Finset.mem_filter.mpr ⟨hvF, hvF, rfl⟩⟩
  have hZ_eq : Z = Finset.univ.biUnion (fun c => compVerts c ∩ Z) := by
    ext v
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_inter]
    constructor
    · intro hv; obtain ⟨c, hc⟩ := hZ_part v hv; exact ⟨c, hc, hv⟩
    · rintro ⟨_, _, hv⟩; exact hv
  have hZ_disj : Set.PairwiseDisjoint (Finset.univ : Finset TF.ConnectedComponent)
      (fun c => compVerts c ∩ Z) := fun c₁ _ c₂ _ hne =>
    (hcomp_disj c₁ c₂ hne).mono Finset.inter_subset_left Finset.inter_subset_left
  have hZ_card : Z.card = ∑ c : TF.ConnectedComponent, (compVerts c ∩ Z).card := by
    conv_lhs => rw [hZ_eq]
    exact Finset.card_biUnion hZ_disj
  have hcomp_Z_le : ∀ c : TF.ConnectedComponent, (compVerts c ∩ Z).card ≤ 4 * (ℛc c).card := by
    intro c
    have ⟨h3_eq, h1_ge2⟩ := subcubic_tree_leaves_and_deg3 (compSub c) (hcomp_tree c)
      (hcomp_sub c) (hcomp_card2 c)
    have hL1 : (compSub c).leaves = compVerts c ∩ Z₁ := by
      ext v; simp only [FinSubgraph.leaves, Finset.mem_filter, Finset.mem_inter, Z₁, compSub]
      constructor
      · rintro ⟨hv, hd⟩; rw [hcomp_deg c v hv] at hd; exact ⟨hv, (Finset.mem_filter.mp hv).1, hd⟩
      · rintro ⟨hv, _, hd⟩; exact ⟨hv, by rw [hcomp_deg c v hv]; exact hd⟩
    have hL3 : (compSub c).deg3Verts = compVerts c ∩ Z₃ := by
      ext v; simp only [FinSubgraph.deg3Verts, Finset.mem_filter, Finset.mem_inter, Z₃, compSub]
      constructor
      · rintro ⟨hv, hd⟩; rw [hcomp_deg c v hv] at hd; exact ⟨hv, (Finset.mem_filter.mp hv).1, hd⟩
      · rintro ⟨hv, _, hd⟩; exact ⟨hv, by rw [hcomp_deg c v hv]; exact hd⟩
    rw [hL1] at h3_eq h1_ge2
    rw [hL3] at h3_eq
    have hdisj13 : Disjoint (compVerts c ∩ Z₁) (compVerts c ∩ Z₃) := by
      rw [Finset.disjoint_left]
      intro v h1 h3
      have d1 := (Finset.mem_filter.mp (Finset.mem_inter.mp h1).2).2
      have d3 := (Finset.mem_filter.mp (Finset.mem_inter.mp h3).2).2
      omega
    have hunion13 : compVerts c ∩ Z = (compVerts c ∩ Z₁) ∪ (compVerts c ∩ Z₃) := by
      ext v; simp [Z, Finset.mem_inter, Finset.mem_union, and_or_left]
    rw [hunion13, Finset.card_union_of_disjoint hdisj13]
    have hrc := hℛc_card c
    omega
  have hℛ_card : ℛ.card = ∑ c : TF.ConnectedComponent, (ℛc c).card :=
    Finset.card_biUnion hℛc_disj_sets
  have hsum_le : Z.card ≤ 4 * ℛ.card := by
    rw [hZ_card, hℛ_card, Finset.mul_sum]
    exact Finset.sum_le_sum fun c _ => hcomp_Z_le c
  omega

/-- Without a linkage of order `q`, every valid Gallai forest has fewer than
`4q` leaves. This bound is independent of its number of degree-two vertices. -/
public theorem flatGallaiForest_leaves_lt {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) (𝒜 : Finset (Finset V)) (q : ℕ) (F : FinSubgraph G)
    (hacyclic : F.adj.IsAcyclic)
    (hdegree : ∀ v ∈ F.verts, 1 ≤ F.deg v ∧ F.deg v ≤ 3)
    (hleaf : ∀ v ∈ F.verts, F.deg v = 1 ↔ v ∈ unionFamily 𝒜)
    (hfamily : ∀ X ∈ 𝒜, (F.leaves ∩ X).card ≤ 1)
    (hno : ¬ ∃ ℛ : Finset (List V), IsFamilyLinkage G 𝒜 ℛ ∧ ℛ.card = q) :
    F.leaves.card < 4 * q := by
  classical
  have hcut := (flatGallaiForest_packing_or_cut G 𝒜 q F hacyclic hdegree hleaf hfamily).resolve_left hno
  exact lt_of_le_of_lt (Finset.card_le_card Finset.subset_union_left) hcut

end MinorDecomp.Wall
