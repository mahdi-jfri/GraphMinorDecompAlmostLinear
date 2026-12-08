module

public import MinorDecomp.Lean.UnbrLeanMergeEquiv
import MinorDecomp.Wram.FastArithHook

/-!
# Korhonen's Lemma 15.8, with the merged decomposition described

`TreeDecomp.isLean_mergeBigStar_struct` proves Lemma 15.8 (`lem:mergeintolean`): replacing each leaf
`x` of a big-star-`k`-lean decomposition by a `k`-lean decomposition `Dx` of
`G ◁ (bag(x), (V(G) \ bag(x)) ∪ adh(x))`, attached to the root at a node `rx` whose bag holds the
adhesion, gives a `k`-lean tree decomposition of `G`. The program of Main Lemma 4.9 builds such a
decomposition, so it needs to know that the decomposition it builds is lean.

So the conclusion also says how the merged decomposition `D'` looks: a bijection `g` from `MergeIdx`
(the root, or a leaf `x` with a node of `Dx`) to the nodes of `D'` that maps the bags to `mergeBag`
and the tree edges to `mergeAdj`. With `TreeDecomp.isLean_of_equiv`, every decomposition with this
shape is then lean, whatever the order of its nodes (`TreeDecomp.isLean_of_mergeShape`).

The helper `mgTD` builds a tree decomposition from a tree on `Fin k` and bags.
-/

@[expose] public section

namespace MinorDecomp

/-- The nodes of the merged decomposition: the root (`none`), or a leaf `x` with a node of `Dx`. -/
abbrev MergeIdx (D : TreeDecomp) (t : Fin D.k) (Dx : {x : Fin D.k // x ≠ t} → TreeDecomp) :=
  Option (Σ x : {x : Fin D.k // x ≠ t}, Fin (Dx x).k)

/-- The bags of the merged decomposition: the root bag, and the bags of `Dx` mapped by `φx`. -/
def mergeBag (D : TreeDecomp) (t : Fin D.k) (Dx : {x : Fin D.k // x ≠ t} → TreeDecomp)
    (φx : {x : Fin D.k // x ≠ t} → ℕ → ℕ) : MergeIdx D t Dx → Finset ℕ
  | none => D.bag t
  | some ⟨x, u⟩ => ((Dx x).bag u).image (φx x)

/-- The tree edges of the merged decomposition: the root is joined to `rx` for each leaf `x`, and
the nodes of one `Dx` are joined as in `Dx`. -/
def mergeAdj (D : TreeDecomp) (t : Fin D.k) (Dx : {x : Fin D.k // x ≠ t} → TreeDecomp)
    (rx : ∀ x : {x : Fin D.k // x ≠ t}, Fin (Dx x).k) : MergeIdx D t Dx → MergeIdx D t Dx → Prop
  | none, some ⟨x, u⟩ => u = rx x
  | some ⟨x, u⟩, none => u = rx x
  | some ⟨x₁, u₁⟩, some ⟨x₂, u₂⟩ => ∃ h : x₁ = x₂, (Dx x₂).tree.Adj (h ▸ u₁) u₂
  | none, none => False

private noncomputable def mgTD (k : ℕ) (T : SimpleGraph (Fin k)) (B : Fin k → Finset ℕ) : TreeDecomp := by
  classical
  exact
    { bags := (List.finRange k).map fun t => (B t).toList
      treeEdges := (List.finRange k).flatMap fun s =>
        (List.finRange k).filterMap fun t =>
          if s.1 < t.1 ∧ T.Adj s t then some (s.1, t.1) else none }

private lemma mgTD_k (k : ℕ) (T : SimpleGraph (Fin k)) (B : Fin k → Finset ℕ) :
    (mgTD k T B).k = k := by simp [mgTD, TreeDecomp.k]

private lemma mgTD_bag (k : ℕ) (T : SimpleGraph (Fin k)) (B : Fin k → Finset ℕ) (t : Fin k) :
    (mgTD k T B).bag t.1 = B t := by
  classical
  simp only [mgTD, TreeDecomp.bag]
  have hlt : t.1 < ((List.finRange k).map fun s => (B s).toList).length := by simp [t.2]
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt, Option.getD_some,
    List.getElem_map, List.getElem_finRange]
  ext v; simp

private lemma mem_mgTD_treeEdges {k : ℕ} {T : SimpleGraph (Fin k)} {B : Fin k → Finset ℕ}
    {e : ℕ × ℕ} :
    e ∈ (mgTD k T B).treeEdges ↔
      ∃ s t : Fin k, s.1 < t.1 ∧ T.Adj s t ∧ e = (s.1, t.1) := by
  classical
  simp only [mgTD, List.mem_flatMap, List.mem_filterMap, List.mem_finRange, true_and]
  constructor
  · rintro ⟨s, t, h⟩; split_ifs at h with hc; injection h with heq; exact ⟨s, t, hc.1, hc.2, heq.symm⟩
  · rintro ⟨s, t, hlt, hadj, rfl⟩; exact ⟨s, t, by simp [hlt, hadj]⟩

private lemma mgTD_tree_adj {k : ℕ} {T : SimpleGraph (Fin k)} {B : Fin k → Finset ℕ}
    (s t : Fin (mgTD k T B).k) :
    (mgTD k T B).tree.Adj s t ↔
      T.Adj ⟨s.1, Nat.lt_of_lt_of_eq s.2 (mgTD_k k T B)⟩
            ⟨t.1, Nat.lt_of_lt_of_eq t.2 (mgTD_k k T B)⟩ := by
  simp only [TreeDecomp.tree, mem_mgTD_treeEdges, Joins]
  constructor
  · rintro ⟨_, e, ⟨a, b, _, hadj, rfl⟩, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩
    · have ha : a = ⟨s.1, Nat.lt_of_lt_of_eq s.2 (mgTD_k k T B)⟩ := Fin.ext h1
      have hb : b = ⟨t.1, Nat.lt_of_lt_of_eq t.2 (mgTD_k k T B)⟩ := Fin.ext h2
      rwa [← ha, ← hb]
    · have ha : a = ⟨t.1, Nat.lt_of_lt_of_eq t.2 (mgTD_k k T B)⟩ := Fin.ext h1
      have hb : b = ⟨s.1, Nat.lt_of_lt_of_eq s.2 (mgTD_k k T B)⟩ := Fin.ext h2
      exact (ha ▸ hb ▸ hadj).symm
  · intro hadj
    have hne : s ≠ t := fun h => T.ne_of_adj hadj (Fin.ext (by rw [h]))
    refine ⟨hne, ?_⟩
    have hne_val : s.1 ≠ t.1 := fun h => hne (Fin.ext h)
    rcases lt_or_gt_of_ne hne_val with hlt | hgt
    · exact ⟨(s.1, t.1), ⟨⟨s.1, Nat.lt_of_lt_of_eq s.2 (mgTD_k k T B)⟩,
        ⟨t.1, Nat.lt_of_lt_of_eq t.2 (mgTD_k k T B)⟩, hlt, hadj, rfl⟩, Or.inl ⟨rfl, rfl⟩⟩
    · exact ⟨(t.1, s.1), ⟨⟨t.1, Nat.lt_of_lt_of_eq t.2 (mgTD_k k T B)⟩,
        ⟨s.1, Nat.lt_of_lt_of_eq s.2 (mgTD_k k T B)⟩, hgt, hadj.symm, rfl⟩, Or.inr ⟨rfl, rfl⟩⟩

private def mgTD_treeIso (k : ℕ) (T : SimpleGraph (Fin k)) (B : Fin k → Finset ℕ) :
    (mgTD k T B).tree ≃g T where
  toFun t := ⟨t.1, Nat.lt_of_lt_of_eq t.2 (mgTD_k k T B)⟩
  invFun t := ⟨t.1, Nat.lt_of_lt_of_eq t.2 (mgTD_k k T B).symm⟩
  left_inv t := by ext; rfl
  right_inv t := by ext; rfl
  map_rel_iff' := fun {s t} => (mgTD_tree_adj s t).symm

private lemma mg_connected_of_iso {V₁ V₂ : Type*} {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂}
    (e : G₁ ≃g G₂) (h : G₁.Connected) : G₂.Connected := by
  have : Nonempty V₂ := ⟨e h.nonempty.some⟩
  refine ⟨fun a b => ?_⟩
  obtain ⟨p⟩ := h (e.symm a) (e.symm b)
  exact ⟨(p.map e.toHom).copy (e.apply_symm_apply a) (e.apply_symm_apply b)⟩

private lemma mgTD_isTreeDecomposition {G : Graph} {k : ℕ} {T : SimpleGraph (Fin k)}
    {B : Fin k → Finset ℕ}
    (hT : T.IsTree) (h0 : G.n = 0 → k = 1)
    (hsub : ∀ t, B t ⊆ Finset.range G.n)
    (hcov : ∀ v < G.n, ∃ t, v ∈ B t)
    (hedge : ∀ e ∈ G.edges, ∃ t, e.1 ∈ B t ∧ e.2 ∈ B t)
    (hconn : ∀ v < G.n, (T.induce {t : Fin k | v ∈ B t}).Connected) :
    (mgTD k T B).IsTreeDecomposition G := by
  classical
  let hiso := mgTD_treeIso k T B
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro e he
    obtain ⟨s, t, hlt, _, rfl⟩ := mem_mgTD_treeEdges.mp he
    rw [mgTD_k]; exact ⟨s.2, t.2, Nat.ne_of_lt hlt⟩
  · simp only [mgTD, List.map_flatMap]
    refine List.nodup_flatMap.mpr ⟨fun s _ => ?_, ?_⟩
    · have hsubl : ∀ l : List (Fin k), ((l.filterMap fun t =>
          if s.1 < t.1 ∧ T.Adj s t then some (s.1, t.1) else none).map fun e => s(e.1, e.2)) =
        ((l.filter fun t => s.1 < t.1 ∧ T.Adj s t).map fun t => s(s.1, t.1)) := by
        intro l
        induction l with
        | nil => simp
        | cons a l ih =>
          simp only [List.filterMap_cons, List.filter_cons]
          by_cases hc : s.1 < a.1 ∧ T.Adj s a
          · rw [ite_eq_left hc, decide_eq_true hc]; simp only [↓reduceIte, List.map_cons, ih]
          · rw [ite_eq_right hc, decide_eq_false hc]; simp only [Bool.false_eq_true, ↓reduceIte, ih]
      rw [hsubl (List.finRange k)]
      refine ((List.nodup_finRange k).filter _).map_on ?_
      intro a ha b hb heq
      simp only [List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq] at ha hb
      rcases Sym2.eq_iff.mp heq with ⟨_, h⟩ | ⟨h, _⟩
      · exact Fin.ext h
      · omega
    · refine (List.nodup_finRange k).imp_of_mem ?_
      intro a _ b _ hne
      change List.Disjoint _ _
      rw [List.disjoint_left]
      intro e hea heb
      simp only [List.mem_map, List.mem_filterMap, List.mem_finRange, true_and] at hea heb
      obtain ⟨e₁, ⟨t₁, ht₁⟩, rfl⟩ := hea
      obtain ⟨e₂, ⟨t₂, ht₂⟩, heq⟩ := heb
      split_ifs at ht₁ with hc₁
      split_ifs at ht₂ with hc₂
      injection ht₁ with he₁; injection ht₂ with he₂; subst he₁; subst he₂
      rcases Sym2.eq_iff.mp heq with ⟨h1, _⟩ | ⟨h1, h2⟩
      · exact hne (Fin.ext h1.symm)
      · omega
  · rw [SimpleGraph.isTree_iff_connected_and_card]
    refine ⟨mg_connected_of_iso hiso.symm hT.connected, ?_⟩
    have hcard := (SimpleGraph.isTree_iff_connected_and_card.mp hT).2
    have hV : Nat.card (Fin (mgTD k T B).k) = Nat.card (Fin k) := by rw [mgTD_k]
    have hE : Nat.card (mgTD k T B).tree.edgeSet = Nat.card T.edgeSet :=
      Nat.card_congr ⟨fun e => ⟨Sym2.map hiso e.1, by
          rcases e with ⟨e, he⟩; induction e using Sym2.ind with | _ x y => exact hiso.map_rel_iff.mpr he⟩,
        fun e => ⟨Sym2.map hiso.symm e.1, by
          rcases e with ⟨e, he⟩; induction e using Sym2.ind with | _ x y => exact hiso.symm.map_rel_iff.mpr he⟩,
        fun ⟨e, _⟩ => Subtype.ext (by induction e using Sym2.ind with | _ x y => simp),
        fun ⟨e, _⟩ => Subtype.ext (by induction e using Sym2.ind with | _ x y => simp)⟩
    rw [hV, hE]; exact hcard
  · intro hn; rw [mgTD_k]; exact h0 hn
  · intro t v hv
    let t' : Fin k := ⟨t.1, Nat.lt_of_lt_of_eq t.2 (mgTD_k k T B)⟩
    rw [mgTD_bag k T B t'] at hv
    exact Finset.mem_range.mp (hsub t' hv)
  · intro v hv
    obtain ⟨t, ht⟩ := hcov v hv
    exact ⟨⟨t.1, Nat.lt_of_lt_of_eq t.2 (mgTD_k k T B).symm⟩, by rw [mgTD_bag k T B t]; exact ht⟩
  · intro e he
    obtain ⟨t, h1, h2⟩ := hedge e he
    exact ⟨⟨t.1, Nat.lt_of_lt_of_eq t.2 (mgTD_k k T B).symm⟩,
      by rw [mgTD_bag k T B t]; exact h1, by rw [mgTD_bag k T B t]; exact h2⟩
  · intro v hv
    let isoV : T.induce {t : Fin k | v ∈ B t} ≃g (mgTD k T B).tree.induce {t : Fin (mgTD k T B).k | v ∈ (mgTD k T B).bag t.1} :=
      { toFun := fun t => ⟨hiso.symm t.1, by
          have h1 : (hiso.symm t.1).1 = t.1.1 := rfl
          change v ∈ (mgTD k T B).bag (hiso.symm t.1).1
          rw [h1, mgTD_bag k T B t.1]; exact t.2⟩
        invFun := fun t => ⟨hiso t.1, by
          have h : v ∈ (mgTD k T B).bag t.1.1 := t.2
          have ht_eq : t.1.1 = (hiso t.1).1 := rfl
          rw [ht_eq, mgTD_bag k T B (hiso t.1)] at h; exact h⟩
        left_inv := fun t => Subtype.ext (by ext; rfl)
        right_inv := fun t => Subtype.ext (by ext; rfl)
        map_rel_iff' := fun {a b} => by
          change (mgTD k T B).tree.Adj (hiso.symm a.1) (hiso.symm b.1) ↔ T.Adj a.1 b.1
          exact hiso.symm.map_rel_iff }
    exact mg_connected_of_iso isoV (hconn v hv)

/-- **Korhonen, Lemma 15.8 (`lem:mergeintolean`):**
> Let `s ≥ k ≥ 1` be integers, `G` an `(s, k)`-unbreakable graph with `|V(G)| ≥ (2s)^{k+2}`, and
> `D` a big-star-`k`-lean tree decomposition of `G` with root `t`. For each non-root leaf `x` of
> `D`, let `Gx` be `G ◁ (bag(x), (V(G) \ bag(x)) ∪ (bag(x) ∩ bag(t)))` (via vertex bijection `φx`),
> and let `Dx` be a `k`-lean tree decomposition of `Gx` with a node `rx` whose mapped bag contains
> `bag(x) ∩ bag(t)`. Then replacing each leaf `x` by `Dx` attached to `t` at `rx` yields a `k`-lean
> tree decomposition of `G`. -/
theorem TreeDecomp.isLean_mergeBigStar_struct {G : Graph} {s k : ℕ} {D : TreeDecomp}
    {t : Fin D.k}
    (hs : k ≤ s) (hk : 1 ≤ k) (hunbr : G.IsUnbreakable s k)
    (hbig : (2 * s) ^ (k + 2) ≤ G.n)
    (hstar : D.IsBigStarLean G s k t)
    (Gx : {x : Fin D.k // x ≠ t} → Graph)
    (φx : {x : Fin D.k // x ≠ t} → ℕ → ℕ)
    (hGx : ∀ x : {x : Fin D.k // x ≠ t},
      G.IsCliqueCutGraph (D.bag x.1) ((Finset.range G.n \ D.bag x.1) ∪ (D.bag x.1 ∩ D.bag t)) (Gx x) (φx x))
    (Dx : {x : Fin D.k // x ≠ t} → TreeDecomp)
    (hDx : ∀ x : {x : Fin D.k // x ≠ t}, (Dx x).IsLean (Gx x) k)
    (rx : ∀ x : {x : Fin D.k // x ≠ t}, Fin (Dx x).k)
    (hrx : ∀ x : {x : Fin D.k // x ≠ t}, D.bag x.1 ∩ D.bag t ⊆ ((Dx x).bag (rx x)).image (φx x)) :
    ∃ D' : TreeDecomp, (∃ g : MergeIdx D t Dx → Fin D'.k, Function.Bijective g ∧
      (∀ z, D'.bag (g z) = mergeBag D t Dx φx z) ∧
      ∀ z z', D'.tree.Adj (g z) (g z') ↔ mergeAdj D t Dx rx z z') ∧ D'.IsLean G k := by
  classical
  have hD : D.IsTreeDecomposition G := hstar.1
  have hT : D.tree.IsTree := hD.2.2.1
  have hvalid : G.IsValid := hD.graph_isValid
  have hStarD : D.IsStarDecomp t := hstar.2.1
  have hAdhD : ∀ u v : Fin D.k, D.tree.Adj u v → (D.bag u ∩ D.bag v).card < k := hstar.2.2.1
  have hSmallLeaf : ∀ x : Fin D.k, x ≠ t → (D.bag x).card < s := hstar.2.2.2.1
  have hNoWitRoot : ¬ ∃ A B, D.IsNonLeanWitness G k A B t t := hstar.2.2.2.2
  -- By Lemma 15.2, the unique bag of size `≥ 2s` must be the root `t` (since all leaves have `< s`).
  have hbig_t : 2 * s ≤ (D.bag t).card := by
    obtain ⟨t₀, ht₀, _⟩ := D.existsUnique_bag_ge_two_mul hs hk hD hunbr hbig hAdhD
    by_cases h : t₀ = t
    · exact h ▸ ht₀
    · have := hSmallLeaf t₀ h; omega
  -- Helper: for each leaf `x ≠ t`, the edge separation across `x ~ t` has `C_x = D.bag x`,
  -- `D_x = (range G.n \ D.bag x) ∪ (D.bag x ∩ D.bag t)`, `C_x ∩ D_x = D.bag x ∩ D.bag t`, `D.bag t ⊆ D_x`.
  have hleaf_sep : ∀ x : {x : Fin D.k // x ≠ t},
      let Cx := D.bag x.1
      let Dset := (Finset.range G.n \ D.bag x.1) ∪ (D.bag x.1 ∩ D.bag t)
      G.IsSeparation Cx Dset ∧ Cx ∩ Dset = D.bag x.1 ∩ D.bag t ∧ D.bag t ⊆ Dset := by
    intro x
    obtain ⟨hxt, huniq⟩ := hStarD.adj_root hT x.2
    obtain ⟨X, Y, hsep, hXY, hsubX, hsubY, hX_mem⟩ := hD.edgeSeparation hxt
    have hbr_only : ∀ z : Fin D.k, z ∈ treeBranch D.tree t x.1 ↔ z = x.1 := by
      intro z
      constructor
      · intro hz
        by_contra hzx
        obtain ⟨w, hxw, hz_br⟩ := exists_adj_mem_treeBranch_of_ne hT hzx
        have hwt : w = t := huniq w hxw
        subst hwt
        exact notMem_treeBranch_symm hz hz_br
      · rintro rfl; exact adj_mem_treeBranch hT hxt.symm
    have hX_eq : X = D.bag x.1 := by
      apply Finset.Subset.antisymm _ (hsubX x.1 (adj_mem_treeBranch hT hxt.symm))
      intro v hv
      obtain ⟨z, hz, hvz⟩ := hX_mem v hv
      exact (hbr_only z).mp hz ▸ hvz
    have hY_eq : Y = (Finset.range G.n \ D.bag x.1) ∪ (D.bag x.1 ∩ D.bag t) := by
      ext v
      have h1 := hsep.1; rw [hX_eq] at h1
      have h2 := hXY; rw [hX_eq] at h2
      constructor
      · intro hvY
        have hv_r : v ∈ Finset.range G.n := hsep.subset_range_right hvY
        by_cases hvx : v ∈ D.bag x.1
        · exact Finset.mem_union_right _ (h2 ▸ Finset.mem_inter.mpr ⟨hvx, hvY⟩)
        · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hv_r, hvx⟩)
      · intro hv
        rcases Finset.mem_union.mp hv with hv1 | hv2
        · rw [Finset.mem_sdiff] at hv1
          have : v ∈ D.bag x.1 ∪ Y := h1.symm ▸ hv1.1
          exact (Finset.mem_union.mp this).resolve_left hv1.2
        · exact (Finset.mem_inter.mp (h2.symm ▸ hv2)).2
    rw [hX_eq, hY_eq] at hsep hXY
    rw [hY_eq] at hsubY
    exact ⟨hsep, hXY, hsubY t (adj_mem_treeBranch hT hxt)⟩
  -- Build merged index type `Idx = Option (Σ x : {x : Fin D.k // x ≠ t}, Fin (Dx x).k)`.
  let Leaf := {x : Fin D.k // x ≠ t}
  let Idx := Option (Σ x : Leaf, Fin (Dx x).k)
  let N := Fintype.card Idx
  let eIdx : Fin N ≃ Idx := (Fintype.equivFin Idx).symm
  -- Tree adjacency on `Idx`: root `none` adjacent to `some ⟨x, rx x⟩`; inside each leaf `x`, `(Dx x).tree`.
  let TIdx : SimpleGraph Idx :=
    { Adj := fun a b =>
        match a, b with
        | none, some ⟨x, u⟩ => u = rx x
        | some ⟨x, u⟩, none => u = rx x
        | some ⟨x₁, u₁⟩, some ⟨x₂, u₂⟩ => ∃ h : x₁ = x₂, (Dx x₂).tree.Adj (h ▸ u₁) u₂
        | none, none => False
      symm := ⟨fun a b h => by
        cases a with
        | none => cases b with | none => exact h | some p => exact h
        | some p =>
          cases b with
          | none => exact h
          | some q =>
            rcases p with ⟨x₁, u₁⟩; rcases q with ⟨x₂, u₂⟩
            rcases h with ⟨rfl, hadj⟩
            exact ⟨rfl, hadj.symm⟩⟩
      loopless := ⟨fun a h => by
        cases a with
        | none => exact h
        | some p => rcases p with ⟨x, u⟩; rcases h with ⟨hx, hadj⟩; exact hadj.ne rfl⟩ }
  -- Helper: walk from `some ⟨x, u⟩` to `none` in `TIdx`.
  have hwalk_to_root : ∀ (x : Leaf) (u : Fin (Dx x).k),
      ∃ w : TIdx.Walk (some ⟨x, u⟩) none,
        ∀ z ∈ w.support, z = none ∨ ∃ v : Fin (Dx x).k, z = some ⟨x, v⟩ := by
    intro x u
    obtain ⟨q⟩ := (hDx x).1.2.2.1.connected u (rx x)
    let emb : (Dx x).tree →g TIdx :=
      { toFun := fun v => some ⟨x, v⟩
        map_rel' := fun h => ⟨rfl, h⟩ }
    refine ⟨(q.map emb).concat (show TIdx.Adj (some ⟨x, rx x⟩) none from rfl), fun z hz => ?_⟩
    rw [SimpleGraph.Walk.support_concat, List.mem_append, List.mem_singleton] at hz
    rcases hz with hz1 | rfl
    · right
      rw [SimpleGraph.Walk.support_map, List.mem_map] at hz1
      obtain ⟨v, _, rfl⟩ := hz1
      exact ⟨v, rfl⟩
    · exact Or.inl rfl
  have hTIdx_tree : TIdx.IsTree := by
    rw [SimpleGraph.isTree_iff_connected_and_card]
    refine ⟨?_, ?_⟩
    · have : Nonempty Idx := ⟨none⟩
      refine ⟨fun a b => ?_⟩
      have hreach_none : ∀ z : Idx, TIdx.Reachable z none := fun z => by
        cases z with
        | none => exact SimpleGraph.Reachable.refl _
        | some p => rcases p with ⟨x, u⟩; obtain ⟨w, _⟩ := hwalk_to_root x u; exact ⟨w⟩
      exact (hreach_none a).trans (hreach_none b).symm
    · -- Edge count: `|E(TIdx)| = |Leaf| + ∑ x, |E(Dx x)|`, and `|Idx| = 1 + ∑ x, (Dx x).k`.
      -- Since each `(Dx x).tree` is a tree, `|E(Dx x)| + 1 = (Dx x).k`, so `|E(TIdx)| + 1 = |Idx|`.
      let Esum := Leaf ⊕ Σ x : Leaf, (Dx x).tree.edgeSet
      let g : Esum → TIdx.edgeSet := fun s =>
        match s with
        | Sum.inl x => ⟨s(none, some ⟨x, rx x⟩), rfl⟩
        | Sum.inr ⟨x, ⟨ed, hed⟩⟩ =>
          ⟨Sym2.map (fun v => some (⟨x, v⟩ : Σ x : Leaf, Fin (Dx x).k)) ed, by
            induction ed using Sym2.ind with | _ u v => exact ⟨rfl, hed⟩⟩
      have hg_bij : Function.Bijective g := by
        constructor
        · intro s₁ s₂ heq
          have hval : (g s₁).1 = (g s₂).1 := congrArg Subtype.val heq
          cases s₁ with
          | inl x₁ =>
            cases s₂ with
            | inl x₂ =>
              simp only [g] at hval
              rcases Sym2.eq_iff.mp hval with ⟨_, h2⟩ | ⟨h1, _⟩
              · cases h2; rfl
              · cases h1
            | inr p₂ =>
              rcases p₂ with ⟨x₂, ⟨ed₂, hed₂⟩⟩
              induction ed₂ using Sym2.ind with
              | _ u₂ v₂ =>
                change s((none : Idx), (some ⟨x₁, rx x₁⟩ : Idx)) = s((some ⟨x₂, u₂⟩ : Idx), (some ⟨x₂, v₂⟩ : Idx)) at hval
                rcases Sym2.eq_iff.mp hval with ⟨h1, _⟩ | ⟨h1, _⟩ <;> cases h1
          | inr p₁ =>
            rcases p₁ with ⟨x₁, ⟨ed₁, hed₁⟩⟩
            cases s₂ with
            | inl x₂ =>
              induction ed₁ using Sym2.ind with
              | _ u₁ v₁ =>
                change s((some ⟨x₁, u₁⟩ : Idx), (some ⟨x₁, v₁⟩ : Idx)) = s((none : Idx), (some ⟨x₂, rx x₂⟩ : Idx)) at hval
                rcases Sym2.eq_iff.mp hval with ⟨h1, _⟩ | ⟨_, h2⟩
                · cases h1
                · cases h2
            | inr p₂ =>
              rcases p₂ with ⟨x₂, ⟨ed₂, hed₂⟩⟩
              induction ed₁ using Sym2.ind with
              | _ u₁ v₁ =>
                induction ed₂ using Sym2.ind with
                | _ u₂ v₂ =>
                  change s((some ⟨x₁, u₁⟩ : Idx), (some ⟨x₁, v₁⟩ : Idx)) = s((some ⟨x₂, u₂⟩ : Idx), (some ⟨x₂, v₂⟩ : Idx)) at hval
                  rcases Sym2.eq_iff.mp hval with ⟨h1, h2⟩ | ⟨h1, h2⟩
                  · injection h1 with h1'; injection h2 with h2'
                    cases h1'; cases h2'; rfl
                  · injection h1 with h1'; injection h2 with h2'
                    cases h1'; cases h2'
                    exact congrArg Sum.inr (Sigma.ext rfl (heq_of_eq (Subtype.ext Sym2.eq_swap)))
        · rintro ⟨ed, hed⟩
          induction ed using Sym2.ind with
          | _ a b =>
            cases a with
            | none =>
              cases b with
              | none => exact hed.elim
              | some p =>
                rcases p with ⟨x, u⟩
                have hu : u = rx x := hed
                subst hu
                exact ⟨Sum.inl x, Subtype.ext rfl⟩
            | some p =>
              rcases p with ⟨x₁, u₁⟩
              cases b with
              | none =>
                have hu : u₁ = rx x₁ := hed
                subst hu
                exact ⟨Sum.inl x₁, Subtype.ext Sym2.eq_swap⟩
              | some q =>
                rcases q with ⟨x₂, u₂⟩
                rcases hed with ⟨rfl, hadj⟩
                exact ⟨Sum.inr ⟨x₁, ⟨s(u₁, u₂), hadj⟩⟩, Subtype.ext rfl⟩
      have hcardE : Nat.card TIdx.edgeSet = Fintype.card Leaf + ∑ x : Leaf, Nat.card (Dx x).tree.edgeSet := by
        rw [← Nat.card_congr (Equiv.ofBijective g hg_bij), Nat.card_eq_fintype_card,
          Fintype.card_sum, Fintype.card_sigma]
        congr 1; apply Finset.sum_congr rfl; intro x _; exact (Nat.card_eq_fintype_card).symm
      have hcardV : Nat.card Idx = 1 + ∑ x : Leaf, (Dx x).k := by
        rw [Nat.card_eq_fintype_card, Fintype.card_option, Fintype.card_sigma]
        simp [Nat.add_comm]
      have htree_sum : (∑ x : Leaf, Nat.card (Dx x).tree.edgeSet) + Fintype.card Leaf =
          ∑ x : Leaf, (Dx x).k := by
        calc (∑ x : Leaf, Nat.card (Dx x).tree.edgeSet) + Fintype.card Leaf
            = ∑ x : Leaf, (Nat.card (Dx x).tree.edgeSet + 1) := by
              rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_one]
          _ = ∑ x : Leaf, (Dx x).k := by
              apply Finset.sum_congr rfl; intro x _
              have := (SimpleGraph.isTree_iff_connected_and_card.mp (hDx x).1.2.2.1).2
              rwa [Nat.card_fin] at this
      rw [hcardE, hcardV]; omega
  -- Transport `TIdx` and bags along `eIdx : Fin N ≃ Idx`.
  let Tfin : SimpleGraph (Fin N) := TIdx.comap eIdx
  let hTfin_iso : Tfin ≃g TIdx :=
    { toEquiv := eIdx
      map_rel_iff' := Iff.rfl }
  have hTfin_tree : Tfin.IsTree := by
    rw [SimpleGraph.isTree_iff_connected_and_card]
    refine ⟨mg_connected_of_iso hTfin_iso.symm hTIdx_tree.connected, ?_⟩
    have hV : Nat.card (Fin N) = Nat.card Idx := Nat.card_congr eIdx
    have hE : Nat.card Tfin.edgeSet = Nat.card TIdx.edgeSet :=
      Nat.card_congr ⟨fun e => ⟨Sym2.map hTfin_iso e.1, by
          rcases e with ⟨e, he⟩; induction e using Sym2.ind with | _ x y => exact hTfin_iso.map_rel_iff.mpr he⟩,
        fun e => ⟨Sym2.map hTfin_iso.symm e.1, by
          rcases e with ⟨e, he⟩; induction e using Sym2.ind with | _ x y => exact hTfin_iso.symm.map_rel_iff.mpr he⟩,
        fun ⟨e, _⟩ => Subtype.ext (by induction e using Sym2.ind with | _ x y => simp),
        fun ⟨e, _⟩ => Subtype.ext (by induction e using Sym2.ind with | _ x y => simp)⟩
    rw [hV, hE]
    exact (SimpleGraph.isTree_iff_connected_and_card.mp hTIdx_tree).2
  let BIdx : Idx → Finset ℕ := fun z =>
    match z with
    | none => D.bag t
    | some ⟨x, u⟩ => ((Dx x).bag u).image (φx x)
  let Bfin : Fin N → Finset ℕ := fun i => BIdx (eIdx i)
  let D' := mgTD N Tfin Bfin
  -- Verify `D'` is a tree decomposition of `G`.
  have hBIdx_sub_leaf : ∀ (x : Leaf) (u : Fin (Dx x).k), BIdx (some ⟨x, u⟩) ⊆ D.bag x.1 := by
    intro x u v hv
    obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hv
    exact (hGx x).2.1 w ((hDx x).1.2.2.2.2.1 u w hw)
  have hBfin_sub : ∀ i : Fin N, Bfin i ⊆ Finset.range G.n := by
    intro i v hv
    change v ∈ BIdx (eIdx i) at hv
    cases h : eIdx i with
    | none => rw [h] at hv; exact Finset.mem_range.mpr (hD.2.2.2.2.1 t v hv)
    | some p =>
      rcases p with ⟨x, u⟩; rw [h] at hv
      exact Finset.mem_range.mpr (hD.2.2.2.2.1 x.1 v (hBIdx_sub_leaf x u hv))
  have hBfin_cov : ∀ v < G.n, ∃ i : Fin N, v ∈ Bfin i := by
    intro v hv
    obtain ⟨z, hz⟩ := hD.2.2.2.2.2.1 v hv
    by_cases hzt : z = t
    · subst hzt; exact ⟨eIdx.symm none, by simp [Bfin, BIdx] ; exact hz⟩
    · let x : Leaf := ⟨z, hzt⟩
      obtain ⟨w, hw_lt, hfw⟩ := (hGx x).2.2.2.1 v hz
      obtain ⟨u, hu⟩ := (hDx x).1.2.2.2.2.2.1 w hw_lt
      exact ⟨eIdx.symm (some ⟨x, u⟩), by
        simp only [Bfin, Equiv.apply_symm_apply, BIdx]
        exact Finset.mem_image.mpr ⟨w, hu, hfw⟩⟩
  have hBfin_edge : ∀ e ∈ G.edges, ∃ i : Fin N, e.1 ∈ Bfin i ∧ e.2 ∈ Bfin i := by
    intro e he
    obtain ⟨z, h1, h2⟩ := hD.2.2.2.2.2.2.1 e he
    by_cases hzt : z = t
    · subst hzt; exact ⟨eIdx.symm none, by simp [Bfin, BIdx, h1, h2]⟩
    · let x : Leaf := ⟨z, hzt⟩
      obtain ⟨w₁, hw₁, hf₁⟩ := (hGx x).2.2.2.1 e.1 h1
      obtain ⟨w₂, hw₂, hf₂⟩ := (hGx x).2.2.2.1 e.2 h2
      by_cases heq : w₁ = w₂
      · subst heq
        obtain ⟨u, hu⟩ := (hDx x).1.2.2.2.2.2.1 w₁ hw₁
        exact ⟨eIdx.symm (some ⟨x, u⟩), by
          simp only [Bfin, Equiv.apply_symm_apply, BIdx]
          exact ⟨Finset.mem_image.mpr ⟨w₁, hu, hf₁⟩, Finset.mem_image.mpr ⟨w₁, hu, hf₂⟩⟩⟩
      · have hadjG : G.adj.Adj (φx x w₁) (φx x w₂) := by
          rw [hf₁, hf₂]
          exact ⟨fun h => heq ((hGx x).2.2.1 w₁ hw₁ w₂ hw₂ (by rw [hf₁, hf₂, h])), e, he, Or.inl ⟨rfl, rfl⟩⟩
        have hadjGx : (Gx x).adj.Adj w₁ w₂ := ((hGx x).2.2.2.2 w₁ hw₁ w₂ hw₂).mpr ⟨heq, Or.inl hadjG⟩
        obtain ⟨_, ed, hed, hje⟩ := hadjGx
        obtain ⟨u, hu1, hu2⟩ := (hDx x).1.2.2.2.2.2.2.1 ed hed
        have hu12 : w₁ ∈ (Dx x).bag u ∧ w₂ ∈ (Dx x).bag u := by
          rcases hje with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact ⟨hu1, hu2⟩
          · exact ⟨hu2, hu1⟩
        exact ⟨eIdx.symm (some ⟨x, u⟩), by
          simp only [Bfin, Equiv.apply_symm_apply, BIdx]
          exact ⟨Finset.mem_image.mpr ⟨w₁, hu12.1, hf₁⟩, Finset.mem_image.mpr ⟨w₂, hu12.2, hf₂⟩⟩⟩
  have hBIdx_conn : ∀ v < G.n, (TIdx.induce {z : Idx | v ∈ BIdx z}).Connected := by
    intro v hv
    obtain ⟨i₀, hi₀⟩ := hBfin_cov v hv
    have : Nonempty {z : Idx | v ∈ BIdx z} := ⟨⟨eIdx i₀, hi₀⟩⟩
    -- Helper: if `v ∈ BIdx (some ⟨x, u₁⟩)` and `v ∈ BIdx (some ⟨x, u₂⟩)` for the same `x`, they are
    -- connected inside `Dx x`.
    have hsame_leaf : ∀ (x : Leaf) (u₁ u₂ : Fin (Dx x).k)
        (h1 : v ∈ BIdx (some ⟨x, u₁⟩)) (h2 : v ∈ BIdx (some ⟨x, u₂⟩)),
        (TIdx.induce {z : Idx | v ∈ BIdx z}).Reachable ⟨some ⟨x, u₁⟩, h1⟩ ⟨some ⟨x, u₂⟩, h2⟩ := by
      intro x u₁ u₂ h1 h2
      obtain ⟨w₁, hw₁, hf₁⟩ := Finset.mem_image.mp h1
      obtain ⟨w₂, hw₂, hf₂⟩ := Finset.mem_image.mp h2
      have hw1_lt := (hDx x).1.2.2.2.2.1 u₁ w₁ hw₁
      have hw2_lt := (hDx x).1.2.2.2.2.1 u₂ w₂ hw₂
      have hw_eq : w₁ = w₂ := (hGx x).2.2.1 w₁ hw1_lt w₂ hw2_lt (hf₁.trans hf₂.symm)
      subst hw_eq
      obtain ⟨q⟩ := (hDx x).1.2.2.2.2.2.2.2 w₁ hw1_lt ⟨u₁, hw₁⟩ ⟨u₂, hw₂⟩
      let emb : (Dx x).tree.induce {u : Fin (Dx x).k | w₁ ∈ (Dx x).bag u} →g
          TIdx.induce {z : Idx | v ∈ BIdx z} :=
        { toFun := fun u => ⟨some ⟨x, u.1⟩, by
            change v ∈ ((Dx x).bag u.1).image (φx x)
            exact Finset.mem_image.mpr ⟨w₁, u.2, hf₁⟩⟩
          map_rel' := fun h => ⟨rfl, h⟩ }
      exact ⟨q.map emb⟩
    -- Helper: if `v ∈ BIdx (some ⟨x, u⟩)` and `v ∈ D.bag t`, then `some ⟨x, u⟩` reaches `none`!
    have hto_none : ∀ (x : Leaf) (u : Fin (Dx x).k) (h1 : v ∈ BIdx (some ⟨x, u⟩)) (htv : v ∈ D.bag t),
        (TIdx.induce {z : Idx | v ∈ BIdx z}).Reachable ⟨some ⟨x, u⟩, h1⟩ ⟨none, htv⟩ := by
      intro x u h1 htv
      have hvx : v ∈ D.bag x.1 := hBIdx_sub_leaf x u h1
      have hvrx : v ∈ BIdx (some ⟨x, rx x⟩) := hrx x (Finset.mem_inter.mpr ⟨hvx, htv⟩)
      have hr1 := hsame_leaf x u (rx x) h1 hvrx
      have hadj : (TIdx.induce {z : Idx | v ∈ BIdx z}).Adj ⟨some ⟨x, rx x⟩, hvrx⟩ ⟨none, htv⟩ := rfl
      exact hr1.trans hadj.reachable
    refine ⟨fun a b => ?_⟩
    rcases a with ⟨za, ha⟩; rcases b with ⟨zb, hb⟩
    cases za with
    | none =>
      cases zb with
      | none => exact SimpleGraph.Reachable.refl _
      | some pb => rcases pb with ⟨xb, ub⟩; exact (hto_none xb ub hb ha).symm
    | some pa =>
      rcases pa with ⟨xa, ua⟩
      cases zb with
      | none => exact hto_none xa ua ha hb
      | some pb =>
        rcases pb with ⟨xb, ub⟩
        by_cases hxab : xa = xb
        · subst hxab; exact hsame_leaf xa ua ub ha hb
        · -- `v ∈ D.bag xa` and `v ∈ D.bag xb` (`xa ≠ xb`) ⇒ `v ∈ D.bag t` (since `xa ~ t ~ xb` in `D.tree`)!
          have hva := hBIdx_sub_leaf xa ua ha
          have hvb := hBIdx_sub_leaf xb ub hb
          have hxa_t := (hStarD.adj_root hT xa.2).1
          have hxb_t := (hStarD.adj_root hT xb.2).1
          have hpath : (SimpleGraph.Walk.cons hxa_t (SimpleGraph.Walk.cons hxb_t.symm SimpleGraph.Walk.nil)).IsPath :=
            SimpleGraph.Walk.IsPath.cons
              (SimpleGraph.Walk.IsPath.cons SimpleGraph.Walk.IsPath.nil (by simp [xb.2.symm]))
              (by simp [xa.2, show xa.1 ≠ xb.1 from fun h => hxab (Subtype.ext h)])
          obtain ⟨q⟩ := hD.2.2.2.2.2.2.2 v hv ⟨xa.1, hva⟩ ⟨xb.1, hvb⟩
          let qD : D.tree.Walk xa.1 xb.1 := q.map (SimpleGraph.Embedding.induce _).toHom
          have hpeq : qD.toPath.1 = SimpleGraph.Walk.cons hxa_t (SimpleGraph.Walk.cons hxb_t.symm SimpleGraph.Walk.nil) :=
            congrArg Subtype.val ((hT.isAcyclic.subsingleton_path xa.1 xb.1).elim qD.toPath ⟨_, hpath⟩)
          have ht_in : t ∈ qD.support :=
            qD.support_toPath_subset_support (hpeq.symm ▸ List.mem_cons_of_mem _ List.mem_cons_self)
          have htv : v ∈ D.bag t := by
            have haux : ∀ {s₁ s₂ : {z : Fin D.k | v ∈ D.bag z.1}}
                (r : (D.tree.induce {z : Fin D.k | v ∈ D.bag z.1}).Walk s₁ s₂),
                ∀ z ∈ (r.map (SimpleGraph.Embedding.induce _).toHom).support, v ∈ D.bag z.1 := by
              intro s₁ s₂ r
              induction r with
              | @nil c => intro z hz; simp at hz; subst hz; exact c.2
              | @cons c₁ c₂ c₃ _ r' ih =>
                intro z hz; simp only [SimpleGraph.Walk.map_cons, SimpleGraph.Walk.support_cons,
                  List.mem_cons] at hz
                rcases hz with rfl | hz'
                · exact c₁.2
                · exact ih z hz'
            exact haux q t ht_in
          exact (hto_none xa ua ha htv).trans (hto_none xb ub hb htv).symm
  have hBfin_conn : ∀ v < G.n, (Tfin.induce {i : Fin N | v ∈ Bfin i}).Connected := by
    intro v hv
    let iso : TIdx.induce {z : Idx | v ∈ BIdx z} ≃g Tfin.induce {i : Fin N | v ∈ Bfin i} :=
      { toFun := fun z => ⟨eIdx.symm z.1, by simp [Bfin]; exact z.2⟩
        invFun := fun i => ⟨eIdx i.1, i.2⟩
        left_inv := fun z => Subtype.ext (eIdx.apply_symm_apply z.1)
        right_inv := fun i => Subtype.ext (eIdx.symm_apply_apply i.1)
        map_rel_iff' := fun {a b} => by
          change TIdx.Adj (eIdx (eIdx.symm a.1)) (eIdx (eIdx.symm b.1)) ↔ TIdx.Adj a.1 b.1
          simp }
    exact mg_connected_of_iso iso (hBIdx_conn v hv)
  have hD' : D'.IsTreeDecomposition G :=
    mgTD_isTreeDecomposition hTfin_tree
      (fun h0 => by
        have hpos : 0 < (2 * s) ^ (k + 2) := Nat.pos_of_ne_zero (pow_ne_zero _ (by omega))
        omega)
      hBfin_sub hBfin_cov hBfin_edge hBfin_conn
  -- Adhesion size of `D'` is `< k`.
  have hD'_adh : ∀ a b : Fin D'.k, D'.tree.Adj a b → (D'.bag a ∩ D'.bag b).card < k := by
    intro a b hab
    let a' : Fin N := ⟨a.1, Nat.lt_of_lt_of_eq a.2 (mgTD_k N Tfin Bfin)⟩
    let b' : Fin N := ⟨b.1, Nat.lt_of_lt_of_eq b.2 (mgTD_k N Tfin Bfin)⟩
    have hadj : TIdx.Adj (eIdx a') (eIdx b') := (mgTD_tree_adj a b).mp hab
    rw [mgTD_bag N Tfin Bfin a', mgTD_bag N Tfin Bfin b']
    change (BIdx (eIdx a') ∩ BIdx (eIdx b')).card < k
    generalize eIdx a' = za at hadj ⊢
    generalize eIdx b' = zb at hadj ⊢
    cases za with
    | none =>
      cases zb with
      | none => exact hadj.elim
      | some pb =>
        rcases pb with ⟨x, u⟩
        have hsub : BIdx none ∩ BIdx (some ⟨x, u⟩) ⊆ D.bag t ∩ D.bag x.1 :=
          Finset.inter_subset_inter (Finset.Subset.refl _) (hBIdx_sub_leaf x u)
        exact lt_of_le_of_lt (Finset.card_le_card hsub) (hAdhD t x.1 (hStarD.adj_root hT x.2).1.symm)
    | some pa =>
      rcases pa with ⟨x₁, u₁⟩
      cases zb with
      | none =>
        have hsub : BIdx (some ⟨x₁, u₁⟩) ∩ BIdx none ⊆ D.bag x₁.1 ∩ D.bag t :=
          Finset.inter_subset_inter (hBIdx_sub_leaf x₁ u₁) (Finset.Subset.refl _)
        exact lt_of_le_of_lt (Finset.card_le_card hsub) (hAdhD x₁.1 t (hStarD.adj_root hT x₁.2).1)
      | some pb =>
        rcases pb with ⟨x₂, u₂⟩
        rcases hadj with ⟨rfl, hadj_x⟩
        have hsub : BIdx (some ⟨x₁, u₁⟩) ∩ BIdx (some ⟨x₁, u₂⟩) ⊆
            ((Dx x₁).bag u₁ ∩ (Dx x₁).bag u₂).image (φx x₁) := by
          intro v hv
          obtain ⟨w₁, hw₁, hf₁⟩ := Finset.mem_image.mp (Finset.mem_inter.mp hv).1
          obtain ⟨w₂, hw₂, hf₂⟩ := Finset.mem_image.mp (Finset.mem_inter.mp hv).2
          have hw_eq : w₁ = w₂ := (hGx x₁).2.2.1 w₁ ((hDx x₁).1.2.2.2.2.1 u₁ w₁ hw₁) w₂
            ((hDx x₁).1.2.2.2.2.1 u₂ w₂ hw₂) (hf₁.trans hf₂.symm)
          subst hw_eq
          exact Finset.mem_image.mpr ⟨w₁, Finset.mem_inter.mpr ⟨hw₁, hw₂⟩, hf₁⟩
        exact lt_of_le_of_lt ((Finset.card_le_card hsub).trans Finset.card_image_le)
          ((hDx x₁).2.1 u₁ u₂ hadj_x)
  -- Show `D'` is `k`-lean by Observation 3.4 (`isLean_iff_no_nonLeanWitness`)!
  refine ⟨D', ⟨fun z => ⟨(eIdx.symm z).1,
      Nat.lt_of_lt_of_eq (eIdx.symm z).2 (mgTD_k N Tfin Bfin).symm⟩, ⟨fun z z' hzz => ?_,
      fun i => ?_⟩, fun z => ?_, fun z z' => ?_⟩,
    (TreeDecomp.isLean_iff_no_nonLeanWitness hD').mpr ⟨hD'_adh, ?_⟩⟩
  · -- the map is injective
    have h1 := congrArg Fin.val hzz
    dsimp only at h1
    exact eIdx.symm.injective (Fin.ext h1)
  · -- the map is onto
    refine ⟨eIdx ⟨i.1, Nat.lt_of_lt_of_eq i.2 (mgTD_k N Tfin Bfin)⟩, Fin.ext ?_⟩
    simp
  · -- the bags
    rw [mgTD_bag N Tfin Bfin (eIdx.symm z)]
    change BIdx (eIdx (eIdx.symm z)) = _
    rw [Equiv.apply_symm_apply]
    rcases z with _ | ⟨x, u⟩ <;> rfl
  · -- the tree edges
    rw [mgTD_tree_adj]
    change TIdx.Adj (eIdx ⟨(eIdx.symm z).1, _⟩) (eIdx ⟨(eIdx.symm z').1, _⟩) ↔ _
    simp only [Fin.eta, Equiv.apply_symm_apply]
    rcases z with _ | ⟨x, u⟩ <;> rcases z' with _ | ⟨x', u'⟩ <;> exact Iff.rfl
  let r' : Fin D'.k := ⟨(eIdx.symm none).1, Nat.lt_of_lt_of_eq (eIdx.symm none).2 (mgTD_k N Tfin Bfin).symm⟩
  have hr'_bag : D'.bag r' = D.bag t := by
    have := mgTD_bag N Tfin Bfin (eIdx.symm none)
    simpa [r', Bfin, BIdx] using this
  rintro ⟨A₀, B₀, x₀, y₀, hw₀⟩
  -- Apply Lemma 15.3 at root `r'` (which has `|D'.bag r'| = |D.bag t| ≥ 2s`)!
  obtain ⟨A, B, x', y', hw, hstruct, _⟩ := D'.exists_structured_nonLeanWitness hs hD' hunbr hD'_adh
    (by rw [hr'_bag]; exact hbig_t) hw₀
  rcases hstruct with ⟨rfl, rfl⟩ | havoid
  · -- Case 1: `x' = y' = r'`, contradicting `hNoWitRoot`!
    apply hNoWitRoot
    refine ⟨A, B, hw.1, hw.2.1, ?_, ?_, fun S hS => (D.not_isPathAdhesion_self t S hS).elim⟩
    · rw [← hr'_bag]; exact hw.2.2.1
    · rw [← hr'_bag]; exact hw.2.2.2.1
  · -- Case 2: `(x', y')`-path in `D'.tree` avoids `r'`, so `x'` and `y'` lie in the same leaf `x : Leaf`!
    -- Orient `(A, B)` so `A.card < s`.
    have horient : ∃ A₁ B₁ x₁ y₁, D'.IsNonLeanWitness G k A₁ B₁ x₁ y₁ ∧
        A₁.card < s ∧ (∀ p : D'.tree.Walk x₁ y₁, p.IsPath → r' ∉ p.support) := by
      rcases hunbr A B hw.1 hw.2.1 with hA | hB
      · rw [Finset.inter_eq_left.mpr hw.1.subset_range_left] at hA
        exact ⟨A, B, x', y', hw, hA, havoid⟩
      · rw [Finset.inter_eq_left.mpr hw.1.subset_range_right] at hB
        refine ⟨B, A, y', x', ?_, hB, fun p hp hr => havoid p.reverse hp.reverse (by simpa using hr)⟩
        refine ⟨hw.1.symm, by rw [Finset.inter_comm]; exact hw.2.1,
          by rw [Finset.inter_comm]; exact hw.2.2.2.1,
          by rw [Finset.inter_comm]; exact hw.2.2.1, fun S ⟨p, hp, u, v, he, hS⟩ => ?_⟩
        rw [Finset.inter_comm]
        exact hw.2.2.2.2 S ⟨p.reverse, hp.reverse, v, u,
          by rw [SimpleGraph.Walk.edges_reverse, List.mem_reverse, Sym2.eq_swap]; exact he,
          by rw [Finset.inter_comm]; exact hS⟩
    obtain ⟨A₁, B₁, x₁, y₁, hw₁, hA₁, havoid₁⟩ := horient
    -- Map `x₁, y₁` to `Idx` via `eIdx ∘ mgTD_treeIso`.
    let isoAll : D'.tree ≃g TIdx := (mgTD_treeIso N Tfin Bfin).trans hTfin_iso
    have hiso_r : isoAll r' = none := by
      dsimp only [isoAll, mgTD_treeIso, hTfin_iso, r']
      exact eIdx.apply_symm_apply none
    obtain ⟨p, hp, _⟩ := hD'.2.2.1.existsUnique_path x₁ y₁
    have hnone_not : none ∉ (p.map isoAll.toHom).support := by
      intro hmem
      rw [SimpleGraph.Walk.support_map, List.mem_map] at hmem
      obtain ⟨z, hz, hz_eq⟩ := hmem
      have : z = r' := isoAll.injective (hz_eq.trans hiso_r.symm)
      exact havoid₁ p hp (this ▸ hz)
    -- Every walk in `TIdx` avoiding `none` stays within a single leaf `x : Leaf`!
    have hsame_comp : ∀ {a b : Idx} (q : TIdx.Walk a b), none ∉ q.support →
        ∃ (x : Leaf) (u v : Fin (Dx x).k), a = some ⟨x, u⟩ ∧ b = some ⟨x, v⟩ ∧
          ∃ qx : (Dx x).tree.Walk u v, qx.IsPath ∧
            ∀ (w₁ w₂ : Fin (Dx x).k), s(w₁, w₂) ∈ qx.edges →
              s(some (⟨x, w₁⟩ : Σ x : Leaf, Fin (Dx x).k), some ⟨x, w₂⟩) ∈ q.edges := by
      intro a b q hno
      induction q with
      | @nil a =>
        cases a with
        | none => exact (hno (by simp)).elim
        | some pa => rcases pa with ⟨x, u⟩; exact ⟨x, u, u, rfl, rfl, SimpleGraph.Walk.nil, SimpleGraph.Walk.IsPath.nil, by simp⟩
      | @cons a c d hac q' ih =>
        have hno' : none ∉ q'.support := fun h => hno (List.mem_cons_of_mem _ h)
        obtain ⟨x, u', v, hc_eq, hd_eq, qx', hqx', hedges'⟩ := ih hno'
        cases a with
        | none => exact (hno (by simp)).elim
        | some pa =>
          rcases pa with ⟨xa, ua⟩
          rw [hc_eq] at hac
          rcases hac with ⟨rfl, hadj_x⟩
          let qnew := SimpleGraph.Walk.cons hadj_x qx'
          refine ⟨xa, ua, v, rfl, hd_eq, qnew.toPath.1, qnew.toPath.2, fun w₁ w₂ he => ?_⟩
          have he2 : s(w₁, w₂) ∈ qnew.edges := qnew.edges_toPath_subset_edges he
          rw [SimpleGraph.Walk.edges_cons, List.mem_cons] at he2
          rw [SimpleGraph.Walk.edges_cons, List.mem_cons]
          rcases he2 with heq | hmem
          · left; rw [hc_eq]
            rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · rfl
            · exact Sym2.eq_swap
          · right; exact hedges' w₁ w₂ hmem
    obtain ⟨x, ux, uy, hx₁_eq, hy₁_eq, qx, hqx, hqx_edges⟩ := hsame_comp (p.map isoAll.toHom) hnone_not
    have hbag_x₁ : D'.bag x₁ = ((Dx x).bag ux).image (φx x) := by
      let i : Fin N := ⟨x₁.1, Nat.lt_of_lt_of_eq x₁.2 (mgTD_k N Tfin Bfin)⟩
      have hi_eq : eIdx i = some ⟨x, ux⟩ := by
        dsimp only [isoAll, mgTD_treeIso, hTfin_iso] at hx₁_eq; exact hx₁_eq
      rw [mgTD_bag N Tfin Bfin i]; change BIdx (eIdx i) = _; rw [hi_eq]
    have hbag_y₁ : D'.bag y₁ = ((Dx x).bag uy).image (φx x) := by
      let i : Fin N := ⟨y₁.1, Nat.lt_of_lt_of_eq y₁.2 (mgTD_k N Tfin Bfin)⟩
      have hi_eq : eIdx i = some ⟨x, uy⟩ := by
        dsimp only [isoAll, mgTD_treeIso, hTfin_iso] at hy₁_eq; exact hy₁_eq
      rw [mgTD_bag N Tfin Bfin i]; change BIdx (eIdx i) = _; rw [hi_eq]
    -- Claim: `|(A₁ ∩ C_x) ∩ (B₁ ∪ D_x)| ≤ |A₁ ∩ B₁|` (else `(A₁ ∪ C_x, B₁ ∩ D_x, t, t)` violates `hNoWitRoot`).
    obtain ⟨hCxDx, hCxDx_inter, hbagt_Dx⟩ := hleaf_sep x
    set Cx := D.bag x.1
    set Dset := (Finset.range G.n \ D.bag x.1) ∪ (D.bag x.1 ∩ D.bag t)
    obtain ⟨hsep_in, hsep_out, hsubmod⟩ := hw₁.1.submod hCxDx
    have hclaim : ((A₁ ∩ Cx) ∩ (B₁ ∪ Dset)).card ≤ (A₁ ∩ B₁).card := by
      by_contra hgt; push Not at hgt
      have hlt2 : ((A₁ ∪ Cx) ∩ (B₁ ∩ Dset)).card < (Cx ∩ Dset).card := by omega
      have hCxDx_lt_k : (Cx ∩ Dset).card < k := by
        rw [hCxDx_inter]; exact hAdhD x.1 t (hStarD.adj_root hT x.2).1
      apply hNoWitRoot
      refine ⟨A₁ ∪ Cx, B₁ ∩ Dset, hsep_out, lt_trans hlt2 hCxDx_lt_k, ?_, ?_,
        fun S hS => (D.not_isPathAdhesion_self t S hS).elim⟩
      · have hsub : Cx ∩ Dset ⊆ D.bag t ∩ (A₁ ∪ Cx) := fun v hv =>
          Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp (hCxDx_inter ▸ hv)).2,
            Finset.mem_union_right _ (Finset.mem_inter.mp hv).1⟩
        exact lt_of_lt_of_le hlt2 (Finset.card_le_card hsub)
      · have hsub : D.bag t \ A₁ ⊆ D.bag t ∩ (B₁ ∩ Dset) := fun v hv => by
          rw [Finset.mem_sdiff] at hv
          have hvr : v ∈ A₁ ∪ B₁ := by
            rw [hw₁.1.1]; exact Finset.mem_range.mpr (hD.2.2.2.2.1 t v hv.1)
          exact Finset.mem_inter.mpr ⟨hv.1, Finset.mem_inter.mpr
            ⟨(Finset.mem_union.mp hvr).resolve_left hv.2, hbagt_Dx hv.1⟩⟩
        have hge := Finset.le_card_sdiff A₁ (D.bag t)
        have hle := Finset.card_le_card hsub
        omega
    -- Pull `(A₁ ∩ Cx, (B₁ ∪ Dset) ∩ Cx)` back along `φx x` to a non-`k`-lean-witness `(A', B', ux, uy)` for `Dx x`!
    let A' := (Finset.range (Gx x).n).filter fun w => φx x w ∈ A₁ ∩ Cx
    let B' := (Finset.range (Gx x).n).filter fun w => φx x w ∈ (B₁ ∪ Dset) ∩ Cx
    have hAB'_sep : (Gx x).IsSeparation A' B' := by
      refine ⟨?_, ?_⟩
      · ext w
        simp only [A', B', Finset.mem_union, Finset.mem_filter, Finset.mem_range]
        constructor
        · rintro (⟨hw, _⟩ | ⟨hw, _⟩) <;> exact hw
        · intro hw
          have hfw : φx x w ∈ Cx := (hGx x).2.1 w hw
          have hfr : φx x w ∈ (A₁ ∩ Cx) ∪ (B₁ ∪ Dset) := by
            rw [hsep_in.1]; exact Finset.mem_range.mpr (hD.2.2.2.2.1 x.1 _ hfw)
          rcases Finset.mem_union.mp hfr with h1 | h2
          · exact Or.inl ⟨hw, h1⟩
          · exact Or.inr ⟨hw, Finset.mem_inter.mpr ⟨h2, hfw⟩⟩
      · intro w₁ hw₁ w₂ hw₂ hadj
        have hw1_lt := Finset.mem_range.mp (Finset.mem_filter.mp (Finset.mem_sdiff.mp hw₁).1).1
        have hw2_lt := Finset.mem_range.mp (Finset.mem_filter.mp (Finset.mem_sdiff.mp hw₂).1).1
        have hf1_in := (Finset.mem_filter.mp (Finset.mem_sdiff.mp hw₁).1).2
        have hf1_out : φx x w₁ ∉ B₁ ∪ Dset := fun h =>
          (Finset.mem_sdiff.mp hw₁).2 (Finset.mem_filter.mpr
            ⟨Finset.mem_range.mpr hw1_lt, Finset.mem_inter.mpr ⟨h, (hGx x).2.1 w₁ hw1_lt⟩⟩)
        have hf2_in := (Finset.mem_filter.mp (Finset.mem_sdiff.mp hw₂).1).2
        have hf2_out : φx x w₂ ∉ A₁ ∩ Cx := fun h =>
          (Finset.mem_sdiff.mp hw₂).2 (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hw2_lt, h⟩)
        rcases ((hGx x).2.2.2.2 w₁ hw1_lt w₂ hw2_lt).mp hadj with ⟨_, hGadj | ⟨h1cl, _⟩⟩
        · exact hsep_in.2 (φx x w₁) (Finset.mem_sdiff.mpr ⟨hf1_in, hf1_out⟩)
            (φx x w₂) (Finset.mem_sdiff.mpr ⟨(Finset.mem_inter.mp hf2_in).1, hf2_out⟩) hGadj
        · -- Impossible: `φx x w₁ ∈ Cx ∩ Dset ⊆ Dset ⊆ B₁ ∪ Dset`, contradicting `hf1_out`!
          exact hf1_out (Finset.mem_union_right _ (Finset.mem_inter.mp h1cl).2)
    have hAB'_inter_card : (A' ∩ B').card = ((A₁ ∩ Cx) ∩ (B₁ ∪ Dset)).card := by
      have hinj : Set.InjOn (φx x) ((A' ∩ B' : Finset ℕ) : Set ℕ) := fun w₁ h1 w₂ h2 heq =>
        (hGx x).2.2.1 w₁ (Finset.mem_range.mp (Finset.mem_filter.mp (Finset.mem_inter.mp h1).1).1)
          w₂ (Finset.mem_range.mp (Finset.mem_filter.mp (Finset.mem_inter.mp h2).1).1) heq
      have himg : (A' ∩ B').image (φx x) = (A₁ ∩ Cx) ∩ (B₁ ∪ Dset) := by
        ext v
        simp only [Finset.mem_image, Finset.mem_inter, A', B', Finset.mem_filter, Finset.mem_range]
        constructor
        · rintro ⟨w, ⟨⟨_, h1⟩, ⟨_, h2, _⟩⟩, rfl⟩; exact ⟨h1, h2⟩
        · rintro ⟨⟨hA, hC⟩, hBD⟩
          obtain ⟨w, hw, hfw⟩ := (hGx x).2.2.2.1 v hC
          exact ⟨w, ⟨⟨hw, hfw.symm ▸ ⟨hA, hC⟩⟩, ⟨hw, hfw.symm ▸ ⟨hBD, hC⟩⟩⟩, hfw⟩
      rw [← himg, Finset.card_image_of_injOn hinj]
    have hbag_ux_card : (D'.bag x₁ ∩ A₁).card ≤ ((Dx x).bag ux ∩ A').card := by
      rw [hbag_x₁]
      have hsub : ((Dx x).bag ux).image (φx x) ∩ A₁ ⊆ ((Dx x).bag ux ∩ A').image (φx x) := by
        intro v hv
        obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp (Finset.mem_inter.mp hv).1
        have hw_lt := (hDx x).1.2.2.2.2.1 ux w hw
        exact Finset.mem_image.mpr ⟨w, Finset.mem_inter.mpr ⟨hw, Finset.mem_filter.mpr
          ⟨Finset.mem_range.mpr hw_lt, Finset.mem_inter.mpr
            ⟨(Finset.mem_inter.mp hv).2, (hGx x).2.1 w hw_lt⟩⟩⟩, rfl⟩
      exact (Finset.card_le_card hsub).trans Finset.card_image_le
    have hbag_uy_card : (D'.bag y₁ ∩ B₁).card ≤ ((Dx x).bag uy ∩ B').card := by
      rw [hbag_y₁]
      have hsub : ((Dx x).bag uy).image (φx x) ∩ B₁ ⊆ ((Dx x).bag uy ∩ B').image (φx x) := by
        intro v hv
        obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp (Finset.mem_inter.mp hv).1
        have hw_lt := (hDx x).1.2.2.2.2.1 uy w hw
        exact Finset.mem_image.mpr ⟨w, Finset.mem_inter.mpr ⟨hw, Finset.mem_filter.mpr
          ⟨Finset.mem_range.mpr hw_lt, Finset.mem_inter.mpr
            ⟨Finset.mem_union_left _ (Finset.mem_inter.mp hv).2, (hGx x).2.1 w hw_lt⟩⟩⟩, rfl⟩
      exact (Finset.card_le_card hsub).trans Finset.card_image_le
    -- Contradict `k`-leanness of `Dx x`!
    apply ((TreeDecomp.isLean_iff_no_nonLeanWitness (hDx x).1).mp (hDx x)).2
    refine ⟨A', B', ux, uy, hAB'_sep, ?_, ?_, ?_, ?_⟩
    · rw [hAB'_inter_card]; exact lt_of_le_of_lt hclaim hw₁.2.1
    · rw [hAB'_inter_card]; exact lt_of_le_of_lt hclaim (lt_of_lt_of_le hw₁.2.2.1 hbag_ux_card)
    · rw [hAB'_inter_card]; exact lt_of_le_of_lt hclaim (lt_of_lt_of_le hw₁.2.2.2.1 hbag_uy_card)
    · intro S ⟨q', hq', w₁, w₂, he', hS_eq⟩
      have hq'_eq : q' = qx :=
        congrArg Subtype.val (((hDx x).1.2.2.1.isAcyclic.subsingleton_path ux uy).elim ⟨q', hq'⟩ ⟨qx, hqx⟩)
      subst hq'_eq
      have he_map := hqx_edges w₁ w₂ he'
      -- Pull back `s(some ⟨x, w₁⟩, some ⟨x, w₂⟩)` along `isoAll` to an edge of `p` in `D'.tree`.
      let a₁ := isoAll.symm (some ⟨x, w₁⟩)
      let a₂ := isoAll.symm (some ⟨x, w₂⟩)
      have he_p : s(a₁, a₂) ∈ p.edges := by
        rw [SimpleGraph.Walk.edges_map, List.mem_map] at he_map
        obtain ⟨e₀, he₀, he₀_eq⟩ := he_map
        have : e₀ = s(a₁, a₂) := by
          induction e₀ using Sym2.ind with
          | _ c₁ c₂ =>
            change s(isoAll c₁, isoAll c₂) = s(some ⟨x, w₁⟩, some ⟨x, w₂⟩) at he₀_eq
            rcases Sym2.eq_iff.mp he₀_eq with ⟨h1, h2⟩ | ⟨h1, h2⟩
            · have hc1 : c₁ = a₁ := isoAll.injective (h1.trans (isoAll.apply_symm_apply _).symm)
              have hc2 : c₂ = a₂ := isoAll.injective (h2.trans (isoAll.apply_symm_apply _).symm)
              rw [hc1, hc2]
            · have hc1 : c₁ = a₂ := isoAll.injective (h1.trans (isoAll.apply_symm_apply _).symm)
              have hc2 : c₂ = a₁ := isoAll.injective (h2.trans (isoAll.apply_symm_apply _).symm)
              rw [hc1, hc2]; exact Sym2.eq_swap
        exact this ▸ he₀
      have hadh_D' := hw₁.2.2.2.2 (D'.bag a₁ ∩ D'.bag a₂) ⟨p, hp, a₁, a₂, he_p, rfl⟩
      have hbag_a1 : D'.bag a₁ = ((Dx x).bag w₁).image (φx x) := by
        let i : Fin N := ⟨a₁.1, Nat.lt_of_lt_of_eq a₁.2 (mgTD_k N Tfin Bfin)⟩
        have hi_eq : eIdx i = some ⟨x, w₁⟩ := by
          have := isoAll.apply_symm_apply (some ⟨x, w₁⟩)
          dsimp only [isoAll, mgTD_treeIso, hTfin_iso] at this; exact this
        rw [mgTD_bag N Tfin Bfin i]; change BIdx (eIdx i) = _; rw [hi_eq]
      have hbag_a2 : D'.bag a₂ = ((Dx x).bag w₂).image (φx x) := by
        let i : Fin N := ⟨a₂.1, Nat.lt_of_lt_of_eq a₂.2 (mgTD_k N Tfin Bfin)⟩
        have hi_eq : eIdx i = some ⟨x, w₂⟩ := by
          have := isoAll.apply_symm_apply (some ⟨x, w₂⟩)
          dsimp only [isoAll, mgTD_treeIso, hTfin_iso] at this; exact this
        rw [mgTD_bag N Tfin Bfin i]; change BIdx (eIdx i) = _; rw [hi_eq]
      have hcard_le : (D'.bag a₁ ∩ D'.bag a₂).card ≤ S.card := by
        rw [hbag_a1, hbag_a2, hS_eq]
        have hsub : ((Dx x).bag w₁).image (φx x) ∩ ((Dx x).bag w₂).image (φx x) ⊆
            ((Dx x).bag w₁ ∩ (Dx x).bag w₂).image (φx x) := by
          intro v hv
          obtain ⟨z₁, hz₁, hf₁⟩ := Finset.mem_image.mp (Finset.mem_inter.mp hv).1
          obtain ⟨z₂, hz₂, hf₂⟩ := Finset.mem_image.mp (Finset.mem_inter.mp hv).2
          have hz_eq : z₁ = z₂ := (hGx x).2.2.1 z₁ ((hDx x).1.2.2.2.2.1 w₁ z₁ hz₁)
            z₂ ((hDx x).1.2.2.2.2.1 w₂ z₂ hz₂) (hf₁.trans hf₂.symm)
          subst hz_eq
          exact Finset.mem_image.mpr ⟨z₁, Finset.mem_inter.mpr ⟨hz₁, hz₂⟩, hf₁⟩
        exact (Finset.card_le_card hsub).trans Finset.card_image_le
      rw [hAB'_inter_card]; omega


/-- **Korhonen, Lemma 15.8, for every decomposition of the merged shape.** If `D''` has a
well-formed list of tree edges and a bijection `f` from `MergeIdx` to its nodes that maps the bags
to `mergeBag` and the tree edges to `mergeAdj`, then `D''` is a `k`-lean tree decomposition of
`G`. -/
theorem TreeDecomp.isLean_of_mergeShape {G : Graph} {s k : ℕ} {D : TreeDecomp} {t : Fin D.k}
    (hs : k ≤ s) (hk : 1 ≤ k) (hunbr : G.IsUnbreakable s k)
    (hbig : (2 * s) ^ (k + 2) ≤ G.n)
    (hstar : D.IsBigStarLean G s k t)
    (Gx : {x : Fin D.k // x ≠ t} → Graph)
    (φx : {x : Fin D.k // x ≠ t} → ℕ → ℕ)
    (hGx : ∀ x : {x : Fin D.k // x ≠ t},
      G.IsCliqueCutGraph (D.bag x.1) ((Finset.range G.n \ D.bag x.1) ∪ (D.bag x.1 ∩ D.bag t)) (Gx x) (φx x))
    (Dx : {x : Fin D.k // x ≠ t} → TreeDecomp)
    (hDx : ∀ x : {x : Fin D.k // x ≠ t}, (Dx x).IsLean (Gx x) k)
    (rx : ∀ x : {x : Fin D.k // x ≠ t}, Fin (Dx x).k)
    (hrx : ∀ x : {x : Fin D.k // x ≠ t}, D.bag x.1 ∩ D.bag t ⊆ ((Dx x).bag (rx x)).image (φx x))
    (D'' : TreeDecomp) (hE : ∀ e ∈ D''.treeEdges, e.1 < D''.k ∧ e.2 < D''.k ∧ e.1 ≠ e.2)
    (hN : (D''.treeEdges.map fun e => s(e.1, e.2)).Nodup) (f : MergeIdx D t Dx → Fin D''.k)
    (hf : Function.Bijective f) (hbag : ∀ z, D''.bag (f z) = mergeBag D t Dx φx z)
    (hadj : ∀ z z', D''.tree.Adj (f z) (f z') ↔ mergeAdj D t Dx rx z z') :
    D''.IsLean G k := by
  obtain ⟨D', ⟨g, hg, hgbag, hgadj⟩, hD'⟩ :=
    TreeDecomp.isLean_mergeBigStar_struct hs hk hunbr hbig hstar Gx φx hGx Dx hDx rx hrx
  let eg := Equiv.ofBijective g hg
  let ef := Equiv.ofBijective f hf
  refine TreeDecomp.isLean_of_equiv hD' hE hN (eg.symm.trans ef) (fun i => ?_) (fun i j => ?_)
  · have hi : i = g (eg.symm i) := (eg.apply_symm_apply i).symm
    change D''.bag (f (eg.symm i)) = D'.bag i
    rw [hbag, hi, hgbag, ← hi]
  · have hi : i = g (eg.symm i) := (eg.apply_symm_apply i).symm
    have hj : j = g (eg.symm j) := (eg.apply_symm_apply j).symm
    change D''.tree.Adj (f (eg.symm i)) (f (eg.symm j)) ↔ D'.tree.Adj i j
    rw [hadj]
    conv_rhs => rw [hi, hj]
    rw [hgadj]

end MinorDecomp
