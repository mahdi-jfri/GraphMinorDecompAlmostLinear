module

public import MinorDecomp.Lean.Superbranch
import MinorDecomp.Wram.FastArithHook

/-!
# Closed sets of hyperedges

Korhonen runs the local algorithms of Section 7 on one torso of a stored superbranch
decomposition (Lemma 10.1, and the proof of Main Lemma 4.4).
In the store all torsos lie side by side in one hypergraph, and two torsos share no vertex. This
file gives the notion that captures this: a set `R` of hyperedges is *closed* in `G` when no
vertex lies both in a hyperedge of `R` and in a hyperedge outside `R` (`IsClosedSet`).

* `edgesIn G R` is the set of hyperedges of `G` in `R`.
* The order is additive over a closed set (`IsClosedSet.lam_add`): the boundary of `X` is the
  boundary of its part in `R` together with the boundary of its part outside `R`.
* `IsUnbreakableOn G R s k` says that the hypergraph made of the hyperedges in `R` is
  `(s, k)`-unbreakable. For `R` the set of all hyperedges this is unbreakability
  (`isUnbreakableOn_univ_iff`).
-/

@[expose] public section

namespace MinorDecomp

namespace HGraph

variable {V E : Type*} [DecidableEq V] [DecidableEq E]

/-- A set `R` of hyperedges is *closed* in `G` if a hyperedge of `G` in `R` and a hyperedge of
`G` outside `R` never share a vertex. -/
def IsClosedSet (G : HGraph V E) (R : Set E) : Prop :=
  ∀ e ∈ G.edges, ∀ f ∈ G.edges, e ∈ R → f ∉ R → Disjoint (G.inc e) (G.inc f)

omit [DecidableEq V] [DecidableEq E] in
lemma isClosedSet_univ (G : HGraph V E) : G.IsClosedSet Set.univ :=
  fun _ _ _ _ _ hf => absurd (Set.mem_univ _) hf

/-- The hyperedges of `G` in `R`. -/
noncomputable def edgesIn (G : HGraph V E) (R : Set E) : Finset E := by
  classical
  exact G.edges.filter (· ∈ R)

omit [DecidableEq V] [DecidableEq E] in
lemma mem_edgesIn {G : HGraph V E} {R : Set E} {e : E} :
    e ∈ G.edgesIn R ↔ e ∈ G.edges ∧ e ∈ R := by
  classical
  unfold edgesIn
  convert Finset.mem_filter

omit [DecidableEq V] [DecidableEq E] in
lemma edgesIn_subset (G : HGraph V E) (R : Set E) : G.edgesIn R ⊆ G.edges :=
  fun _ he => (mem_edgesIn.mp he).1

omit [DecidableEq V] [DecidableEq E] in
@[simp] lemma edgesIn_univ (G : HGraph V E) : G.edgesIn Set.univ = G.edges := by
  ext e; simp [mem_edgesIn]

omit [DecidableEq V] [DecidableEq E] in
/-- If a vertex lies in a hyperedge of `G` in a closed set `R`, then every hyperedge of `G`
that contains it is in `R`. -/
lemma IsClosedSet.mem_of_inc {G : HGraph V E} {R : Set E} (h : G.IsClosedSet R) {e f : E}
    (he : e ∈ G.edges) (hf : f ∈ G.edges) (heR : e ∈ R) {v : V} (hve : v ∈ G.inc e)
    (hvf : v ∈ G.inc f) : f ∈ R := by
  by_contra hfR
  exact Finset.disjoint_left.mp (h e he f hf heR hfR) hve hvf

omit [DecidableEq E] in
/-- The vertices of the hyperedges in `R` and of the hyperedges outside `R` are disjoint. -/
lemma IsClosedSet.disjoint_edgeVerts {G : HGraph V E} {R : Set E} (h : G.IsClosedSet R)
    {X Y : Finset E} (hX : X ⊆ G.edgesIn R) (hY : Y ⊆ G.edges) (hYR : ∀ f ∈ Y, f ∉ R) :
    Disjoint (G.edgeVerts X) (G.edgeVerts Y) := by
  rw [Finset.disjoint_left]
  intro v hvX hvY
  obtain ⟨e, heX, hve⟩ := mem_edgeVerts.mp hvX
  obtain ⟨f, hfY, hvf⟩ := mem_edgeVerts.mp hvY
  have heR := mem_edgesIn.mp (hX heX)
  exact hYR f hfY (h.mem_of_inc heR.1 (hY hfY) heR.2 hve hvf)

/-- The boundary of the part of `X` in a closed set `R` is the part of the boundary of `X` on
the vertices of `R`. -/
lemma IsClosedSet.bd_inter {G : HGraph V E} {R : Set E} (h : G.IsClosedSet R) (X : Finset E) :
    G.bd (X ∩ G.edgesIn R) = G.bd X ∩ G.edgeVerts (G.edgesIn R) := by
  ext v
  simp only [Finset.mem_inter, mem_bd, mem_edgeVerts, mem_edgesIn]
  constructor
  · rintro ⟨⟨e, ⟨heX, -, heR⟩, heG, hve⟩, ⟨f, hfG, hfn, hvf⟩⟩
    have hfR : f ∈ R := h.mem_of_inc heG hfG heR hve hvf
    exact ⟨⟨⟨e, heX, heG, hve⟩, ⟨f, hfG, fun hfX => hfn ⟨hfX, hfG, hfR⟩, hvf⟩⟩,
      ⟨e, ⟨heG, heR⟩, hve⟩⟩
  · rintro ⟨⟨⟨e, heX, heG, hve⟩, ⟨f, hfG, hfn, hvf⟩⟩, ⟨g, ⟨hgG, hgR⟩, hvg⟩⟩
    have heR : e ∈ R := h.mem_of_inc hgG heG hgR hvg hve
    have hfR : f ∈ R := h.mem_of_inc hgG hfG hgR hvg hvf
    exact ⟨⟨e, ⟨heX, heG, heR⟩, heG, hve⟩, ⟨f, hfG, fun ⟨hfX, _⟩ => hfn hfX, hvf⟩⟩

/-- The boundary of the part of `X` outside a closed set `R` is the part of the boundary of `X`
off the vertices of `R`. -/
lemma IsClosedSet.bd_sdiff {G : HGraph V E} {R : Set E} (h : G.IsClosedSet R) (X : Finset E) :
    G.bd (X \ G.edgesIn R) = G.bd X \ G.edgeVerts (G.edgesIn R) := by
  ext v
  rw [Finset.mem_sdiff, mem_bd, mem_bd]
  constructor
  · rintro ⟨⟨e, heX, heG, hve⟩, ⟨f, hfG, hfn, hvf⟩⟩
    obtain ⟨heX, heR⟩ := Finset.mem_sdiff.mp heX
    have heR' : e ∉ R := fun h' => heR (mem_edgesIn.mpr ⟨heG, h'⟩)
    have hfX : f ∉ X := by
      intro hfX
      refine hfn (Finset.mem_sdiff.mpr ⟨hfX, fun hfE => heR' ?_⟩)
      exact h.mem_of_inc hfG heG (mem_edgesIn.mp hfE).2 hvf hve
    refine ⟨⟨⟨e, heX, heG, hve⟩, ⟨f, hfG, hfX, hvf⟩⟩, fun hv => ?_⟩
    obtain ⟨g, hgE, hvg⟩ := mem_edgeVerts.mp hv
    obtain ⟨hgG, hgR⟩ := mem_edgesIn.mp hgE
    exact heR' (h.mem_of_inc hgG heG hgR hvg hve)
  · rintro ⟨⟨⟨e, heX, heG, hve⟩, ⟨f, hfG, hfn, hvf⟩⟩, hno⟩
    have heR : e ∉ G.edgesIn R := fun heE => hno (mem_edgeVerts.mpr ⟨e, heE, hve⟩)
    exact ⟨⟨e, Finset.mem_sdiff.mpr ⟨heX, heR⟩, heG, hve⟩,
      ⟨f, hfG, fun hf => hfn (Finset.mem_sdiff.mp hf).1, hvf⟩⟩

/-- **The order is additive over a closed set.** -/
theorem IsClosedSet.lam_add {G : HGraph V E} {R : Set E} (h : G.IsClosedSet R) (X : Finset E) :
    G.lam X = G.lam (X ∩ G.edgesIn R) + G.lam (X \ G.edgesIn R) := by
  unfold lam
  rw [h.bd_inter, h.bd_sdiff]
  exact (Finset.card_inter_add_card_sdiff _ _).symm

lemma IsClosedSet.lam_inter_le {G : HGraph V E} {R : Set E} (h : G.IsClosedSet R)
    (X : Finset E) : G.lam (X ∩ G.edgesIn R) ≤ G.lam X := by
  rw [h.lam_add X]; omega

/-- A closed set has no boundary. -/
lemma IsClosedSet.lam_edgesIn {G : HGraph V E} {R : Set E} (h : G.IsClosedSet R) :
    G.lam (G.edgesIn R) = 0 := by
  unfold lam
  rw [Finset.card_eq_zero]
  ext v
  simp only [Finset.notMem_empty, iff_false]
  intro hv
  rw [bd_eq_inter _ (G.edgesIn_subset R)] at hv
  have hd := h.disjoint_edgeVerts (X := G.edgesIn R) (Y := G.compl (G.edgesIn R)) le_rfl
    (G.compl_subset _) fun f hf hfR => (mem_compl.mp hf).2 (mem_edgesIn.mpr ⟨(mem_compl.mp hf).1, hfR⟩)
  exact Finset.disjoint_left.mp hd (Finset.mem_inter.mp hv).1 (Finset.mem_inter.mp hv).2

/-- The hyperedges outside a closed set have no boundary. -/
lemma IsClosedSet.lam_out {G : HGraph V E} {R : Set E} (h : G.IsClosedSet R) :
    G.lam (G.edges \ G.edgesIn R) = 0 := by
  rw [show G.edges \ G.edgesIn R = G.compl (G.edgesIn R) from rfl, lam_compl, h.lam_edgesIn]

/-! ## Unbreakability on a closed set -/

/-- The hypergraph made of the hyperedges of `G` in `R` is `(s, k)`-unbreakable: no separation of
it of order `< k` has `s` or more vertices on both sides. For a closed set `R`, the order of a set
of hyperedges in `R` is the same in `G` and in this hypergraph. -/
def IsUnbreakableOn (G : HGraph V E) (R : Set E) (s k : ℕ) : Prop :=
  ∀ B ⊆ G.edgesIn R, G.lam B < k →
    (G.edgeVerts B).card < s ∨ (G.edgeVerts (G.edgesIn R \ B)).card < s

omit [DecidableEq V] in
lemma compl_eq_edgesIn_univ_sdiff (G : HGraph V E) (B : Finset E) :
    G.compl B = G.edgesIn Set.univ \ B := by
  rw [edgesIn_univ]; rfl

/-- An `(s, k)`-unbreakable hypergraph is `(s, k)`-unbreakable on the set of all hyperedges. -/
lemma IsUnbreakable.unbreakableOn_univ {G : HGraph V E} {s k : ℕ} (h : G.IsUnbreakable s k) :
    G.IsUnbreakableOn Set.univ s k := by
  intro B hB hlam
  rw [edgesIn_univ] at hB
  rcases h B hB hlam with h1 | h2
  · left; rwa [Finset.inter_eq_left.mpr (G.edgeVerts_subset_verts hB)] at h1
  · right
    rwa [Finset.inter_eq_left.mpr (G.edgeVerts_subset_verts (G.compl_subset B)),
      compl_eq_edgesIn_univ_sdiff] at h2

/-- Unbreakability on the set of all hyperedges is unbreakability. -/
lemma isUnbreakableOn_univ_iff {G : HGraph V E} {s k : ℕ} :
    G.IsUnbreakableOn Set.univ s k ↔ G.IsUnbreakable s k := by
  refine ⟨fun h B hB hlam => ?_, IsUnbreakable.unbreakableOn_univ⟩
  rcases h B (by rwa [edgesIn_univ]) hlam with h1 | h2
  · left; rwa [Finset.inter_eq_left.mpr (G.edgeVerts_subset_verts hB)]
  · right
    rwa [Finset.inter_eq_left.mpr (G.edgeVerts_subset_verts (G.compl_subset B)),
      compl_eq_edgesIn_univ_sdiff]

end HGraph

end MinorDecomp
