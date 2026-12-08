module

public import MinorDecomp.Folio.Gluing
import MinorDecomp.Wram.FastArithHook

/-!
# Lemma 14.2: Replacement along an attachment set

This file proves the mathematical part of Lemma 14.2 ("Replacement along an attachment set", Section
14) of M. Hajiaghayi and M. JafariRaviz, *Graph Minor Decomposition in Almost-Linear Time* (version
of November 27, 2026):

> **Lemma 14.2 (Replacement along an attachment set).** Let subgraphs be joined to a common graph
> along specified attachment sets, with disjoint interiors. Replacing each subgraph by one that
> realizes the same disjoint terminal partitions on its attachment set preserves every family of
> disjoint connected sets such that each connected set contains at least one prescribed terminal
> and every prescribed terminal lies in the common graph. Given the local realizations, such a
> family lifts in linear time at fixed attachment size.

## Proof outline (following)

By symmetry, it suffices to lift a model `M₁` of a global row `R` in the first assembly `G₁` to a
model `M₂` in the second assembly `G₂`:

1. Restrict each global branch `M₁.branch u` to each piece `P₁ i` and decompose it into its
   connected components `K` inside `P₁ i`.
2. Show that any component `K` missing all terminals of `P₁ i` consists solely of private vertices
   of `P₁ i` and therefore forms the entire global branch `M₁.branch u`; since `X ⊆ C.verts`, that
   branch is unnamed (`R.label u = ∅`), and at most one such component can come from each unnamed
   global branch. Hence at most `R.detail` components lack terminal labels.
3. Form a local row `localRow A₁ M₁ i` on `ports i` whose vertices are all such components `(u, K)`
   together with singleton padding vertices for unused terminals, with edges recording all joins
   supplied by `P₁ i` between distinct global branches. Its detail is at most `R.detail`, and if
   `R` is a terminal partition then `localRow A₁ M₁ i` is also a terminal partition.
4. `M₁` immediately supplies a model of `localRow A₁ M₁ i` in `P₁ i`; equality of detail-`d` folios
   (or terminal folios) yields a model `N i` in `P₂ i`.
5. Drop the padding and glue each `N i`'s branches along equal terminals with
   `M₁.branch u ∩ C.verts` to form `M₂.branch u` in `G₂`. Verify vertex containment, exact
   intersection with `C.verts` and `X`, disjointness, joins, and branch connectivity.

The algorithmic lifting sentence at the end of Lemma 14.2 ("A model in the assembly lifts by one
local read per used piece, in linear time outside the reads at fixed arity and detail") is not
treated in this file.
-/

public section

namespace MinorDecomp

section ExchangeHelpers

private lemma reachable_map_induce {G H : SimpleGraph ℕ} {S T : Finset ℕ}
    (f : ℕ → ℕ)
    (hf_mem : ∀ v ∈ S, f v ∈ T)
    (hf_adj : ∀ a ∈ S, ∀ b ∈ S, G.Adj a b → H.Adj (f a) (f b))
    {a b : (S : Set ℕ)}
    (hr : (G.induce (S : Set ℕ)).Reachable a b) :
    (H.induce (T : Set ℕ)).Reachable ⟨f a.1, hf_mem a.1 a.2⟩ ⟨f b.1, hf_mem b.1 b.2⟩ := by
  rcases hr with ⟨w⟩
  induction w with
  | nil => exact SimpleGraph.Reachable.refl _
  | @cons u v w hadj _ ih =>
    have hadj' : (H.induce (T : Set ℕ)).Adj ⟨f u.1, hf_mem u.1 u.2⟩ ⟨f v.1, hf_mem v.1 v.2⟩ :=
      hf_adj u.1 u.2 v.1 v.2 hadj
    exact SimpleGraph.Reachable.trans hadj'.reachable ih

variable {ι : Type} {G₁ G₂ : Graph} {C : Context}
  {ports : ι → Finset ℕ} {P₁ P₂ : ∀ i : ι, Piece (ports i)}
  (A₁ : Assembly G₁ C ports P₁)
  {X : Finset ℕ} {R : Row X} (M₁ : RowModel G₁ R)

/-- Vertices of piece `P₁ i` that belong to global branch `M₁.branch u`. -/
private noncomputable def pieceBranchVerts (i : ι) (u : Fin R.n) : Finset ℕ :=
  letI := Classical.propDecidable
  (Finset.range (P₁ i).graph.n).filter fun v => A₁.emb i v ∈ M₁.branch u

private lemma mem_pieceBranchVerts {i : ι} {u : Fin R.n} {v : ℕ} :
    v ∈ pieceBranchVerts A₁ M₁ i u ↔ v < (P₁ i).graph.n ∧ A₁.emb i v ∈ M₁.branch u := by
  classical
  simp [pieceBranchVerts]

/-- The induced subgraph of `P₁ i` on `pieceBranchVerts A₁ M₁ i u`. -/
private noncomputable abbrev pieceBranchGraph (i : ι) (u : Fin R.n) :
    SimpleGraph (pieceBranchVerts A₁ M₁ i u : Set ℕ) :=
  (P₁ i).graph.adj.induce (pieceBranchVerts A₁ M₁ i u : Set ℕ)

/-- Connected components of global branch `u` restricted to piece `P₁ i`. -/
private noncomputable abbrev LocalComp (i : ι) (u : Fin R.n) : Type :=
  (pieceBranchGraph A₁ M₁ i u).ConnectedComponent

/-- The vertex set (in `P₁ i`) of a local connected component `K`. -/
private noncomputable def compVerts {i : ι} {u : Fin R.n} (K : LocalComp A₁ M₁ i u) : Finset ℕ :=
  letI := Classical.propDecidable
  (pieceBranchVerts A₁ M₁ i u).filter fun v =>
    ∃ hv : v ∈ pieceBranchVerts A₁ M₁ i u,
      (pieceBranchGraph A₁ M₁ i u).connectedComponentMk ⟨v, hv⟩ = K

private lemma mem_compVerts {i : ι} {u : Fin R.n} {K : LocalComp A₁ M₁ i u} {v : ℕ} :
    v ∈ compVerts A₁ M₁ K ↔
      ∃ hv : v ∈ pieceBranchVerts A₁ M₁ i u,
        (pieceBranchGraph A₁ M₁ i u).connectedComponentMk ⟨v, hv⟩ = K := by
  classical
  simp only [compVerts, Finset.mem_filter, and_iff_right_iff_imp]
  rintro ⟨hv, _⟩
  exact hv

private lemma compVerts_subset {i : ι} {u : Fin R.n} (K : LocalComp A₁ M₁ i u) :
    compVerts A₁ M₁ K ⊆ pieceBranchVerts A₁ M₁ i u := by
  intro v hv
  exact ((mem_compVerts A₁ M₁).1 hv).1

private lemma compVerts_lt {i : ι} {u : Fin R.n} {K : LocalComp A₁ M₁ i u} {v : ℕ}
    (hv : v ∈ compVerts A₁ M₁ K) : v < (P₁ i).graph.n :=
  ((mem_pieceBranchVerts A₁ M₁).1 (compVerts_subset A₁ M₁ K hv)).1

private lemma compVerts_emb_mem {i : ι} {u : Fin R.n} {K : LocalComp A₁ M₁ i u} {v : ℕ}
    (hv : v ∈ compVerts A₁ M₁ K) : A₁.emb i v ∈ M₁.branch u :=
  ((mem_pieceBranchVerts A₁ M₁).1 (compVerts_subset A₁ M₁ K hv)).2

private lemma compVerts_nonempty {i : ι} {u : Fin R.n} (K : LocalComp A₁ M₁ i u) :
    (compVerts A₁ M₁ K).Nonempty := by
  rcases K.exists_rep with ⟨⟨v, hv⟩, hmk⟩
  exact ⟨v, (mem_compVerts A₁ M₁).2 ⟨hv, hmk⟩⟩

private lemma compVerts_connected {i : ι} {u : Fin R.n} (K : LocalComp A₁ M₁ i u) :
    (P₁ i).graph.IsConnectedSet (compVerts A₁ M₁ K) := by
  rcases compVerts_nonempty A₁ M₁ K with ⟨v₀, hv₀⟩
  have : Nonempty (compVerts A₁ M₁ K : Set ℕ) := ⟨⟨v₀, hv₀⟩⟩
  refine ⟨fun a b => ?_⟩
  rcases (mem_compVerts A₁ M₁).1 a.2 with ⟨ha, hKa⟩
  rcases (mem_compVerts A₁ M₁).1 b.2 with ⟨hb, hKb⟩
  have hr : (pieceBranchGraph A₁ M₁ i u).Reachable ⟨a.1, ha⟩ ⟨b.1, hb⟩ :=
    SimpleGraph.ConnectedComponent.exact (hKa.trans hKb.symm)
  rcases hr with ⟨w⟩
  suffices h : ∀ {x y : (pieceBranchVerts A₁ M₁ i u : Set ℕ)}
      (p : (pieceBranchGraph A₁ M₁ i u).Walk x y)
      (hx : (pieceBranchGraph A₁ M₁ i u).connectedComponentMk x = K),
      ( (P₁ i).graph.adj.induce (compVerts A₁ M₁ K : Set ℕ) ).Reachable
        ⟨x.1, (mem_compVerts A₁ M₁).2 ⟨x.2, hx⟩⟩
        ⟨y.1, (mem_compVerts A₁ M₁).2 ⟨y.2,
          (SimpleGraph.ConnectedComponent.sound p.reachable).symm.trans hx⟩⟩ by
    have hres := h w hKa
    exact hres
  intro x y p
  induction p with
  | nil =>
    intro hx
    exact SimpleGraph.Reachable.refl _
  | @cons x₁ x₂ x₃ hadj rest ih =>
    intro hx₁
    have hx₂ : (pieceBranchGraph A₁ M₁ i u).connectedComponentMk x₂ = K :=
      (SimpleGraph.ConnectedComponent.connectedComponentMk_eq_of_adj hadj).symm.trans hx₁
    have hstep : ((P₁ i).graph.adj.induce (compVerts A₁ M₁ K : Set ℕ)).Adj
        ⟨x₁.1, (mem_compVerts A₁ M₁).2 ⟨x₁.2, hx₁⟩⟩
        ⟨x₂.1, (mem_compVerts A₁ M₁).2 ⟨x₂.2, hx₂⟩⟩ := hadj
    exact SimpleGraph.Reachable.trans hstep.reachable (ih hx₂)

private lemma compVerts_disjoint_of_ne {i : ι} {u₁ u₂ : Fin R.n}
    {K₁ : LocalComp A₁ M₁ i u₁} {K₂ : LocalComp A₁ M₁ i u₂}
    (hne : (⟨u₁, K₁⟩ : Σ u, LocalComp A₁ M₁ i u) ≠ ⟨u₂, K₂⟩) :
    Disjoint (compVerts A₁ M₁ K₁) (compVerts A₁ M₁ K₂) := by
  rw [Finset.disjoint_left]
  intro v hv₁ hv₂
  by_cases hu : u₁ = u₂
  · subst hu
    rcases (mem_compVerts A₁ M₁).1 hv₁ with ⟨hv', h1⟩
    rcases (mem_compVerts A₁ M₁).1 hv₂ with ⟨hv'', h2⟩
    have hK : K₁ = K₂ := h1.symm.trans h2
    exact hne (by subst hK; rfl)
  · exact Finset.disjoint_left.1 (M₁.branch_disjoint u₁ u₂ hu)
      (compVerts_emb_mem A₁ M₁ hv₁) (compVerts_emb_mem A₁ M₁ hv₂)

/-- Key structural step (Lemma 14.2): if a connected component `K` of branch `u`
in piece `P₁ i` misses all terminals of `P₁ i`, then `A₁.emb i '' K` is the entire global branch
`M₁.branch u`, disjoint from `C.verts`. -/
private lemma port_missing_comp_covers_branch {i : ι} {u : Fin R.n}
    {K : LocalComp A₁ M₁ i u}
    (hmiss : ∀ p ∈ ports i, (P₁ i).portVert p ∉ compVerts A₁ M₁ K) :
    (∀ v ∈ compVerts A₁ M₁ K, A₁.emb i v ∉ C.verts) ∧
    (∀ w ∈ M₁.branch u, ∃ v ∈ compVerts A₁ M₁ K, A₁.emb i v = w) := by
  have hpriv : ∀ v ∈ compVerts A₁ M₁ K, A₁.emb i v ∉ C.verts := by
    intro v hv hctx
    rcases (A₁.emb_mem_ctx i v (compVerts_lt A₁ M₁ hv)).1 hctx with ⟨p, hpi, rfl⟩
    exact hmiss p hpi hv
  refine ⟨hpriv, fun w hw => ?_⟩
  rcases compVerts_nonempty A₁ M₁ K with ⟨v₀, hv₀⟩
  have hw₀ : A₁.emb i v₀ ∈ M₁.branch u := compVerts_emb_mem A₁ M₁ hv₀
  have hr : (G₁.adj.induce (M₁.branch u : Set ℕ)).Reachable ⟨A₁.emb i v₀, hw₀⟩ ⟨w, hw⟩ :=
    (M₁.branch_connected u).preconnected ⟨A₁.emb i v₀, hw₀⟩ ⟨w, hw⟩
  rcases hr with ⟨walk⟩
  suffices h : ∀ {x y : (M₁.branch u : Set ℕ)}
      (_ : (G₁.adj.induce (M₁.branch u : Set ℕ)).Walk x y),
      (∃ v ∈ compVerts A₁ M₁ K, A₁.emb i v = x.1) →
      ∃ v ∈ compVerts A₁ M₁ K, A₁.emb i v = y.1 from
    h walk ⟨v₀, hv₀, rfl⟩
  intro x y walk
  induction walk with
  | nil => exact id
  | @cons x₁ x₂ x₃ hadj rest ih =>
    rintro ⟨v₁, hv₁, hxv₁⟩
    have hv₁_lt : v₁ < (P₁ i).graph.n := compVerts_lt A₁ M₁ hv₁
    have hpriv₁ : A₁.emb i v₁ ∉ C.verts := hpriv v₁ hv₁
    have hadj₁ : G₁.adj.Adj (A₁.emb i v₁) x₂.1 := hxv₁.symm ▸ hadj
    rcases A₁.private_adj_from_piece hv₁_lt hpriv₁ hadj₁ with ⟨v₂, hv₂_lt, hv₂_eq, hadjP⟩
    have hv₂_mem : v₂ ∈ pieceBranchVerts A₁ M₁ i u :=
      (mem_pieceBranchVerts A₁ M₁).2 ⟨hv₂_lt, hv₂_eq.symm ▸ x₂.2⟩
    rcases (mem_compVerts A₁ M₁).1 hv₁ with ⟨hv₁_mem, hK₁⟩
    have hK₂ : (pieceBranchGraph A₁ M₁ i u).connectedComponentMk ⟨v₂, hv₂_mem⟩ = K :=
      (SimpleGraph.ConnectedComponent.connectedComponentMk_eq_of_adj
        (G := pieceBranchGraph A₁ M₁ i u) (v := ⟨v₁, hv₁_mem⟩) (w := ⟨v₂, hv₂_mem⟩)
        hadjP).symm.trans hK₁
    exact ih ⟨v₂, (mem_compVerts A₁ M₁).2 ⟨hv₂_mem, hK₂⟩, hv₂_eq⟩

/-- The vertex type of the local row for piece `i`: all restricted branch components `(u, K)`
together with singleton padding vertices for unused terminals of `P₁ i`. -/
private abbrev LocalVert (i : ι) : Type :=
  (Σ u : Fin R.n, LocalComp A₁ M₁ i u) ⊕
    {p : ℕ // p ∈ ports i ∧ ∀ u : Fin R.n, p ∉ M₁.branch u}

private noncomputable instance instFintypeLocalComp (i : ι) (u : Fin R.n) :
    Fintype (LocalComp A₁ M₁ i u) := by
  classical
  exact Fintype.ofSurjective (pieceBranchGraph A₁ M₁ i u).connectedComponentMk
    fun c => c.exists_rep

private noncomputable instance instFintypeUnused (i : ι) :
    Fintype {p : ℕ // p ∈ ports i ∧ ∀ u : Fin R.n, p ∉ M₁.branch u} := by
  classical
  exact Fintype.subtype ((ports i).filter fun p => ∀ u : Fin R.n, p ∉ M₁.branch u)
    (fun p => by simp)

private noncomputable instance instFintypeLocalVert (i : ι) :
    Fintype (LocalVert A₁ M₁ i) := by
  letI := instFintypeLocalComp A₁ M₁ i
  letI := instFintypeUnused (ports := ports) M₁ i
  infer_instance

/-- Enumeration of the local row's vertices as `Fin n`. -/
private noncomputable def localEquiv (i : ι) :
    LocalVert A₁ M₁ i ≃ Fin (@Fintype.card (LocalVert A₁ M₁ i) (instFintypeLocalVert A₁ M₁ i)) :=
  @Fintype.equivFin (LocalVert A₁ M₁ i) (instFintypeLocalVert A₁ M₁ i)

/-- The local row on `ports i` induced by `M₁` in piece `P₁ i` (Lemma 14.2:
"Put those parts in a local row, include all supplied joins and pad unused terminals by
singletons"). -/
private noncomputable def localRow (i : ι) : Row (ports i) :=
  letI := Classical.propDecidable
  let e := localEquiv A₁ M₁ i
  { n := @Fintype.card (LocalVert A₁ M₁ i) (instFintypeLocalVert A₁ M₁ i)
    graph :=
      { Adj := fun x y =>
          match e.symm x, e.symm y with
          | Sum.inl ⟨u₁, K₁⟩, Sum.inl ⟨u₂, K₂⟩ =>
              R.graph.Adj u₁ u₂ ∧
                ∃ a ∈ compVerts A₁ M₁ K₁, ∃ b ∈ compVerts A₁ M₁ K₂, (P₁ i).graph.adj.Adj a b
          | _, _ => False
        symm := ⟨fun x y h => by
          cases hx : e.symm x <;> cases hy : e.symm y <;> simp only [hx, hy] at h ⊢
          · rcases h with ⟨hadj, a, ha, b, hb, hab⟩
            exact ⟨hadj.symm, b, hb, a, ha, hab.symm⟩⟩
        loopless := ⟨fun x h => by
          cases hx : e.symm x <;> simp only [hx] at h
          · exact R.graph.loopless.irrefl _ h.1⟩ }
    label := fun x =>
      match e.symm x with
      | Sum.inl ⟨_, K⟩ => (ports i).filter fun p => (P₁ i).portVert p ∈ compVerts A₁ M₁ K
      | Sum.inr p => {p.1}
    label_subset := fun x => by
      cases hx : e.symm x with
      | inl s =>
        simp only
        exact Finset.filter_subset _ _
      | inr p =>
        simp only
        exact Finset.singleton_subset_iff.2 p.2.1
    label_disjoint := fun x y hxy => by
      have hsymm : e.symm x ≠ e.symm y := fun h => hxy (e.symm.injective h)
      cases hx : e.symm x with
      | inl s₁ =>
        cases hy : e.symm y with
        | inl s₂ =>
          simp only
          rw [Finset.disjoint_left]
          intro p hp₁ hp₂
          have h1 : (P₁ i).portVert p ∈ compVerts A₁ M₁ s₁.2 := (Finset.mem_filter.1 hp₁).2
          have h2 : (P₁ i).portVert p ∈ compVerts A₁ M₁ s₂.2 := (Finset.mem_filter.1 hp₂).2
          have hsne : s₁ ≠ s₂ := fun h => hsymm (by rw [hx, hy, h])
          exact Finset.disjoint_left.1 (compVerts_disjoint_of_ne A₁ M₁ hsne) h1 h2
        | inr p₂ =>
          simp only
          rw [Finset.disjoint_singleton_right]
          intro hp
          have hv : (P₁ i).portVert p₂.1 ∈ compVerts A₁ M₁ s₁.2 := (Finset.mem_filter.1 hp).2
          have hmem : A₁.emb i ((P₁ i).portVert p₂.1) ∈ M₁.branch s₁.1 :=
            compVerts_emb_mem A₁ M₁ hv
          rw [A₁.emb_port i p₂.1 p₂.2.1] at hmem
          exact p₂.2.2 s₁.1 hmem
      | inr p₁ =>
        cases hy : e.symm y with
        | inl s₂ =>
          simp only
          rw [Finset.disjoint_singleton_left]
          intro hp
          have hv : (P₁ i).portVert p₁.1 ∈ compVerts A₁ M₁ s₂.2 := (Finset.mem_filter.1 hp).2
          have hmem : A₁.emb i ((P₁ i).portVert p₁.1) ∈ M₁.branch s₂.1 :=
            compVerts_emb_mem A₁ M₁ hv
          rw [A₁.emb_port i p₁.1 p₁.2.1] at hmem
          exact p₁.2.2 s₂.1 hmem
        | inr p₂ =>
          simp only
          rw [Finset.disjoint_singleton]
          intro h
          exact hsymm (by rw [hx, hy]; exact congrArg Sum.inr (Subtype.ext h)) }

/-- The detail of `localRow A₁ M₁ i` is at most `R.detail` (Lemma 14.2:
"A connected part missing the terminals is a whole unnamed global branch, so at most `d` parts lack
labels"). -/
private lemma localRow_detail_le (hX : X ⊆ C.verts) (i : ι) :
    (localRow A₁ M₁ i).detail ≤ R.detail := by
  classical
  let e := localEquiv A₁ M₁ i
  let S := Finset.univ.filter fun x : Fin (localRow A₁ M₁ i).n => (localRow A₁ M₁ i).label x = ∅
  let T := Finset.univ.filter fun u : Fin R.n => R.label u = ∅
  change S.card ≤ T.card
  -- Every empty-labeled vertex of `localRow` is a component `(u, K)` with `R.label u = ∅`.
  have hS_inl : ∀ x ∈ S, ∃ s : Σ u : Fin R.n, LocalComp A₁ M₁ i u, e.symm x = Sum.inl s := by
    intro x hx
    have hlab : (localRow A₁ M₁ i).label x = ∅ := (Finset.mem_filter.1 hx).2
    cases h : e.symm x with
    | inl s => exact ⟨s, rfl⟩
    | inr p =>
      simp only [localRow, e, h] at hlab
      exact absurd hlab (Finset.singleton_ne_empty _)
  by_cases hR0 : R.n = 0
  · have hS0 : S = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro x hx
      rcases hS_inl x hx with ⟨⟨u, _⟩, _⟩
      exact absurd u.2 (by omega)
    rw [hS0, Finset.card_empty]
    exact Nat.zero_le _
  · have hRpos : 0 < R.n := Nat.pos_of_ne_zero hR0
    let g : Fin (localRow A₁ M₁ i).n → Fin R.n := fun x =>
      match e.symm x with
      | Sum.inl ⟨u, _⟩ => u
      | Sum.inr _ => ⟨0, hRpos⟩
    refine Finset.card_le_card_of_injOn g ?_ ?_
    · intro x hx
      rcases hS_inl x hx with ⟨⟨u, K⟩, hx_eq⟩
      have hlab : (localRow A₁ M₁ i).label x = ∅ := (Finset.mem_filter.1 hx).2
      have hmiss : ∀ p ∈ ports i, (P₁ i).portVert p ∉ compVerts A₁ M₁ K := by
        intro p hpi hmem
        have hp : p ∈ (localRow A₁ M₁ i).label x := by
          simp only [localRow, e, hx_eq, Finset.mem_filter]
          exact ⟨hpi, hmem⟩
        rw [hlab] at hp
        exact Finset.notMem_empty p hp
      have ⟨hpriv, hcov⟩ := port_missing_comp_covers_branch A₁ M₁ hmiss
      have hgu : g x = u := by simp [g, e, hx_eq]
      rw [Finset.mem_coe, hgu]
      simp only [T, Finset.mem_filter, Finset.mem_univ, true_and]
      rw [← M₁.branch_inter_names u, Finset.eq_empty_iff_forall_notMem]
      intro w hw
      rcases Finset.mem_inter.1 hw with ⟨hwb, hwX⟩
      rcases hcov w hwb with ⟨v, hv, rfl⟩
      exact hpriv v hv (hX hwX)
    · intro x₁ hx₁ x₂ hx₂ hg
      rcases hS_inl x₁ hx₁ with ⟨⟨u₁, K₁⟩, hx₁_eq⟩
      rcases hS_inl x₂ hx₂ with ⟨⟨u₂, K₂⟩, hx₂_eq⟩
      have hu : u₁ = u₂ := by simpa [g, e, hx₁_eq, hx₂_eq] using hg
      subst hu
      have hlab₁ : (localRow A₁ M₁ i).label x₁ = ∅ := (Finset.mem_filter.1 hx₁).2
      have hmiss₁ : ∀ p ∈ ports i, (P₁ i).portVert p ∉ compVerts A₁ M₁ K₁ := by
        intro p hpi hmem
        have hp : p ∈ (localRow A₁ M₁ i).label x₁ := by
          simp only [localRow, e, hx₁_eq, Finset.mem_filter]
          exact ⟨hpi, hmem⟩
        rw [hlab₁] at hp
        exact Finset.notMem_empty p hp
      have ⟨_, hcov₁⟩ := port_missing_comp_covers_branch A₁ M₁ hmiss₁
      rcases compVerts_nonempty A₁ M₁ K₂ with ⟨v₂, hv₂⟩
      rcases hcov₁ (A₁.emb i v₂) (compVerts_emb_mem A₁ M₁ hv₂) with ⟨v₁, hv₁, heq⟩
      have hv_eq : v₁ = v₂ := A₁.emb_inj i (compVerts_lt A₁ M₁ hv₁) (compVerts_lt A₁ M₁ hv₂) heq
      subst hv_eq
      rcases (mem_compVerts A₁ M₁).1 hv₁ with ⟨_, hK₁⟩
      rcases (mem_compVerts A₁ M₁).1 hv₂ with ⟨_, hK₂⟩
      have hK : K₁ = K₂ := hK₁.symm.trans hK₂
      subst hK
      exact e.symm.injective (hx₁_eq.trans hx₂_eq.symm)

/-- When the global row `R` is a terminal partition, every local row `localRow A₁ M₁ i` is also a
terminal partition (Lemma 14.2: "For partitions every part meets a terminal and there are no
joins"). -/
private lemma localRow_isTerminalPartition (hX : X ⊆ C.verts)
    (hR : R.IsTerminalPartition) (i : ι) :
    (localRow A₁ M₁ i).IsTerminalPartition := by
  refine ⟨?_, ?_⟩
  · ext x y
    simp only [SimpleGraph.bot_adj, iff_false]
    intro hadj
    change match (localEquiv A₁ M₁ i).symm x, (localEquiv A₁ M₁ i).symm y with
      | Sum.inl ⟨u₁, K₁⟩, Sum.inl ⟨u₂, K₂⟩ =>
          R.graph.Adj u₁ u₂ ∧
            ∃ a ∈ compVerts A₁ M₁ K₁, ∃ b ∈ compVerts A₁ M₁ K₂, (P₁ i).graph.adj.Adj a b
      | _, _ => False at hadj
    cases hx : (localEquiv A₁ M₁ i).symm x <;>
      cases hy : (localEquiv A₁ M₁ i).symm y <;>
      simp only [hx, hy] at hadj
    · have h1 := hadj.1
      rw [hR.1] at h1
      exact h1
  · have hle := localRow_detail_le A₁ M₁ hX i
    have h0 := hR.2
    omega

/-- `M₁` immediately supplies a model of `localRow A₁ M₁ i` in piece `P₁ i`. -/
private lemma localRow_hasModel_P1 (i : ι) :
    ((localRow A₁ M₁ i).map (P₁ i).portVert (P₁ i).portVert_inj).HasModel (P₁ i).graph := by
  classical
  let e := localEquiv A₁ M₁ i
  refine ⟨RowModel.mkOfAdj
    (branch := fun x =>
      match e.symm x with
      | Sum.inl ⟨_, K⟩ => compVerts A₁ M₁ K
      | Sum.inr p => {(P₁ i).portVert p.1})
    (branch_subset := fun x v hv => by
      cases hx : e.symm x with
      | inl s =>
        simp only [hx] at hv
        exact compVerts_lt A₁ M₁ hv
      | inr p =>
        simp only [hx, Finset.mem_singleton] at hv
        subst hv
        exact (P₁ i).portVert_lt p.1 p.2.1)
    (branch_connected := fun x => by
      cases hx : e.symm x with
      | inl s =>
        exact compVerts_connected A₁ M₁ s.2
      | inr p =>
        have : Nonempty (({(P₁ i).portVert p.1} : Finset ℕ) : Set ℕ) :=
          ⟨⟨(P₁ i).portVert p.1, by simp⟩⟩
        refine ⟨fun a b => ?_⟩
        have ha : a.1 = (P₁ i).portVert p.1 := by simpa using a.2
        have hb : b.1 = (P₁ i).portVert p.1 := by simpa using b.2
        have : a = b := Subtype.ext (ha.trans hb.symm)
        subst this
        exact SimpleGraph.Reachable.refl a)
    (branch_disjoint := fun x y hxy => by
      have hsymm : e.symm x ≠ e.symm y := fun h => hxy (e.symm.injective h)
      cases hx : e.symm x with
      | inl s₁ =>
        cases hy : e.symm y with
        | inl s₂ =>
          exact compVerts_disjoint_of_ne A₁ M₁ fun h => by
            have h' : s₁ = s₂ := h
            exact hsymm (by rw [hx, hy, h'])
        | inr p₂ =>
          simp only [Finset.disjoint_singleton_right]
          intro hmem
          have hb := compVerts_emb_mem A₁ M₁ hmem
          rw [A₁.emb_port i p₂.1 p₂.2.1] at hb
          exact p₂.2.2 s₁.1 hb
      | inr p₁ =>
        cases hy : e.symm y with
        | inl s₂ =>
          simp only [Finset.disjoint_singleton_left]
          intro hmem
          have hb := compVerts_emb_mem A₁ M₁ hmem
          rw [A₁.emb_port i p₁.1 p₁.2.1] at hb
          exact p₁.2.2 s₂.1 hb
        | inr p₂ =>
          simp only [Finset.disjoint_singleton]
          intro h
          have heq : p₁.1 = p₂.1 := (P₁ i).portVert_inj p₁.2.1 p₂.2.1 h
          exact hsymm (by rw [hx, hy]; exact congrArg Sum.inr (Subtype.ext heq)))
    (branch_inter_names := fun x => by
      cases hx : e.symm x with
      | inl s =>
        simp only [hx, Row.map, localRow, e]
        ext v
        simp only [Finset.mem_inter, Finset.mem_image, Finset.mem_filter]
        constructor
        · rintro ⟨hv, p, hpi, rfl⟩
          exact ⟨p, ⟨hpi, hv⟩, rfl⟩
        · rintro ⟨p, ⟨hpi, hv⟩, rfl⟩
          exact ⟨hv, p, hpi, rfl⟩
      | inr p =>
        simp only [hx, Row.map, localRow, e, Finset.image_singleton]
        exact Finset.inter_eq_left.2
          (Finset.singleton_subset_iff.2 (Finset.mem_image_of_mem _ p.2.1)))
    (has_adj := fun x y hadj => by
      change match e.symm x, e.symm y with
        | Sum.inl ⟨u₁, K₁⟩, Sum.inl ⟨u₂, K₂⟩ =>
            R.graph.Adj u₁ u₂ ∧
              ∃ a ∈ compVerts A₁ M₁ K₁, ∃ b ∈ compVerts A₁ M₁ K₂, (P₁ i).graph.adj.Adj a b
        | _, _ => False at hadj
      cases hx : e.symm x <;> cases hy : e.symm y <;> simp only [hx, hy] at hadj ⊢
      · exact hadj.2)⟩

/-- Core lifting step of Lemma 14.2: given a model `N i` of each local row `localRow A₁ M₁ i` in
piece `P₂ i`, glue their non-padding branches along equal terminals with `M₁.branch u ∩ C.verts` to
obtain a model of `R` in `G₂`. -/
private lemma lift_model_from_local
    (A₂ : Assembly G₂ C ports P₂) (hX : X ⊆ C.verts)
    (hlocal : ∀ i : ι,
      ((localRow A₁ M₁ i).map (P₂ i).portVert (P₂ i).portVert_inj).HasModel (P₂ i).graph) :
    R.HasModel G₂ := by
  classical
  let N : ∀ i : ι, RowModel (P₂ i).graph
      ((localRow A₁ M₁ i).map (P₂ i).portVert (P₂ i).portVert_inj) :=
    fun i => Classical.choice (hlocal i)
  let newPart : ∀ (i : ι) (u : Fin R.n), LocalComp A₁ M₁ i u → Finset ℕ :=
    fun i u K => (N i).branch (localEquiv A₁ M₁ i (Sum.inl ⟨u, K⟩))
  -- Terminal membership in `newPart i u K` matches terminal membership in `compVerts A₁ M₁ K`.
  have hnewPart_port : ∀ (i : ι) (u : Fin R.n) (K : LocalComp A₁ M₁ i u) (p : ℕ),
      p ∈ ports i →
      ((P₂ i).portVert p ∈ newPart i u K ↔ (P₁ i).portVert p ∈ compVerts A₁ M₁ K) := by
    intro i u K p hpi
    have hinter := (N i).branch_inter_names (localEquiv A₁ M₁ i (Sum.inl ⟨u, K⟩))
    have hmem_img : (P₂ i).portVert p ∈ (ports i).image (P₂ i).portVert :=
      Finset.mem_image_of_mem _ hpi
    have hiff : (P₂ i).portVert p ∈ newPart i u K ↔
        (P₂ i).portVert p ∈
          ((localRow A₁ M₁ i).map (P₂ i).portVert (P₂ i).portVert_inj).label
            (localEquiv A₁ M₁ i (Sum.inl ⟨u, K⟩)) := by
      rw [← hinter, Finset.mem_inter]
      exact ⟨fun h => ⟨h, hmem_img⟩, fun h => h.1⟩
    rw [hiff]
    simp only [Row.map, localRow, Equiv.symm_apply_apply, Finset.mem_image, Finset.mem_filter]
    constructor
    · rintro ⟨q, ⟨hqi, hq⟩, hpeq⟩
      have hqp : q = p := (P₂ i).portVert_inj hqi hpi hpeq
      subst hqp
      exact hq
    · intro hp
      exact ⟨p, ⟨hpi, hp⟩, rfl⟩
  -- Define the glued global branches in `G₂`.
  let branch₂ : Fin R.n → Finset ℕ := fun u =>
    (Finset.range G₂.n).filter fun w =>
      (w ∈ M₁.branch u ∧ w ∈ C.verts) ∨
      ∃ i : ι, ∃ K : LocalComp A₁ M₁ i u, ∃ v ∈ newPart i u K, A₂.emb i v = w
  have mem_branch₂ : ∀ (u : Fin R.n) (w : ℕ),
      w ∈ branch₂ u ↔
        (w ∈ M₁.branch u ∧ w ∈ C.verts) ∨
        ∃ i : ι, ∃ K : LocalComp A₁ M₁ i u, ∃ v ∈ newPart i u K, A₂.emb i v = w := by
    intro u w
    simp only [branch₂, Finset.mem_filter, Finset.mem_range, and_iff_right_iff_imp]
    rintro (⟨_, hwC⟩ | ⟨i, K, v, hv, rfl⟩)
    · exact A₂.ctx_lt w hwC
    · exact A₂.emb_lt i v ((N i).branch_subset _ v hv)
  have branch₂_subset : ∀ u, ∀ w ∈ branch₂ u, w < G₂.n := fun u w hw =>
    Finset.mem_range.1 (Finset.mem_filter.1 hw).1
  -- Exact intersection of `branch₂ u` with `C.verts`.
  have branch₂_inter_ctx : ∀ u, branch₂ u ∩ C.verts = M₁.branch u ∩ C.verts := by
    intro u
    ext w
    simp only [Finset.mem_inter, mem_branch₂]
    constructor
    · rintro ⟨⟨hwb, hwC⟩ | ⟨i, K, v, hv, rfl⟩, hwC'⟩
      · exact ⟨hwb, hwC⟩
      · have hv_lt : v < (P₂ i).graph.n := (N i).branch_subset _ v hv
        rcases (A₂.emb_mem_ctx i v hv_lt).1 hwC' with ⟨p, hpi, rfl⟩
        rw [A₂.emb_port i p hpi]
        have hpK : (P₁ i).portVert p ∈ compVerts A₁ M₁ K := (hnewPart_port i u K p hpi).1 hv
        have hpM : A₁.emb i ((P₁ i).portVert p) ∈ M₁.branch u := compVerts_emb_mem A₁ M₁ hpK
        rw [A₁.emb_port i p hpi] at hpM
        exact ⟨hpM, A₂.ports_subset i hpi⟩
    · rintro ⟨hwb, hwC⟩
      exact ⟨Or.inl ⟨hwb, hwC⟩, hwC⟩
  -- Exact intersection of `branch₂ u` with `X ⊆ C.verts`.
  have branch₂_inter_names : ∀ u, branch₂ u ∩ X = R.label u := by
    intro u
    have h1 : branch₂ u ∩ X = (branch₂ u ∩ C.verts) ∩ X := by
      rw [Finset.inter_assoc, Finset.inter_eq_right.2 hX]
    have h2 : M₁.branch u ∩ X = (M₁.branch u ∩ C.verts) ∩ X := by
      rw [Finset.inter_assoc, Finset.inter_eq_right.2 hX]
    rw [h1, branch₂_inter_ctx u, ← h2, M₁.branch_inter_names u]
  -- Pairwise disjointness of `branch₂`.
  have branch₂_disjoint : ∀ u₁ u₂, u₁ ≠ u₂ → Disjoint (branch₂ u₁) (branch₂ u₂) := by
    intro u₁ u₂ hne
    rw [Finset.disjoint_left]
    intro w hw₁ hw₂
    by_cases hwC : w ∈ C.verts
    · have h1 : w ∈ M₁.branch u₁ := by
        have h := Finset.mem_inter.2 ⟨hw₁, hwC⟩
        rw [branch₂_inter_ctx u₁] at h
        exact (Finset.mem_inter.1 h).1
      have h2 : w ∈ M₁.branch u₂ := by
        have h := Finset.mem_inter.2 ⟨hw₂, hwC⟩
        rw [branch₂_inter_ctx u₂] at h
        exact (Finset.mem_inter.1 h).1
      exact Finset.disjoint_left.1 (M₁.branch_disjoint u₁ u₂ hne) h1 h2
    · rcases (mem_branch₂ u₁ w).1 hw₁ with ⟨_, hC⟩ | ⟨i₁, K₁, v₁, hv₁, rfl⟩
      · exact hwC hC
      rcases (mem_branch₂ u₂ (A₂.emb i₁ v₁)).1 hw₂ with ⟨_, hC⟩ | ⟨i₂, K₂, v₂, hv₂, heq⟩
      · exact hwC hC
      have hv₁_lt : v₁ < (P₂ i₁).graph.n := (N i₁).branch_subset _ v₁ hv₁
      have hv₂_lt : v₂ < (P₂ i₂).graph.n := (N i₂).branch_subset _ v₂ hv₂
      have hij : i₁ = i₂ := A₂.private_unique hv₁_lt hv₂_lt hwC heq.symm
      subst hij
      have hveq : v₁ = v₂ := A₂.emb_inj i₁ hv₁_lt hv₂_lt heq.symm
      subst hveq
      have hne_idx : localEquiv A₁ M₁ i₁ (Sum.inl ⟨u₁, K₁⟩) ≠
          localEquiv A₁ M₁ i₁ (Sum.inl ⟨u₂, K₂⟩) := fun h =>
        hne (congrArg Sigma.fst (Sum.inl.inj ((localEquiv A₁ M₁ i₁).injective h)))
      exact Finset.disjoint_left.1 ((N i₁).branch_disjoint _ _ hne_idx) hv₁ hv₂
  -- Joining edges between distinct branches.
  have branch₂_adj : ∀ u₁ u₂, R.graph.Adj u₁ u₂ →
      ∃ a ∈ branch₂ u₁, ∃ b ∈ branch₂ u₂, G₂.adj.Adj a b := by
    intro u₁ u₂ hadj
    rcases M₁.exists_adj_join hadj with ⟨x, hx, y, hy, hxy⟩
    rcases (A₁.adj_iff x y).1 hxy with hctx | ⟨i, a, ha, b, hb, hab, rfl, rfl⟩
    · rcases C.adj_verts x y hctx with ⟨hxC, hyC⟩
      exact ⟨x, (mem_branch₂ u₁ x).2 (Or.inl ⟨hx, hxC⟩),
             y, (mem_branch₂ u₂ y).2 (Or.inl ⟨hy, hyC⟩), A₂.adj_of_ctx hctx⟩
    · have ha_mem : a ∈ pieceBranchVerts A₁ M₁ i u₁ := (mem_pieceBranchVerts A₁ M₁).2 ⟨ha, hx⟩
      have hb_mem : b ∈ pieceBranchVerts A₁ M₁ i u₂ := (mem_pieceBranchVerts A₁ M₁).2 ⟨hb, hy⟩
      let K₁ : LocalComp A₁ M₁ i u₁ := (pieceBranchGraph A₁ M₁ i u₁).connectedComponentMk ⟨a, ha_mem⟩
      let K₂ : LocalComp A₁ M₁ i u₂ := (pieceBranchGraph A₁ M₁ i u₂).connectedComponentMk ⟨b, hb_mem⟩
      have hLadj : ((localRow A₁ M₁ i).map (P₂ i).portVert (P₂ i).portVert_inj).graph.Adj
          (localEquiv A₁ M₁ i (Sum.inl ⟨u₁, K₁⟩))
          (localEquiv A₁ M₁ i (Sum.inl ⟨u₂, K₂⟩)) := by
        simp only [Row.map, localRow, Equiv.symm_apply_apply]
        exact ⟨hadj, a, (mem_compVerts A₁ M₁).2 ⟨ha_mem, rfl⟩,
          b, (mem_compVerts A₁ M₁).2 ⟨hb_mem, rfl⟩, hab⟩
      rcases (N i).exists_adj_join hLadj with ⟨a', ha', b', hb', hab'⟩
      have ha'_lt : a' < (P₂ i).graph.n := (N i).branch_subset _ a' ha'
      have hb'_lt : b' < (P₂ i).graph.n := (N i).branch_subset _ b' hb'
      exact ⟨A₂.emb i a', (mem_branch₂ u₁ _).2 (Or.inr ⟨i, K₁, a', ha', rfl⟩),
             A₂.emb i b', (mem_branch₂ u₂ _).2 (Or.inr ⟨i, K₂, b', hb', rfl⟩),
             A₂.adj_of_piece i ha'_lt hb'_lt hab'⟩
  -- Connectivity of each branch `branch₂ u` in `G₂`.
  have branch₂_connected : ∀ u, G₂.IsConnectedSet (branch₂ u) := by
    intro u
    -- Every embedded `newPart i u K` is internally connected inside `branch₂ u`.
    have emb_newPart_reach : ∀ (i : ι) (K : LocalComp A₁ M₁ i u)
        {v₁ v₂ : ℕ} (hv₁ : v₁ ∈ newPart i u K) (hv₂ : v₂ ∈ newPart i u K),
        (G₂.adj.induce (branch₂ u : Set ℕ)).Reachable
          ⟨A₂.emb i v₁, (mem_branch₂ u _).2 (Or.inr ⟨i, K, v₁, hv₁, rfl⟩)⟩
          ⟨A₂.emb i v₂, (mem_branch₂ u _).2 (Or.inr ⟨i, K, v₂, hv₂, rfl⟩)⟩ := by
      intro i K v₁ v₂ hv₁ hv₂
      have hr := ((N i).branch_connected (localEquiv A₁ M₁ i (Sum.inl ⟨u, K⟩))).preconnected
        ⟨v₁, hv₁⟩ ⟨v₂, hv₂⟩
      exact reachable_map_induce (A₂.emb i)
        (fun v hv => (mem_branch₂ u _).2 (Or.inr ⟨i, K, v, hv, rfl⟩))
        (fun a ha b hb hab =>
          A₂.adj_of_piece i ((N i).branch_subset _ a ha) ((N i).branch_subset _ b hb) hab)
        hr
    -- Representative in `branch₂ u` of each vertex `x ∈ M₁.branch u`.
    have hex_priv : ∀ x : ↑(M₁.branch u : Set ℕ), x.1 ∉ C.verts →
        ∃ i : ι, ∃ a < (P₁ i).graph.n, A₁.emb i a = x.1 := by
      intro x hxC
      rcases A₁.vert_cover x.1 (M₁.branch_subset u x.1 x.2) with hC | hpiece
      · exact absurd hC hxC
      · exact hpiece
    let rep : ↑(M₁.branch u : Set ℕ) → ↑(branch₂ u : Set ℕ) := fun x =>
      if hxC : x.1 ∈ C.verts then
        ⟨x.1, (mem_branch₂ u x.1).2 (Or.inl ⟨x.2, hxC⟩)⟩
      else
        let h := hex_priv x hxC
        let i := h.choose
        let a := h.choose_spec.choose
        let ha_lt : a < (P₁ i).graph.n := h.choose_spec.choose_spec.1
        let ha_eq : A₁.emb i a = x.1 := h.choose_spec.choose_spec.2
        let ha_mem : a ∈ pieceBranchVerts A₁ M₁ i u :=
          (mem_pieceBranchVerts A₁ M₁).2 ⟨ha_lt, ha_eq.symm ▸ x.2⟩
        let K : LocalComp A₁ M₁ i u :=
          (pieceBranchGraph A₁ M₁ i u).connectedComponentMk ⟨a, ha_mem⟩
        let hv' := (N i).branch_nonempty (localEquiv A₁ M₁ i (Sum.inl ⟨u, K⟩))
        ⟨A₂.emb i hv'.choose, (mem_branch₂ u _).2 (Or.inr ⟨i, K, hv'.choose, hv'.choose_spec, rfl⟩)⟩
    -- Key unified lemma: for any `a ∈ compVerts A₁ M₁ K`, `rep (A₁.emb i a)` lies in
    -- `A₂.emb i '' newPart i u K`.
    have rep_in_emb_newPart : ∀ (i : ι) (K : LocalComp A₁ M₁ i u)
        {a : ℕ} (ha : a ∈ compVerts A₁ M₁ K),
        ∃ v₀ ∈ newPart i u K,
          A₂.emb i v₀ = (rep ⟨A₁.emb i a, compVerts_emb_mem A₁ M₁ ha⟩).1 := by
      intro i K a ha
      let x : (M₁.branch u : Set ℕ) := ⟨A₁.emb i a, compVerts_emb_mem A₁ M₁ ha⟩
      by_cases hxC : x.1 ∈ C.verts
      · have hrep : (rep x).1 = x.1 := by simp [rep, hxC]
        rcases (A₁.emb_mem_ctx i a (compVerts_lt A₁ M₁ ha)).1 hxC with ⟨p, hpi, rfl⟩
        have hp_new : (P₂ i).portVert p ∈ newPart i u K := (hnewPart_port i u K p hpi).2 ha
        refine ⟨(P₂ i).portVert p, hp_new, ?_⟩
        rw [hrep, A₂.emb_port i p hpi, show x.1 = A₁.emb i ((P₁ i).portVert p) from rfl,
          A₁.emb_port i p hpi]
      · have h := hex_priv x hxC
        have hrep : ∀ (i' : ι) (a' : ℕ) (ha'_lt : a' < (P₁ i').graph.n)
            (ha'_eq : A₁.emb i' a' = x.1),
            let ha'_mem : a' ∈ pieceBranchVerts A₁ M₁ i' u :=
              (mem_pieceBranchVerts A₁ M₁).2 ⟨ha'_lt, ha'_eq.symm ▸ x.2⟩
            let K' : LocalComp A₁ M₁ i' u :=
              (pieceBranchGraph A₁ M₁ i' u).connectedComponentMk ⟨a', ha'_mem⟩
            let hv' := (N i').branch_nonempty (localEquiv A₁ M₁ i' (Sum.inl ⟨u, K'⟩))
            ∃ v₀ ∈ newPart i u K, A₂.emb i v₀ = A₂.emb i' hv'.choose := by
          intro i' a' ha'_lt ha'_eq
          have hii' : i = i' :=
            A₁.private_unique (compVerts_lt A₁ M₁ ha) ha'_lt hxC ha'_eq.symm
          subst hii'
          have haa' : a = a' := A₁.emb_inj i (compVerts_lt A₁ M₁ ha) ha'_lt ha'_eq.symm
          subst haa'
          rcases (mem_compVerts A₁ M₁).1 ha with ⟨ha_mem, hKa⟩
          subst hKa
          dsimp only
          exact ⟨_, ((N i).branch_nonempty (localEquiv A₁ M₁ i (Sum.inl ⟨u, _⟩))).choose_spec, rfl⟩
        rcases hrep h.choose h.choose_spec.choose h.choose_spec.choose_spec.1
          h.choose_spec.choose_spec.2 with ⟨v₀, hv₀, heq⟩
        refine ⟨v₀, hv₀, heq.trans ?_⟩
        have hxC' : A₁.emb i a ∉ C.verts := hxC
        simp [rep, hxC']
    -- Every edge of `G₁[M₁.branch u]` connects the `rep`s of its endpoints in `G₂[branch₂ u]`.
    have rep_adj : ∀ {x y : (M₁.branch u : Set ℕ)},
        (G₁.adj.induce (M₁.branch u : Set ℕ)).Adj x y →
        (G₂.adj.induce (branch₂ u : Set ℕ)).Reachable (rep x) (rep y) := by
      intro x y hadj
      rcases (A₁.adj_iff x.1 y.1).1 hadj with hctx | ⟨i, a, ha, b, hb, hab, hax, hby⟩
      · rcases C.adj_verts x.1 y.1 hctx with ⟨hxC, hyC⟩
        have hr1 : rep x = ⟨x.1, (mem_branch₂ u x.1).2 (Or.inl ⟨x.2, hxC⟩)⟩ := by
          simp [rep, hxC]
        have hr2 : rep y = ⟨y.1, (mem_branch₂ u y.1).2 (Or.inl ⟨y.2, hyC⟩)⟩ := by
          simp [rep, hyC]
        rw [hr1, hr2]
        exact SimpleGraph.Adj.reachable (A₂.adj_of_ctx hctx)
      · have ha_mem : a ∈ pieceBranchVerts A₁ M₁ i u :=
          (mem_pieceBranchVerts A₁ M₁).2 ⟨ha, hax.symm ▸ x.2⟩
        have hb_mem : b ∈ pieceBranchVerts A₁ M₁ i u :=
          (mem_pieceBranchVerts A₁ M₁).2 ⟨hb, hby.symm ▸ y.2⟩
        let K : LocalComp A₁ M₁ i u :=
          (pieceBranchGraph A₁ M₁ i u).connectedComponentMk ⟨a, ha_mem⟩
        have haK : a ∈ compVerts A₁ M₁ K := (mem_compVerts A₁ M₁).2 ⟨ha_mem, rfl⟩
        have hbK : b ∈ compVerts A₁ M₁ K :=
          (mem_compVerts A₁ M₁).2 ⟨hb_mem,
            (SimpleGraph.ConnectedComponent.connectedComponentMk_eq_of_adj
              (G := pieceBranchGraph A₁ M₁ i u) (v := ⟨a, ha_mem⟩) (w := ⟨b, hb_mem⟩) hab).symm⟩
        rcases rep_in_emb_newPart i K haK with ⟨v₁, hv₁, hv₁_eq⟩
        rcases rep_in_emb_newPart i K hbK with ⟨v₂, hv₂, hv₂_eq⟩
        have hrx : (⟨A₂.emb i v₁, (mem_branch₂ u _).2 (Or.inr ⟨i, K, v₁, hv₁, rfl⟩)⟩ :
            (branch₂ u : Set ℕ)) = rep x := by
          apply Subtype.ext
          have hx' : (⟨A₁.emb i a, compVerts_emb_mem A₁ M₁ haK⟩ : (M₁.branch u : Set ℕ)) = x :=
            Subtype.ext hax
          rw [← hx']
          exact hv₁_eq
        have hry : (⟨A₂.emb i v₂, (mem_branch₂ u _).2 (Or.inr ⟨i, K, v₂, hv₂, rfl⟩)⟩ :
            (branch₂ u : Set ℕ)) = rep y := by
          apply Subtype.ext
          have hy' : (⟨A₁.emb i b, compVerts_emb_mem A₁ M₁ hbK⟩ : (M₁.branch u : Set ℕ)) = y :=
            Subtype.ext hby
          rw [← hy']
          exact hv₂_eq
        rw [← hrx, ← hry]
        exact emb_newPart_reach i K hv₁ hv₂
    -- Any two `rep x`, `rep y` are reachable in `G₂[branch₂ u]`.
    have rep_reach : ∀ x y : (M₁.branch u : Set ℕ),
        (G₂.adj.induce (branch₂ u : Set ℕ)).Reachable (rep x) (rep y) := by
      intro x y
      rcases (M₁.branch_connected u).preconnected x y with ⟨w⟩
      induction w with
      | nil => exact SimpleGraph.Reachable.refl _
      | @cons x₁ x₂ x₃ hadj _ ih =>
        exact SimpleGraph.Reachable.trans (rep_adj hadj) ih
    -- Every `w ∈ branch₂ u` is reachable from `rep x` for some `x ∈ M₁.branch u`.
    have mem_reach_rep : ∀ w : (branch₂ u : Set ℕ),
        ∃ x : (M₁.branch u : Set ℕ),
          (G₂.adj.induce (branch₂ u : Set ℕ)).Reachable w (rep x) := by
      intro w
      rcases (mem_branch₂ u w.1).1 w.2 with ⟨hwb, hwC⟩ | ⟨i, K, v, hv, hvw⟩
      · refine ⟨⟨w.1, hwb⟩, ?_⟩
        have hreq : w = rep ⟨w.1, hwb⟩ := by
          apply Subtype.ext
          simp [rep, hwC]
        rw [← hreq]
      · rcases compVerts_nonempty A₁ M₁ K with ⟨a, ha⟩
        let x : (M₁.branch u : Set ℕ) := ⟨A₁.emb i a, compVerts_emb_mem A₁ M₁ ha⟩
        rcases rep_in_emb_newPart i K ha with ⟨v₀, hv₀, hv₀_eq⟩
        refine ⟨x, ?_⟩
        have hw' : w = ⟨A₂.emb i v, (mem_branch₂ u _).2 (Or.inr ⟨i, K, v, hv, rfl⟩)⟩ :=
          Subtype.ext hvw.symm
        have hrx' : (⟨A₂.emb i v₀, (mem_branch₂ u _).2 (Or.inr ⟨i, K, v₀, hv₀, rfl⟩)⟩ :
            (branch₂ u : Set ℕ)) = rep x := Subtype.ext hv₀_eq
        rw [hw', ← hrx']
        exact emb_newPart_reach i K hv hv₀
    rcases M₁.branch_nonempty u with ⟨x₀, hx₀⟩
    have : Nonempty (branch₂ u : Set ℕ) := ⟨rep ⟨x₀, hx₀⟩⟩
    refine ⟨fun w₁ w₂ => ?_⟩
    rcases mem_reach_rep w₁ with ⟨x₁, h1⟩
    rcases mem_reach_rep w₂ with ⟨x₂, h2⟩
    exact SimpleGraph.Reachable.trans (SimpleGraph.Reachable.trans h1 (rep_reach x₁ x₂)) h2.symm
  exact ⟨RowModel.mkOfAdj branch₂ branch₂_subset branch₂_connected branch₂_disjoint
    branch₂_inter_names branch₂_adj⟩

end ExchangeHelpers

/-! ## Lemma 14.2: Replacement along an attachment set -/

/-- **Lemma 14.2 (Replacement along an attachment set, detail-`d` folio part).**
Glue pieces to a context along their named terminals, with disjoint private parts and all global
names `X` in the context. Substituting pieces with the same detail-`d` folios preserves the global
detail-`d` folio on `X`. -/
theorem lemma_14_2_folio {ι : Type} {G₁ G₂ : Graph} {C : Context}
    {ports : ι → Finset ℕ} {P₁ P₂ : ∀ i : ι, Piece (ports i)}
    (A₁ : Assembly G₁ C ports P₁) (A₂ : Assembly G₂ C ports P₂)
    {X : Finset ℕ} (hX : X ⊆ C.verts) {d : ℕ}
    (hfolio : ∀ i : ι, (P₁ i).folio d = (P₂ i).folio d) :
    folio G₁ X d = folio G₂ X d := by
  rw [folio_eq_iff]
  intro R hdet
  constructor
  · rintro ⟨M₁⟩
    refine lift_model_from_local A₁ M₁ A₂ hX fun i => ?_
    have hi := (folioVia_eq_iff.1 (hfolio i)) (localRow A₁ M₁ i)
      (le_trans (localRow_detail_le A₁ M₁ hX i) hdet)
    exact hi.1 (localRow_hasModel_P1 A₁ M₁ i)
  · rintro ⟨M₂⟩
    refine lift_model_from_local A₂ M₂ A₁ hX fun i => ?_
    have hi := (folioVia_eq_iff.1 (hfolio i).symm) (localRow A₂ M₂ i)
      (le_trans (localRow_detail_le A₂ M₂ hX i) hdet)
    exact hi.1 (localRow_hasModel_P1 A₂ M₂ i)

/-- **Lemma 14.2 (Replacement along an attachment set, terminal-partition part).**
Under the same gluing hypotheses, substituting pieces with the same realized terminal partitions
preserves the global realized terminal partitions on `X`. -/
theorem lemma_14_2_terminal {ι : Type} {G₁ G₂ : Graph} {C : Context}
    {ports : ι → Finset ℕ} {P₁ P₂ : ∀ i : ι, Piece (ports i)}
    (A₁ : Assembly G₁ C ports P₁) (A₂ : Assembly G₂ C ports P₂)
    {X : Finset ℕ} (hX : X ⊆ C.verts)
    (hterm : ∀ i : ι, (P₁ i).terminalFolio = (P₂ i).terminalFolio) :
    terminalFolio G₁ X = terminalFolio G₂ X := by
  rw [terminalFolio_eq_iff]
  intro R hR
  constructor
  · rintro ⟨M₁⟩
    refine lift_model_from_local A₁ M₁ A₂ hX fun i => ?_
    have hi := (terminalFolioVia_eq_iff.1 (hterm i)) (localRow A₁ M₁ i)
      (localRow_isTerminalPartition A₁ M₁ hX hR i)
    exact hi.1 (localRow_hasModel_P1 A₁ M₁ i)
  · rintro ⟨M₂⟩
    refine lift_model_from_local A₂ M₂ A₁ hX fun i => ?_
    have hi := (terminalFolioVia_eq_iff.1 (hterm i).symm) (localRow A₂ M₂ i)
      (localRow_isTerminalPartition A₂ M₂ hX hR i)
    exact hi.1 (localRow_hasModel_P1 A₂ M₂ i)

/-- **Lemma 14.2 (Replacement along an attachment set, `TerminalPartition` form).** -/
theorem lemma_14_2_terminalPartitions {ι : Type} {G₁ G₂ : Graph} {C : Context}
    {ports : ι → Finset ℕ} {P₁ P₂ : ∀ i : ι, Piece (ports i)}
    (A₁ : Assembly G₁ C ports P₁) (A₂ : Assembly G₂ C ports P₂)
    {X : Finset ℕ} (hX : X ⊆ C.verts)
    (hterm : ∀ i : ι, (P₁ i).terminalFolio = (P₂ i).terminalFolio) :
    terminalPartitions G₁ X = terminalPartitions G₂ X :=
  terminalPartitions_eq_iff_terminalFolio_eq.2 (lemma_14_2_terminal A₁ A₂ hX hterm)

/-- **Lemma 14.2 (Replacement along an attachment set, Section 14).**
"Glue pieces to a context along their named terminals, with disjoint private parts and all global
names in the context. Substituting pieces with the same detail-`d` folios preserves every global row
of detail at most `d`. For terminal partitions, equality of terminal partitions suffices." -/
theorem lemma_14_2 {ι : Type} {G₁ G₂ : Graph} {C : Context}
    {ports : ι → Finset ℕ} {P₁ P₂ : ∀ i : ι, Piece (ports i)}
    (A₁ : Assembly G₁ C ports P₁) (A₂ : Assembly G₂ C ports P₂)
    {X : Finset ℕ} (hX : X ⊆ C.verts) (d : ℕ) :
    ((∀ i : ι, (P₁ i).folio d = (P₂ i).folio d) → folio G₁ X d = folio G₂ X d) ∧
    ((∀ i : ι, (P₁ i).terminalFolio = (P₂ i).terminalFolio) →
      terminalFolio G₁ X = terminalFolio G₂ X) :=
  ⟨lemma_14_2_folio A₁ A₂ hX, lemma_14_2_terminal A₁ A₂ hX⟩

/-- Corollary of Lemma 14.2 for the concrete `assemble` construction. -/
theorem lemma_14_2_assemble {C : Graph} (hC : C.IsValid) {k : ℕ}
    (ports : Fin k → Finset ℕ) (P₁ P₂ : ∀ i : Fin k, Piece (ports i))
    (hports : ∀ i, ports i ⊆ Finset.range C.n)
    {X : Finset ℕ} (hX : X ⊆ Finset.range C.n) (d : ℕ) :
    ((∀ i : Fin k, (P₁ i).folio d = (P₂ i).folio d) →
      folio (assemble C ports P₁) X d = folio (assemble C ports P₂) X d) ∧
    ((∀ i : Fin k, (P₁ i).terminalFolio = (P₂ i).terminalFolio) →
      terminalFolio (assemble C ports P₁) X = terminalFolio (assemble C ports P₂) X) :=
  lemma_14_2 (assemble_assembly hC ports P₁ hports) (assemble_assembly hC ports P₂ hports) hX d

end MinorDecomp
