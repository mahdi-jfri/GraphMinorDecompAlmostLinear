module

public import MinorDecomp.Statement.Society
public import MinorDecomp.Folio.Gluing
public import MinorDecomp.Society.Disk
public import MinorDecomp.Society.Depth
import MinorDecomp.Folio.Exchange
import MinorDecomp.Maps.Surfaces
import MinorDecomp.Society.Peel
import MinorDecomp.Wram.FastArithHook

/-!
# Edge-owned piece assemblies and terminal-partition transfer for Lemma 8.7

This file defines the edge-owned piece decomposition and compact-piece predicates for
**Lemma 8.7 (Lifting through terminal partitions)** (Section 8) of M. Hajiaghayi
and M. JafariRaviz, *Graph Minor Decomposition in Almost-Linear Time* (version of November 27,
2026):

> Let `s` and `d` be nonnegative integer bounds on attachment order and depth, respectively. Let
> `R` be a vertex set, and let `Ω` be a cyclic order on a subset of `R`. Suppose `G` and `J` are
> formed from the same graph on `R` and corresponding lists of pieces. Each edge is assigned to one
> piece. Distinct pieces meet only in their listed attachment vertices in `R`, and each piece has at
> most `s` attachment vertices. Corresponding pieces realize the same disjoint terminal partitions.
> Each piece of `J` is a clique on the attachment set or is connected and has an interior component
> adjacent to every attachment vertex. Given a depth-`d` cylindrical rendition of a society
> `(J, Ω)` that has no vortex-free disk rendition, find a cylindrical rendition of `(G, Ω)` of
> depth at most `d + 2⌊s/2⌋ + 6`, in linear represented time for fixed `s`.

## Main definitions
* `EdgeAssembly G base R ports P`: `G` is formed from the base graph `base` on `R` and the list of
  pieces `P : ∀ i : Fin k, Piece (ports i)` (`ports i ⊆ R`), with disjoint private parts and
  explicit disjoint edge ownership (`baseEdge` and `pieceEdge`) partitioning `Fin G.m`.
* `Piece.IsPortClique`, `Piece.HasUniversalPrivateComp`, `Piece.IsCompactPiece`: the structural
  condition on each piece of `J`.

## Main results
* `EdgeAssembly.toAssembly`: converts `EdgeAssembly` to `MinorDecomp.Assembly` (`Folio/Gluing.lean`)
  for direct use with `lemma_14_2_terminalPartitions` (`Folio/Exchange.lean`).
* `exchange_hasDisjointPaths_iff`, `exchange_hasCross_iff`, `exchange_hasProperCross_iff`,
  `exchange_society_depth_eq`: substituting pieces with the same terminal partitions preserves
  disjoint linkages, crosses, proper crosses, and society depth on names in the context.
-/

namespace MinorDecomp

/-! ## Public definitions for Lemma 8.7 -/

@[expose] public section

/-- Context induced by a base graph `base` supported on vertex set `R`. -/
def baseContext (base : Graph) (R : Finset ℕ) (hbase : ∀ e ∈ base.edges, e.1 ∈ R ∧ e.2 ∈ R) :
    Context where
  verts := R
  adj := base.adj
  adj_verts _ _ h := by
    rcases h with ⟨_, e, he, hj⟩
    rcases hbase e he with ⟨h1, h2⟩
    rcases hj with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨h1, h2⟩
    · exact ⟨h2, h1⟩

/-- `EdgeAssembly G base R ports P` states that the graph `G` is formed from a base graph `base`
supported on vertex set `R` and a list of pieces `P : ∀ i : Fin k, Piece (ports i)` (`ports i ⊆ R`),
with disjoint private vertex parts, every piece meeting `R` and other pieces only in its listed
terminals, and explicit disjoint edge ownership partitioning `Fin G.m` across `base` and the pieces
(Lemma 8.7). -/
structure EdgeAssembly (G base : Graph) (R : Finset ℕ) {k : ℕ}
    (ports : Fin k → Finset ℕ) (P : ∀ i : Fin k, Piece (ports i)) where
  /-- Every edge of `base` has both endpoints in `R`. -/
  base_edges_in_R : ∀ e ∈ base.edges, e.1 ∈ R ∧ e.2 ∈ R
  /-- Every vertex of `R` is a vertex of `G`. -/
  R_lt : ∀ v ∈ R, v < G.n
  /-- Every terminal of every piece lies in `R`. -/
  ports_subset : ∀ i, ports i ⊆ R
  /-- Vertex embedding of piece `i` into `G`. -/
  emb : Fin k → ℕ → ℕ
  /-- Every vertex of piece `i` embeds into `V(G)`. -/
  emb_lt : ∀ i v, v < (P i).graph.n → emb i v < G.n
  /-- The vertex embedding of piece `i` is injective on its vertices. -/
  emb_inj : ∀ i, Set.InjOn (emb i) (Set.Iio (P i).graph.n)
  /-- Each terminal vertex of piece `i` embeds to its terminal name in `R`. -/
  emb_port : ∀ i, ∀ p ∈ ports i, emb i ((P i).portVert p) = p
  /-- Piece `i` meets `R` only at its listed terminal vertices. -/
  emb_mem_R : ∀ i v, v < (P i).graph.n →
    (emb i v ∈ R ↔ ∃ p ∈ ports i, (P i).portVert p = v)
  /-- Distinct pieces have disjoint private parts (any shared vertex lies in `R`). -/
  private_disjoint : ∀ i j, i ≠ j → ∀ u < (P i).graph.n, ∀ v < (P j).graph.n,
    emb i u = emb j v → emb i u ∈ R
  /-- Every vertex of `G` belongs to `R` or to some piece. -/
  vert_cover : ∀ w < G.n, w ∈ R ∨ ∃ i, ∃ v < (P i).graph.n, emb i v = w
  /-- Edge embedding of the shared base graph `base` into `G`. -/
  baseEdge : Fin base.m → Fin G.m
  /-- Edge embedding of piece `i` into `G` (each piece owns its edges). -/
  pieceEdge : ∀ i : Fin k, Fin (P i).graph.m → Fin G.m
  /-- Base edges keep their endpoints. -/
  baseEdge_eq : ∀ e : Fin base.m, G.edge (baseEdge e) = base.edge e
  /-- Piece edges map their endpoints via `emb i`. -/
  pieceEdge_eq : ∀ i (e : Fin (P i).graph.m),
    G.edge (pieceEdge i e) = (emb i ((P i).graph.edge e).1, emb i ((P i).graph.edge e).2)
  /-- Base edge embeddings are injective. -/
  baseEdge_inj : Function.Injective baseEdge
  /-- Piece edge embeddings are injective. -/
  pieceEdge_inj : ∀ i, Function.Injective (pieceEdge i)
  /-- Base edges and piece edges are disjoint. -/
  base_piece_disjoint : ∀ e i f, baseEdge e ≠ pieceEdge i f
  /-- Distinct pieces own disjoint edge sets. -/
  piece_edge_disjoint : ∀ i j, i ≠ j → ∀ e f, pieceEdge i e ≠ pieceEdge j f
  /-- Every edge of `G` is owned either by `base` or by some piece. -/
  edge_cover : ∀ e : Fin G.m, (∃ b, baseEdge b = e) ∨ (∃ i f, pieceEdge i f = e)

/-- A piece `P` on `ports` is a *terminal clique* (Lemma 8.7): it has no private vertices and
every two distinct terminals are adjacent in `P.graph`. -/
def Piece.IsPortClique {ports : Finset ℕ} (P : Piece ports) : Prop :=
  (∀ v < P.graph.n, ∃ p ∈ ports, P.portVert p = v) ∧
  (∀ u ∈ ports, ∀ v ∈ ports, u ≠ v → P.graph.adj.Adj (P.portVert u) (P.portVert v))

/-- A piece `P` on `ports` is *connected and has a private component adjacent to every terminal*
(Lemma 8.7): `P.graph` is connected and there is a nonempty connected set `K` of
private vertices (outside the terminal image) with a neighbour for every terminal in `ports`. -/
def Piece.HasUniversalPrivateComp {ports : Finset ℕ} (P : Piece ports) : Prop :=
  P.graph.IsConnectedSet (Finset.range P.graph.n : Set ℕ) ∧
  ∃ K : Finset ℕ,
    (∀ w ∈ K, w < P.graph.n ∧ ¬ ∃ p ∈ ports, P.portVert p = w) ∧
    P.graph.IsConnectedSet (K : Set ℕ) ∧
    (∀ p ∈ ports, ∃ w ∈ K, P.graph.adj.Adj w (P.portVert p))

/-- The compact-piece hypothesis of Lemma 8.7: each piece of `J` is either a terminal
clique or is connected and has a private component adjacent to every terminal. -/
def Piece.IsCompactPiece {ports : Finset ℕ} (P : Piece ports) : Prop :=
  P.IsPortClique ∨ P.HasUniversalPrivateComp

end

/-! ## Bridge from `EdgeAssembly` to `Assembly` -/

public section

/-- Convert an `EdgeAssembly` to a `Folio/Gluing.lean` `Assembly` over `baseContext`. -/
def EdgeAssembly.toAssembly {G base : Graph} {R : Finset ℕ} {k : ℕ}
    {ports : Fin k → Finset ℕ} {P : ∀ i : Fin k, Piece (ports i)}
    (A : EdgeAssembly G base R ports P) :
    Assembly G (baseContext base R A.base_edges_in_R) ports P where
  ports_subset := A.ports_subset
  ctx_lt := A.R_lt
  emb := A.emb
  emb_lt := A.emb_lt
  emb_inj := A.emb_inj
  emb_port := A.emb_port
  emb_mem_ctx := A.emb_mem_R
  private_disjoint := A.private_disjoint
  vert_cover := A.vert_cover
  adj_iff u v := by
    constructor
    · rintro ⟨hne, e, he, hJ⟩
      obtain ⟨idx, hidx, rfl⟩ := List.mem_iff_getElem.mp he
      rcases A.edge_cover ⟨idx, hidx⟩ with ⟨b, hb⟩ | ⟨i, f, hf⟩
      · left
        have heq : G.edges[idx]'hidx = base.edge b := by
          change G.edge ⟨idx, hidx⟩ = _; rw [← hb, A.baseEdge_eq b]
        rw [heq] at hJ
        exact ⟨hne, base.edge b, List.getElem_mem b.2, hJ⟩
      · right
        have heq : G.edges[idx]'hidx =
            (A.emb i ((P i).graph.edge f).1, A.emb i ((P i).graph.edge f).2) := by
          change G.edge ⟨idx, hidx⟩ = _; rw [← hf, A.pieceEdge_eq i f]
        rw [heq] at hJ
        have hPf := (P i).valid _ (List.getElem_mem f.2)
        rcases hJ with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · have hne' : ((P i).graph.edge f).1 ≠ ((P i).graph.edge f).2 :=
            fun h => hne (h1.symm.trans ((congrArg (A.emb i) h).trans h2))
          exact ⟨i, ((P i).graph.edge f).1, hPf.1, ((P i).graph.edge f).2, hPf.2,
            ⟨hne', (P i).graph.edge f, List.getElem_mem f.2, Or.inl ⟨rfl, rfl⟩⟩, h1, h2⟩
        · have hne' : ((P i).graph.edge f).2 ≠ ((P i).graph.edge f).1 :=
            fun h => hne (h2.symm.trans ((congrArg (A.emb i) h).trans h1))
          exact ⟨i, ((P i).graph.edge f).2, hPf.2, ((P i).graph.edge f).1, hPf.1,
            ⟨hne', (P i).graph.edge f, List.getElem_mem f.2, Or.inr ⟨rfl, rfl⟩⟩, h2, h1⟩
    · rintro (⟨hne, e, he, hJ⟩ | ⟨i, a, ha, b, hb, ⟨hne', e, he, hJ⟩, rfl, rfl⟩)
      · obtain ⟨idx, hidx, rfl⟩ := List.mem_iff_getElem.mp he
        refine ⟨hne, G.edge (A.baseEdge ⟨idx, hidx⟩), List.getElem_mem _, ?_⟩
        rw [A.baseEdge_eq ⟨idx, hidx⟩]; exact hJ
      · obtain ⟨idx, hidx, rfl⟩ := List.mem_iff_getElem.mp he
        have hne : A.emb i a ≠ A.emb i b := fun h => hne' (A.emb_inj i ha hb h)
        refine ⟨hne, G.edge (A.pieceEdge i ⟨idx, hidx⟩), List.getElem_mem _, ?_⟩
        rw [A.pieceEdge_eq i ⟨idx, hidx⟩]
        rcases hJ with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact Or.inl ⟨congrArg (A.emb i) h1, congrArg (A.emb i) h2⟩
        · exact Or.inr ⟨congrArg (A.emb i) h1, congrArg (A.emb i) h2⟩

/-! ## Terminal-partition transfer lemmas via `lemma_14_2_terminalPartitions` -/

/-- Helper: convert a simple path walk in `G.adj` into a `MinorDecomp.Path`. -/
theorem walk_to_societyPath {G : Graph} (hG : G.IsValid) {a b : ℕ}
    (w : G.adj.Walk a b) (hw : w.IsPath) (ha : a < G.n) :
    ∃ P : Path,
      P.IsPathIn G {v | v < G.n} {j | j < G.m} ∧
      P.verts = w.support ∧ P.first = a ∧ P.last = b := by
  classical
  have hedge_of_adj : ∀ {u v : ℕ}, G.adj.Adj u v →
      ∃ j : Fin G.m, Joins (G.edge j) u v := by
    intro u v ⟨_, e, he, hjoin⟩
    obtain ⟨k, hk, hget⟩ := List.mem_iff_getElem.mp he
    refine ⟨⟨k, hk⟩, ?_⟩
    change Joins (G.edges[k]'hk) u v
    rwa [hget]
  induction w with
  | @nil u =>
    refine ⟨⟨[u], []⟩, ⟨List.cons_ne_nil _ _, List.nodup_singleton _, rfl,
      fun v hv => by simp at hv; exact hv ▸ ha, fun i => Fin.elim0 i⟩, rfl, rfl, rfl⟩
  | @cons u v c huv rest ih =>
    have hv_lt : v < G.n := (hG.adj_lt huv).2
    have hrest_path : rest.IsPath := hw.of_cons
    obtain ⟨P', hP', hPv, hPf, hPl⟩ := ih hrest_path hv_lt
    obtain ⟨j, hj⟩ := hedge_of_adj huv
    have hu_nmem : u ∉ rest.support := by
      have hnd := hw.support_nodup
      rw [SimpleGraph.Walk.support_cons, List.nodup_cons] at hnd
      exact hnd.1
    let P : Path := ⟨u :: P'.verts, j.1 :: P'.edges⟩
    refine ⟨P, ⟨List.cons_ne_nil _ _, ?_, ?_, ?_, ?_⟩, ?_, rfl, ?_⟩
    · rw [List.nodup_cons]; exact ⟨hPv.symm ▸ hu_nmem, hP'.2.1⟩
    · simp only [P, List.length_cons]; have := hP'.2.2.1; omega
    · intro x hx; simp only [P, List.mem_cons] at hx
      rcases hx with rfl | hx'
      · exact ha
      · exact hP'.2.2.2.1 x hx'
    · intro ⟨idx, hidx⟩
      cases idx with
      | zero =>
        refine ⟨j.2, j.2, ?_⟩
        have h0 : P.verts.getD 0 0 = u := rfl
        have h1 : P.verts.getD 1 0 = v := by
          cases hvP : P'.verts with
          | nil => exact (hP'.1 hvP).elim
          | cons x xs =>
            have hx : x = v := by simpa [Path.first, hvP] using hPf
            simp [P, hvP, hx]
        change Joins (G.edge j) (P.verts.getD 0 0) (P.verts.getD 1 0)
        rw [h0, h1]; exact hj
      | succ k =>
        have hk : k < P'.edges.length := by simp [P] at hidx; omega
        obtain ⟨hm, he, hjoin⟩ := hP'.2.2.2.2 ⟨k, hk⟩
        refine ⟨hm, he, ?_⟩
        simpa [P] using hjoin
    · simp [P, hPv]
    · change (u :: P'.verts).getLastD 0 = c
      cases hvP : P'.verts with
      | nil => exact (hP'.1 hvP).elim
      | cons x xs =>
        rw [← hPl, Path.last, hvP]
        rfl

/-- Helper: every vertex in the support of a `G.adj.Walk` starting at `< G.n` is `< G.n`, and
its support forms a `G.IsConnectedSet`. -/
private theorem walk_support_connected {G : Graph} (hG : G.IsValid) {a b : ℕ}
    (w : G.adj.Walk a b) (ha : a < G.n) :
    (∀ v ∈ w.support.toFinset, v < G.n) ∧ G.IsConnectedSet (w.support.toFinset : Set ℕ) := by
  have hlt : ∀ {u v : ℕ} (q : G.adj.Walk u v), u < G.n → ∀ z ∈ q.support, z < G.n := by
    intro u v q hu z hz
    induction q with
    | nil => simp at hz; exact hz ▸ hu
    | @cons x y _ hxy _ ih =>
      rw [SimpleGraph.Walk.support_cons, List.mem_cons] at hz
      rcases hz with rfl | hz'
      · exact hu
      · exact ih (hG.adj_lt hxy).2 hz'
  refine ⟨fun v hv => hlt w ha v (List.mem_toFinset.mp hv), ?_⟩
  let S : Finset ℕ := w.support.toFinset
  have hreach_start : ∀ {u v : ℕ} (q : G.adj.Walk u v) (hq : ∀ x ∈ q.support, x ∈ S)
      (z : ℕ) (hz : z ∈ q.support),
      (G.adj.induce (S : Set ℕ)).Reachable ⟨u, hq u q.start_mem_support⟩ ⟨z, hq z hz⟩ := by
    intro u v q hq z hz
    induction q with
    | nil =>
      simp only [SimpleGraph.Walk.support_nil, List.mem_singleton] at hz
      subst hz; exact SimpleGraph.Reachable.refl _
    | @cons x y _ hxy rest ih =>
      simp only [SimpleGraph.Walk.support_cons, List.mem_cons] at hz
      rcases hz with rfl | hz'
      · exact SimpleGraph.Reachable.refl _
      · have hq' : ∀ t ∈ rest.support, t ∈ S := fun t ht => hq t (by simp [ht])
        have hstep : (G.adj.induce (S : Set ℕ)).Adj ⟨x, hq x (by simp)⟩ ⟨y, hq y (by simp)⟩ := hxy
        exact hstep.reachable.trans (ih hq' hz')
  refine { preconnected := fun x y => ?_, nonempty := ⟨⟨a, List.mem_toFinset.mpr w.start_mem_support⟩⟩ }
  have hq : ∀ t ∈ w.support, t ∈ S := fun t ht => List.mem_toFinset.mpr ht
  exact (hreach_start w hq x.1 (List.mem_toFinset.mp x.2)).symm.trans
    (hreach_start w hq y.1 (List.mem_toFinset.mp y.2))

/-- Exchanging pieces with equal terminal partitions preserves `k`-linkages `HasDisjointPaths`
between subsets of the context. -/
theorem exchange_hasDisjointPaths_iff {ι : Type} {G₁ G₂ : Graph} {C : Context}
    {ports : ι → Finset ℕ} {P₁ P₂ : ∀ i : ι, Piece (ports i)}
    (hG₁ : G₁.IsValid) (hG₂ : G₂.IsValid)
    (A₁ : Assembly G₁ C ports P₁) (A₂ : Assembly G₂ C ports P₂)
    (hterm : ∀ i : ι, (P₁ i).terminalFolio = (P₂ i).terminalFolio)
    {X Y : Finset ℕ} (hX : X ⊆ C.verts) (hY : Y ⊆ C.verts) (k : ℕ) :
    G₁.HasDisjointPaths X Y k ↔ G₂.HasDisjointPaths X Y k := by
  classical
  have hdir : ∀ {H₁ H₂ : Graph} {Q₁ Q₂ : ∀ i : ι, Piece (ports i)},
      H₁.IsValid → H₂.IsValid →
      Assembly H₁ C ports Q₁ → Assembly H₂ C ports Q₂ →
      (∀ i, (Q₁ i).terminalFolio = (Q₂ i).terminalFolio) →
      H₁.HasDisjointPaths X Y k → H₂.HasDisjointPaths X Y k := by
    intro H₁ H₂ Q₁ Q₂ hH₁ _ B₁ B₂ htf ⟨paths, hdisj⟩
    let Z : Finset ℕ := X ∪ Y
    have hZ : Z ⊆ C.verts := Finset.union_subset hX hY
    let S : Fin k → Finset ℕ := fun i => (paths i).walk.support.toFinset
    let blk : Fin k → Finset ℕ := fun i => S i ∩ Z
    have hblk_ne : ∀ i : Fin k, (blk i).Nonempty := fun i =>
      ⟨(paths i).start, Finset.mem_inter.mpr
        ⟨List.mem_toFinset.mpr (paths i).walk.start_mem_support,
         Finset.mem_union_left Y (paths i).start_mem⟩⟩
    have hS_disj : ∀ i j : Fin k, i ≠ j → Disjoint (S i) (S j) := fun i j hij => by
      rw [Finset.disjoint_left]
      intro v hv1 hv2
      exact hdisj i j hij v (List.mem_toFinset.mp hv1) (List.mem_toFinset.mp hv2)
    have hblk_inj : Function.Injective blk := by
      intro i j hij
      by_contra hne
      obtain ⟨v, hv⟩ := hblk_ne i
      have hv1 : v ∈ S i := (Finset.mem_inter.mp hv).1
      have hv2 : v ∈ S j := (Finset.mem_inter.mp (hij ▸ hv)).1
      exact Finset.disjoint_left.mp (hS_disj i j hne) hv1 hv2
    let tp : TerminalPartition Z := {
      blocks := Finset.univ.image blk
      subset := fun b hb => by
        obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hb
        exact Finset.inter_subset_right
      nonempty := fun b hb => by
        obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hb
        exact hblk_ne i
      pairwiseDisjoint := by
        intro b₁ hb₁ b₂ hb₂ hne
        obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hb₁
        obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hb₂
        have hij : i ≠ j := fun h => hne (by rw [h])
        exact (hS_disj i j hij).mono Finset.inter_subset_left Finset.inter_subset_left
    }
    have hreal₁ : tp.Realizes H₁ := by
      let Bfn : Finset ℕ → Finset ℕ := fun b =>
        if h : ∃ i : Fin k, blk i = b then S h.choose else ∅
      have hBfn_eq : ∀ i : Fin k, Bfn (blk i) = S i := fun i => by
        have hex : ∃ j : Fin k, blk j = blk i := ⟨i, rfl⟩
        simp only [Bfn, hex, ↓reduceDIte]
        rw [hblk_inj hex.choose_spec]
      refine ⟨Bfn, ?_, ?_, ?_, ?_⟩
      · intro b hb v hv
        obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hb
        rw [hBfn_eq i] at hv
        exact (walk_support_connected hH₁ (paths i).walk (B₁.ctx_lt _ (hX (paths i).start_mem))).1 v hv
      · intro b hb
        obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hb
        rw [hBfn_eq i]
        exact (walk_support_connected hH₁ (paths i).walk (B₁.ctx_lt _ (hX (paths i).start_mem))).2
      · intro b₁ hb₁ b₂ hb₂ hne
        obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hb₁
        obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hb₂
        rw [hBfn_eq i, hBfn_eq j]
        exact hS_disj i j (fun h => hne (by rw [h]))
      · intro b hb
        obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hb
        rw [hBfn_eq i]
    have htp_eq := lemma_14_2_terminalPartitions B₁ B₂ hZ htf
    have hreal₂ : tp.Realizes H₂ := by
      have : tp ∈ terminalPartitions H₁ Z := hreal₁
      rw [htp_eq] at this
      exact this
    obtain ⟨B₂_br, _, hB₂_conn, hB₂_disj, hB₂_inter⟩ := hreal₂
    have hex_path : ∀ i : Fin k, ∃ p : H₂.XYPath X Y,
        ∀ v ∈ p.walk.support, v ∈ B₂_br (blk i) := by
      intro i
      have hbi : blk i ∈ tp.blocks := Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩
      have hstart_in : (paths i).start ∈ B₂_br (blk i) := by
        have h1 : (paths i).start ∈ blk i := Finset.mem_inter.mpr
          ⟨List.mem_toFinset.mpr (paths i).walk.start_mem_support,
           Finset.mem_union_left Y (paths i).start_mem⟩
        exact (Finset.mem_inter.mp ((hB₂_inter _ hbi).symm ▸ h1)).1
      have hfin_in : (paths i).finish ∈ B₂_br (blk i) := by
        have h1 : (paths i).finish ∈ blk i := Finset.mem_inter.mpr
          ⟨List.mem_toFinset.mpr (paths i).walk.end_mem_support,
           Finset.mem_union_right X (paths i).finish_mem⟩
        exact (Finset.mem_inter.mp ((hB₂_inter _ hbi).symm ▸ h1)).1
      obtain ⟨w⟩ := (hB₂_conn _ hbi).preconnected ⟨_, hstart_in⟩ ⟨_, hfin_in⟩
      let emb := SimpleGraph.Embedding.induce (G := H₂.adj) (B₂_br (blk i) : Set ℕ)
      let w' := (w.map emb.toHom).toPath
      refine ⟨⟨(paths i).start, (paths i).finish, (paths i).start_mem, (paths i).finish_mem,
        w'.1, w'.2⟩, fun v hv => ?_⟩
      have hv' := SimpleGraph.Walk.support_toPath_subset_support _ hv
      have hsupp : ∀ {a b : (B₂_br (blk i) : Set ℕ)}
          (p : (H₂.adj.induce (B₂_br (blk i) : Set ℕ)).Walk a b),
          ∀ x ∈ (p.map emb.toHom).support, x ∈ B₂_br (blk i) := by
        intro a b p
        induction p with
        | @nil u =>
          intro x hx
          simp only [SimpleGraph.Walk.map_nil, SimpleGraph.Walk.support_nil, List.mem_singleton] at hx
          exact hx ▸ u.2
        | @cons u v' w' _ p ih =>
          intro x hx
          simp only [SimpleGraph.Walk.map_cons, SimpleGraph.Walk.support_cons, List.mem_cons] at hx
          rcases hx with rfl | hx
          · exact u.2
          · exact ih x hx
      exact hsupp w v hv'
    choose P' hP'_sub using hex_path
    refine ⟨P', fun i j hij v hvi hvj => ?_⟩
    have hbi : blk i ∈ tp.blocks := Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩
    have hbj : blk j ∈ tp.blocks := Finset.mem_image.mpr ⟨j, Finset.mem_univ _, rfl⟩
    have hne : blk i ≠ blk j := fun h => hij (hblk_inj h)
    exact Finset.disjoint_left.mp (hB₂_disj _ hbi _ hbj hne) (hP'_sub i v hvi) (hP'_sub j v hvj)
  exact ⟨hdir hG₁ hG₂ A₁ A₂ hterm, hdir hG₂ hG₁ A₂ A₁ (fun i => (hterm i).symm)⟩

/-- Helper: convert a `MinorDecomp.Path` into a simple path walk in `G.adj`. -/
theorem societyPath_to_walk {G : Graph} {P : Path}
    (hP : P.IsPathIn G {v | v < G.n} {j | j < G.m}) :
    ∃ w : G.adj.Walk P.first P.last, w.IsPath ∧ w.support = P.verts := by
  have hEL : P.edges.length + 1 = P.verts.length := hP.2.2.1
  have hprefix : ∀ k (hk : k < P.verts.length),
      ∃ w : G.adj.Walk (P.verts[0]'(List.length_pos_of_ne_nil hP.1)) (P.verts[k]'hk),
        w.support = P.verts.take (k + 1) := by
    intro k
    induction k with
    | zero =>
      intro hk
      refine ⟨SimpleGraph.Walk.nil, ?_⟩
      simp only [SimpleGraph.Walk.support_nil]
      have htake1 : ∀ (l : List ℕ) (h : 0 < l.length), [l[0]'h] = l.take 1 := fun l h => by
        cases l with
        | nil => simp at h
        | cons a t => rfl
      exact htake1 P.verts hk
    | succ k ih =>
      intro hk
      obtain ⟨w, hw⟩ := ih (by omega)
      have hkE : k < P.edges.length := by omega
      obtain ⟨hm, _, hJ⟩ := hP.2.2.2.2 ⟨k, hkE⟩
      have hd0 : P.verts.getD k 0 = P.verts[k]'(by omega) := by
        simp [List.getD_eq_getElem?_getD, show k < P.verts.length by omega]
      have hd1 : P.verts.getD (k + 1) 0 = P.verts[k + 1]'hk := by
        simp [List.getD_eq_getElem?_getD, hk]
      rw [hd0, hd1] at hJ
      have hne : P.verts[k]'(by omega) ≠ P.verts[k + 1]'hk := fun h => by
        have := (List.Nodup.getElem_inj_iff hP.2.1).mp h; omega
      have hadj : G.adj.Adj (P.verts[k]'(by omega)) (P.verts[k + 1]'hk) :=
        ⟨hne, G.edge ⟨P.edges[k]'hkE, hm⟩, List.getElem_mem hm, hJ⟩
      refine ⟨w.append (SimpleGraph.Walk.cons hadj SimpleGraph.Walk.nil), ?_⟩
      rw [SimpleGraph.Walk.support_append, hw]
      simp only [SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil, List.tail_cons]
      rw [List.take_succ_eq_append_getElem hk]
  have hpos : 0 < P.verts.length := List.length_pos_of_ne_nil hP.1
  obtain ⟨w, hw⟩ := hprefix (P.verts.length - 1) (by omega)
  have hfirst : P.verts[0]'hpos = P.first := by
    have hhd : ∀ (l : List ℕ) (h : 0 < l.length), l[0]'h = l.headD 0 := fun l h => by
      cases l with
      | nil => simp at h
      | cons a t => rfl
    exact hhd P.verts hpos
  have hlast : P.verts[P.verts.length - 1]'(by omega) = P.last := by
    unfold Path.last
    have hgl : ∀ l : List ℕ, ∀ h : l ≠ [], l.getLastD 0 = l.getLast h := by
      intro l h; induction l with
      | nil => exact (h rfl).elim
      | cons a t ih =>
        cases t with
        | nil => rfl
        | cons b t' => exact ih (List.cons_ne_nil b t')
    rw [hgl _ hP.1, List.getLast_eq_getElem]
  have hw_eq : w.support = P.verts := by
    rw [hw, show P.verts.length - 1 + 1 = P.verts.length by omega, List.take_length]
  let w' : G.adj.Walk P.first P.last := w.copy hfirst hlast
  have hw'_supp : w'.support = P.verts := by simp [w', hw_eq]
  exact ⟨w', SimpleGraph.Walk.IsPath.mk' (hw'_supp ▸ hP.2.1), hw'_supp⟩

/-- Exchanging pieces with equal terminal partitions preserves `HasCross` on any society vertex list
`Ω` contained in the context. -/
theorem exchange_hasCross_iff {ι : Type} {G₁ G₂ : Graph} {C : Context}
    {ports : ι → Finset ℕ} {P₁ P₂ : ∀ i : ι, Piece (ports i)}
    (hG₁ : G₁.IsValid) (hG₂ : G₂.IsValid)
    (A₁ : Assembly G₁ C ports P₁) (A₂ : Assembly G₂ C ports P₂)
    (hterm : ∀ i : ι, (P₁ i).terminalFolio = (P₂ i).terminalFolio)
    {Ω : List ℕ} (hΩ : Ω.toFinset ⊆ C.verts) :
    (Society.mk G₁ Ω).HasCross ↔ (Society.mk G₂ Ω).HasCross := by
  classical
  have hdir : ∀ {H₁ H₂ : Graph} {Q₁ Q₂ : ∀ i : ι, Piece (ports i)},
      H₁.IsValid → H₂.IsValid →
      Assembly H₁ C ports Q₁ → Assembly H₂ C ports Q₂ →
      (∀ i, (Q₁ i).terminalFolio = (Q₂ i).terminalFolio) →
      (Society.mk H₁ Ω).HasCross → (Society.mk H₂ Ω).HasCross := by
    intro H₁ H₂ Q₁ Q₂ hH₁ hH₂ B₁ B₂ htf
    rintro ⟨R₁, R₂, hR₁, hR₂, hdisj, hne1, hne2, hf1, hl1, hf2, hl2, hcr⟩
    obtain ⟨w₁, hw₁p, hw₁s⟩ := societyPath_to_walk hR₁
    obtain ⟨w₂, hw₂p, hw₂s⟩ := societyPath_to_walk hR₂
    let S₁ : Finset ℕ := R₁.verts.toFinset
    let S₂ : Finset ℕ := R₂.verts.toFinset
    let Z : Finset ℕ := Ω.toFinset
    let b₁ : Finset ℕ := S₁ ∩ Z
    let b₂ : Finset ℕ := S₂ ∩ Z
    have hS_disj : Disjoint S₁ S₂ := by
      rw [Finset.disjoint_left]
      intro v h1 h2; exact hdisj v (List.mem_toFinset.mp h1) (List.mem_toFinset.mp h2)
    have hb₁_ne : b₁.Nonempty := ⟨R₁.first, Finset.mem_inter.mpr
      ⟨List.mem_toFinset.mpr (hw₁s ▸ w₁.start_mem_support), List.mem_toFinset.mpr hf1⟩⟩
    have hb₂_ne : b₂.Nonempty := ⟨R₂.first, Finset.mem_inter.mpr
      ⟨List.mem_toFinset.mpr (hw₂s ▸ w₂.start_mem_support), List.mem_toFinset.mpr hf2⟩⟩
    have hb_disj : Disjoint b₁ b₂ :=
      hS_disj.mono Finset.inter_subset_left Finset.inter_subset_left
    have hb_ne : b₁ ≠ b₂ := fun h => by
      obtain ⟨v, hv⟩ := hb₁_ne
      exact Finset.disjoint_left.mp hb_disj hv (h ▸ hv)
    let tp : TerminalPartition Z := {
      blocks := {b₁, b₂}
      subset := fun b hb => by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hb
        rcases hb with rfl | rfl <;> exact Finset.inter_subset_right
      nonempty := fun b hb => by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hb
        rcases hb with rfl | rfl <;> assumption
      pairwiseDisjoint := by
        intro x hx y hy hxy
        simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
          Set.mem_singleton_iff] at hx hy
        rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
        · exact (hxy rfl).elim
        · exact hb_disj
        · exact hb_disj.symm
        · exact (hxy rfl).elim
    }
    have hreal₁ : tp.Realizes H₁ := by
      refine ⟨fun b => if b = b₁ then S₁ else S₂, ?_, ?_, ?_, ?_⟩
      · intro b hb v hv
        simp only [tp, Finset.mem_insert, Finset.mem_singleton] at hb
        rcases hb with rfl | rfl
        · simp only [↓reduceIte] at hv; exact hR₁.2.2.2.1 v (List.mem_toFinset.mp hv)
        · simp only [hb_ne.symm, ↓reduceIte] at hv; exact hR₂.2.2.2.1 v (List.mem_toFinset.mp hv)
      · intro b hb
        simp only [tp, Finset.mem_insert, Finset.mem_singleton] at hb
        rcases hb with rfl | rfl
        · simp only [↓reduceIte]
          have := (walk_support_connected hH₁ w₁ (B₁.ctx_lt _ (hΩ (List.mem_toFinset.mpr hf1)))).2
          simpa [S₁, hw₁s] using this
        · simp only [hb_ne.symm, ↓reduceIte]
          have := (walk_support_connected hH₁ w₂ (B₁.ctx_lt _ (hΩ (List.mem_toFinset.mpr hf2)))).2
          simpa [S₂, hw₂s] using this
      · intro x hx y hy hxy
        simp only [tp, Finset.mem_insert, Finset.mem_singleton] at hx hy
        rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
        · exact (hxy rfl).elim
        · simp only [↓reduceIte, hb_ne.symm]; exact hS_disj
        · simp only [↓reduceIte, hb_ne.symm]; exact hS_disj.symm
        · exact (hxy rfl).elim
      · intro b hb
        simp only [tp, Finset.mem_insert, Finset.mem_singleton] at hb
        rcases hb with rfl | rfl
        · simp only [↓reduceIte]; rfl
        · simp only [hb_ne.symm, ↓reduceIte]; rfl
    have hreal₂ : tp.Realizes H₂ := by
      have : tp ∈ terminalPartitions H₁ Z := hreal₁
      rw [lemma_14_2_terminalPartitions B₁ B₂ hΩ htf] at this
      exact this
    obtain ⟨B₂_br, _, hB₂_conn, hB₂_disj, hB₂_inter⟩ := hreal₂
    have hb₁_m : b₁ ∈ tp.blocks := Finset.mem_insert_self _ _
    have hb₂_m : b₂ ∈ tp.blocks := Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
    have extract : ∀ {b : Finset ℕ} (hb : b ∈ tp.blocks) {u v : ℕ}, u ∈ b → v ∈ b →
        ∃ Q : Path, Q.IsPathIn H₂ {x | x < H₂.n} {j | j < H₂.m} ∧
          (∀ x ∈ Q.verts, x ∈ B₂_br b) ∧ Q.first = u ∧ Q.last = v := by
      intro b hb u v hu hv
      have hu' : u ∈ B₂_br b := (Finset.mem_inter.mp ((hB₂_inter b hb).symm ▸ hu)).1
      have hv' : v ∈ B₂_br b := (Finset.mem_inter.mp ((hB₂_inter b hb).symm ▸ hv)).1
      obtain ⟨w⟩ := (hB₂_conn b hb).preconnected ⟨u, hu'⟩ ⟨v, hv'⟩
      let w' := (w.map (SimpleGraph.Embedding.induce (B₂_br b : Set ℕ)).toHom).toPath
      have hu_lt : u < H₂.n := B₂.ctx_lt u (hΩ (tp.subset b hb hu))
      obtain ⟨Q, hQ, hQv, hQf, hQl⟩ := walk_to_societyPath hH₂ w'.1 w'.2 hu_lt
      refine ⟨Q, hQ, fun x hx => ?_, hQf, hQl⟩
      rw [hQv] at hx
      have hx' := SimpleGraph.Walk.support_toPath_subset_support _ hx
      rw [SimpleGraph.Walk.support_map, List.mem_map] at hx'
      obtain ⟨t, _, rfl⟩ := hx'
      exact t.2
    obtain ⟨Q₁, hQ₁, hQ₁B, hQ₁f, hQ₁l⟩ := extract hb₁_m
      (Finset.mem_inter.mpr ⟨List.mem_toFinset.mpr (hw₁s ▸ w₁.start_mem_support), List.mem_toFinset.mpr hf1⟩)
      (Finset.mem_inter.mpr ⟨List.mem_toFinset.mpr (hw₁s ▸ w₁.end_mem_support), List.mem_toFinset.mpr hl1⟩)
    obtain ⟨Q₂, hQ₂, hQ₂B, hQ₂f, hQ₂l⟩ := extract hb₂_m
      (Finset.mem_inter.mpr ⟨List.mem_toFinset.mpr (hw₂s ▸ w₂.start_mem_support), List.mem_toFinset.mpr hf2⟩)
      (Finset.mem_inter.mpr ⟨List.mem_toFinset.mpr (hw₂s ▸ w₂.end_mem_support), List.mem_toFinset.mpr hl2⟩)
    exact ⟨Q₁, Q₂, hQ₁, hQ₂,
      fun v h1 h2 => Finset.disjoint_left.mp (hB₂_disj b₁ hb₁_m b₂ hb₂_m hb_ne) (hQ₁B v h1) (hQ₂B v h2),
      hQ₁f ▸ hQ₁l ▸ hne1, hQ₂f ▸ hQ₂l ▸ hne2,
      hQ₁f ▸ hf1, hQ₁l ▸ hl1, hQ₂f ▸ hf2, hQ₂l ▸ hl2,
      hQ₁f ▸ hQ₁l ▸ hQ₂f ▸ hQ₂l ▸ hcr⟩
  exact ⟨hdir hG₁ hG₂ A₁ A₂ hterm, hdir hG₂ hG₁ A₂ A₁ (fun i => (hterm i).symm)⟩

/-- Exchanging pieces with equal terminal partitions preserves `HasProperCross`. -/
theorem exchange_hasProperCross_iff {ι : Type} {G₁ G₂ : Graph} {C : Context}
    {ports : ι → Finset ℕ} {P₁ P₂ : ∀ i : ι, Piece (ports i)}
    (hG₁ : G₁.IsValid) (hG₂ : G₂.IsValid)
    (A₁ : Assembly G₁ C ports P₁) (A₂ : Assembly G₂ C ports P₂)
    (hterm : ∀ i : ι, (P₁ i).terminalFolio = (P₂ i).terminalFolio)
    {Ω : List ℕ} (hΩ_nd : Ω.Nodup) (hΩ : Ω.toFinset ⊆ C.verts) :
    (Society.mk G₁ Ω).HasProperCross ↔ (Society.mk G₂ Ω).HasProperCross := by
  have hS₁ : (Society.mk G₁ Ω).IsValid := ⟨hG₁, hΩ_nd, fun v hv => A₁.ctx_lt v (hΩ (List.mem_toFinset.mpr hv))⟩
  have hS₂ : (Society.mk G₂ Ω).IsValid := ⟨hG₂, hΩ_nd, fun v hv => A₂.ctx_lt v (hΩ (List.mem_toFinset.mpr hv))⟩
  rw [Society.hasProperCross_iff_hasCross hS₁, Society.hasProperCross_iff_hasCross hS₂]
  exact exchange_hasCross_iff hG₁ hG₂ A₁ A₂ hterm hΩ

/-- Exchanging pieces with equal terminal partitions preserves `Society.depth` on any valid
boundary `Ω` contained in the context (via `lemma_8_5` and `exchange_hasDisjointPaths_iff`). -/
theorem exchange_society_depth_eq {ι : Type} {G₁ G₂ : Graph} {C : Context}
    {ports : ι → Finset ℕ} {P₁ P₂ : ∀ i : ι, Piece (ports i)}
    (hG₁ : G₁.IsValid) (hG₂ : G₂.IsValid)
    (A₁ : Assembly G₁ C ports P₁) (A₂ : Assembly G₂ C ports P₂)
    (hterm : ∀ i : ι, (P₁ i).terminalFolio = (P₂ i).terminalFolio)
    {Ω : List ℕ} (hΩ_nd : Ω.Nodup) (hΩ : Ω.toFinset ⊆ C.verts) :
    (Society.mk G₁ Ω).depth = (Society.mk G₂ Ω).depth := by
  have hS₁ : (Society.mk G₁ Ω).IsValid := ⟨hG₁, hΩ_nd, fun v hv => A₁.ctx_lt v (hΩ (List.mem_toFinset.mpr hv))⟩
  have hS₂ : (Society.mk G₂ Ω).IsValid := ⟨hG₂, hΩ_nd, fun v hv => A₂.ctx_lt v (hΩ (List.mem_toFinset.mpr hv))⟩
  rw [lemma_8_5 hS₁, lemma_8_5 hS₂]
  unfold Society.maxIntervalCut
  congr 1
  ext m
  simp only [Set.mem_ofPred_eq]
  have hcut_eq : ∀ A B : Finset ℕ, IsIntervalPartition Ω A B → G₁.minCut A B = G₂.minCut A B := by
    intro A B hpart
    have hA : A ⊆ C.verts := fun v hv => hΩ (hpart.2.2.2.2.2 ▸ Finset.mem_union_left B hv)
    have hB : B ⊆ C.verts := fun v hv => hΩ (hpart.2.2.2.2.2 ▸ Finset.mem_union_right A hv)
    have hA₁ : A ⊆ Finset.range G₁.n := fun v hv => Finset.mem_range.mpr (A₁.ctx_lt v (hA hv))
    have hB₁ : B ⊆ Finset.range G₁.n := fun v hv => Finset.mem_range.mpr (A₁.ctx_lt v (hB hv))
    have hA₂ : A ⊆ Finset.range G₂.n := fun v hv => Finset.mem_range.mpr (A₂.ctx_lt v (hA hv))
    have hB₂ : B ⊆ Finset.range G₂.n := fun v hv => Finset.mem_range.mpr (A₂.ctx_lt v (hB hv))
    apply le_antisymm
    · exact (Graph.hasDisjointPaths_iff_le_minCut hG₂ hA₂ hB₂).mp
        ((exchange_hasDisjointPaths_iff hG₁ hG₂ A₁ A₂ hterm hA hB _).mp
          ((Graph.hasDisjointPaths_iff_le_minCut hG₁ hA₁ hB₁).mpr le_rfl))
    · exact (Graph.hasDisjointPaths_iff_le_minCut hG₁ hA₁ hB₁).mp
        ((exchange_hasDisjointPaths_iff hG₁ hG₂ A₁ A₂ hterm hA hB _).mpr
          ((Graph.hasDisjointPaths_iff_le_minCut hG₂ hA₂ hB₂).mpr le_rfl))
  constructor
  · rintro ⟨A, B, hpart, rfl⟩; exact ⟨A, B, hpart, (hcut_eq A B hpart).symm⟩
  · rintro ⟨A, B, hpart, rfl⟩; exact ⟨A, B, hpart, hcut_eq A B hpart⟩

end

end MinorDecomp
