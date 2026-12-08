module

public import MinorDecomp.Folio.Basic
import MinorDecomp.Wram.FastArithHook

/-!
# Gluing pieces to a context along named terminals

This file defines the assembly of pieces glued to a context along their named terminals, as in
Lemma 14.2 (Replacement along an attachment set) of M. Hajiaghayi and M. JafariRaviz, *Graph Minor
Decomposition in Almost-Linear Time* (version of November 27, 2026), Section 14:

> Let subgraphs be joined to a common graph along specified attachment sets, with disjoint
> interiors. Replacing each subgraph by one that realizes the same disjoint terminal partitions on
> its attachment set preserves every family of disjoint connected sets such that each connected set
> contains at least one prescribed terminal and every prescribed terminal lies in the common graph.

## Main definitions

* `Piece ports`: a valid graph `graph` together with an injective terminal map `portVert` sending
  each terminal name in `ports` to its vertex in `graph`. Its detail-`d` folio and terminal folio on
  the terminal names `ports` are `Piece.folio` and `Piece.terminalFolio`.
* `Context`: a finite set of context vertices `verts` together with the context adjacency relation
  `adj` supported on `verts` (`Context.ofGraph` constructs one from a valid `Graph`).
* `Assembly G C ports P`: a specification that `G` is formed by gluing the family of pieces `P` to
  the context `C` along their named terminals `ports i ⊆ C.verts`, with disjoint private parts,
  every piece meeting the rest only in its terminals, every vertex of `G` coming from `C` or a
  piece, and every adjacency of `G` supplied by `C` or a piece (covering both multigraph assemblies
  with separate edge copies and simple-graph assemblies where parallel terminal edges are merged).
* `assemble`: a concrete construction gluing a valid context `Graph` and a finite list `Fin k` of
  pieces into a valid `Graph`, together with `assemble_assembly` proving it satisfies `Assembly`
  (which also witnesses that the hypotheses of `Assembly` and Lemma 14.2 are non-vacuous).
-/

@[expose] public section

namespace MinorDecomp

/-! ## Pieces and contexts -/

/-- A piece to be glued along named terminals `ports`: a valid graph `graph` and an injective map
`portVert` identifying each terminal name in `ports` with a vertex of `graph`. -/
structure Piece (ports : Finset ℕ) where
  /-- The graph of the piece. -/
  graph : Graph
  /-- The vertex of `graph` corresponding to each terminal name in `ports`. -/
  portVert : ℕ → ℕ
  /-- Every edge end of `graph` is a vertex of `graph`. -/
  valid : graph.IsValid
  /-- Every terminal maps to a vertex of `graph`. -/
  portVert_lt : ∀ p ∈ ports, portVert p < graph.n
  /-- Distinct terminal names map to distinct vertices of `graph`. -/
  portVert_inj : Set.InjOn portVert ports

namespace Piece

/-- The detail-`d` folio of a piece on its external terminal names `ports`. -/
def folio {ports : Finset ℕ} (P : Piece ports) (d : ℕ) : Set (RowClass ports) :=
  folioVia P.graph ports P.portVert P.portVert_inj d

/-- The realized terminal partitions of a piece on its external terminal names `ports`. -/
def terminalFolio {ports : Finset ℕ} (P : Piece ports) : Set (RowClass ports) :=
  terminalFolioVia P.graph ports P.portVert P.portVert_inj

end Piece

/-- A context to which pieces are glued (Lemma 14.2): a finite set of vertices `verts` and an
adjacency relation `adj` supported on `verts`. -/
structure Context where
  /-- The context vertices (containing all global names and all piece terminals). -/
  verts : Finset ℕ
  /-- The adjacencies supplied by the context itself. -/
  adj : SimpleGraph ℕ
  /-- Every context adjacency joins vertices in `verts`. -/
  adj_verts : ∀ u v, adj.Adj u v → u ∈ verts ∧ v ∈ verts

/-- View a valid graph `C` as a context with vertex set `{0, …, C.n - 1}` and adjacency `C.adj`. -/
def Context.ofGraph (C : Graph) (hC : C.IsValid) : Context where
  verts := Finset.range C.n
  adj := C.adj
  adj_verts _ _ h := by
    rcases h with ⟨_, e, he, hj⟩
    rcases hC e he with ⟨h1, h2⟩
    rcases hj with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨Finset.mem_range.2 h1, Finset.mem_range.2 h2⟩
    · exact ⟨Finset.mem_range.2 h2, Finset.mem_range.2 h1⟩

/-! ## Assemblies -/

/-- `Assembly G C ports P` states that the graph `G` is formed by gluing the pieces `P i` to the
context `C` along their named terminals `ports i ⊆ C.verts` (Lemma 14.2):
* each piece `P i` embeds injectively into `V(G)` via `emb i`, sending each terminal vertex
  `(P i).portVert p` to `p ∈ ports i`;
* a piece meets `C.verts` only in its terminals (`emb_mem_ctx`);
* distinct pieces have disjoint private parts (`private_disjoint`);
* every vertex of `G` lies in `C.verts` or in some piece (`vert_cover`);
* the adjacencies of `G` are precisely those supplied by `C` or by some piece (`adj_iff`). -/
structure Assembly {ι : Type} (G : Graph) (C : Context)
    (ports : ι → Finset ℕ) (P : ∀ i : ι, Piece (ports i)) where
  /-- All terminals of every piece lie in the context. -/
  ports_subset : ∀ i, ports i ⊆ C.verts
  /-- Every context vertex is a vertex of `G`. -/
  ctx_lt : ∀ v ∈ C.verts, v < G.n
  /-- Vertex embedding of piece `i` into `G`. -/
  emb : ι → ℕ → ℕ
  /-- Every vertex of piece `i` embeds into `V(G)`. -/
  emb_lt : ∀ i v, v < (P i).graph.n → emb i v < G.n
  /-- The embedding of piece `i` is injective on its vertices. -/
  emb_inj : ∀ i, Set.InjOn (emb i) (Set.Iio (P i).graph.n)
  /-- Each terminal vertex of piece `i` embeds to its context terminal name. -/
  emb_port : ∀ i, ∀ p ∈ ports i, emb i ((P i).portVert p) = p
  /-- Piece `i` meets the context only at its terminal vertices. -/
  emb_mem_ctx : ∀ i v, v < (P i).graph.n →
    (emb i v ∈ C.verts ↔ ∃ p ∈ ports i, (P i).portVert p = v)
  /-- Distinct pieces have disjoint private parts (any shared vertex lies in the context). -/
  private_disjoint : ∀ i j, i ≠ j → ∀ u < (P i).graph.n, ∀ v < (P j).graph.n,
    emb i u = emb j v → emb i u ∈ C.verts
  /-- Every vertex of `G` belongs to the context or to some piece. -/
  vert_cover : ∀ w < G.n, w ∈ C.verts ∨ ∃ i, ∃ v < (P i).graph.n, emb i v = w
  /-- An adjacency holds in `G` iff it is supplied by the context or by some piece. -/
  adj_iff : ∀ u v, G.adj.Adj u v ↔
    C.adj.Adj u v ∨
    ∃ i, ∃ a < (P i).graph.n, ∃ b < (P i).graph.n,
      (P i).graph.adj.Adj a b ∧ emb i a = u ∧ emb i b = v

namespace Assembly

/-- Every context adjacency is an adjacency in `G`. -/
theorem adj_of_ctx {ι : Type} {G : Graph} {C : Context}
    {ports : ι → Finset ℕ} {P : ∀ i : ι, Piece (ports i)}
    (A : Assembly G C ports P) {u v : ℕ} (h : C.adj.Adj u v) : G.adj.Adj u v :=
  (A.adj_iff u v).2 (Or.inl h)

/-- Every adjacency in a piece maps to an adjacency in `G`. -/
theorem adj_of_piece {ι : Type} {G : Graph} {C : Context}
    {ports : ι → Finset ℕ} {P : ∀ i : ι, Piece (ports i)}
    (A : Assembly G C ports P) (i : ι) {a b : ℕ}
    (ha : a < (P i).graph.n) (hb : b < (P i).graph.n)
    (h : (P i).graph.adj.Adj a b) : G.adj.Adj (A.emb i a) (A.emb i b) :=
  (A.adj_iff _ _).2 (Or.inr ⟨i, a, ha, b, hb, h, rfl, rfl⟩)

/-- A private vertex of piece `i` determines `i` and its preimage uniquely. -/
theorem private_unique {ι : Type} {G : Graph} {C : Context}
    {ports : ι → Finset ℕ} {P : ∀ i : ι, Piece (ports i)}
    (A : Assembly G C ports P) {i j : ι} {u v : ℕ}
    (hu : u < (P i).graph.n) (hv : v < (P j).graph.n)
    (hpriv : A.emb i u ∉ C.verts) (heq : A.emb i u = A.emb j v) :
    i = j := by
  by_contra hne
  exact hpriv (A.private_disjoint i j hne u hu v hv heq)

/-- Any edge of `G` incident to a private vertex of piece `i` is supplied by piece `i`. -/
theorem private_adj_from_piece {ι : Type} {G : Graph} {C : Context}
    {ports : ι → Finset ℕ} {P : ∀ i : ι, Piece (ports i)}
    (A : Assembly G C ports P) {i : ι} {u w : ℕ}
    (hu : u < (P i).graph.n) (hpriv : A.emb i u ∉ C.verts)
    (hadj : G.adj.Adj (A.emb i u) w) :
    ∃ b < (P i).graph.n, A.emb i b = w ∧ (P i).graph.adj.Adj u b := by
  rcases (A.adj_iff _ _).1 hadj with hctx | ⟨j, a, ha, b, hb, hab, h1, h2⟩
  · exact absurd (C.adj_verts _ _ hctx).1 hpriv
  · have hij : i = j := A.private_unique hu ha hpriv h1.symm
    subst hij
    have hua : u = a := A.emb_inj i hu ha h1.symm
    subst hua
    exact ⟨b, hb, h2, hab⟩

end Assembly

/-! ## Constructive assembly of a context graph and `k` pieces -/

/-- The deduplicated list of private (non-terminal) vertices of a piece `P`. -/
def Piece.privList {ports : Finset ℕ} (P : Piece ports) : List ℕ :=
  (List.range P.graph.n).filter fun v => decide (v ∉ ports.image P.portVert)

theorem Piece.mem_privList {ports : Finset ℕ} (P : Piece ports) {v : ℕ} :
    v ∈ P.privList ↔ v < P.graph.n ∧ ¬ ∃ p ∈ ports, P.portVert p = v := by
  simp [Piece.privList, Finset.mem_image]

theorem Piece.privList_nodup {ports : Finset ℕ} (P : Piece ports) : P.privList.Nodup :=
  (List.nodup_range).filter _

/-- The starting vertex index for the private vertices of piece `i` in `assemble`. -/
def assembleOffset (C : Graph) {k : ℕ} (ports : Fin k → Finset ℕ)
    (P : ∀ i : Fin k, Piece (ports i)) (i : Fin k) : ℕ :=
  C.n + ∑ j ∈ Finset.univ.filter (· < i), (P j).privList.length

/-- The total number of vertices in `assemble C ports P`. -/
def assembleVerts (C : Graph) {k : ℕ} (ports : Fin k → Finset ℕ)
    (P : ∀ i : Fin k, Piece (ports i)) : ℕ :=
  C.n + ∑ j : Fin k, (P j).privList.length

/-- The vertex embedding of piece `i` into `assemble C ports P`: terminal vertices map to their
context terminal names, and private vertices map to consecutive fresh indices starting at
`assembleOffset`.
-/
noncomputable def assembleEmb (C : Graph) {k : ℕ} (ports : Fin k → Finset ℕ)
    (P : ∀ i : Fin k, Piece (ports i)) (i : Fin k) (v : ℕ) : ℕ :=
  if h : ∃ p ∈ ports i, (P i).portVert p = v then h.choose
  else assembleOffset C ports P i + (P i).privList.idxOf v

/-- Glue `k` pieces `P` to a context graph `C` along their named terminals
`ports i ⊆ {0, …, C.n - 1}` by giving each piece fresh private vertex numbers and taking the
disjoint union of edges. -/
noncomputable def assemble (C : Graph) {k : ℕ} (ports : Fin k → Finset ℕ)
    (P : ∀ i : Fin k, Piece (ports i)) : Graph where
  n := assembleVerts C ports P
  edges := C.edges ++ (List.finRange k).flatMap fun i =>
    (P i).graph.edges.map fun e => (assembleEmb C ports P i e.1, assembleEmb C ports P i e.2)

theorem assembleOffset_add_le {C : Graph} {k : ℕ} {ports : Fin k → Finset ℕ}
    {P : ∀ i : Fin k, Piece (ports i)} (i : Fin k) :
    assembleOffset C ports P i + (P i).privList.length ≤ assembleVerts C ports P := by
  unfold assembleOffset assembleVerts
  have hni : i ∉ Finset.univ.filter (· < i) := by simp
  have hsum : ∑ j ∈ insert i (Finset.univ.filter (· < i)), (P j).privList.length =
      (P i).privList.length + ∑ j ∈ Finset.univ.filter (· < i), (P j).privList.length :=
    Finset.sum_insert hni
  have hsub : ∑ j ∈ insert i (Finset.univ.filter (· < i)), (P j).privList.length ≤
      ∑ j : Fin k, (P j).privList.length :=
    Finset.sum_le_sum_of_subset (Finset.subset_univ _)
  omega

theorem assembleOffset_add_le_of_lt {C : Graph} {k : ℕ} {ports : Fin k → Finset ℕ}
    {P : ∀ i : Fin k, Piece (ports i)} {i j : Fin k} (hij : i < j) :
    assembleOffset C ports P i + (P i).privList.length ≤ assembleOffset C ports P j := by
  unfold assembleOffset
  have hni : i ∉ Finset.univ.filter (· < i) := by simp
  have hsum : ∑ l ∈ insert i (Finset.univ.filter (· < i)), (P l).privList.length =
      (P i).privList.length + ∑ l ∈ Finset.univ.filter (· < i), (P l).privList.length :=
    Finset.sum_insert hni
  have hsub : insert i (Finset.univ.filter (· < i)) ⊆ Finset.univ.filter (· < j) := by
    intro l hl
    simp only [Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and] at hl ⊢
    rcases hl with rfl | hli
    · exact hij
    · exact lt_trans hli hij
  have hle := Finset.sum_le_sum_of_subset (f := fun l => (P l).privList.length) hsub
  omega

theorem assembleEmb_port {C : Graph} {k : ℕ} {ports : Fin k → Finset ℕ}
    {P : ∀ i : Fin k, Piece (ports i)} (i : Fin k) {p : ℕ} (hp : p ∈ ports i) :
    assembleEmb C ports P i ((P i).portVert p) = p := by
  unfold assembleEmb
  have hex : ∃ q ∈ ports i, (P i).portVert q = (P i).portVert p := ⟨p, hp, rfl⟩
  simp only [hex, ↓reduceDIte]
  exact (P i).portVert_inj hex.choose_spec.1 hp hex.choose_spec.2

theorem assembleEmb_priv {C : Graph} {k : ℕ} {ports : Fin k → Finset ℕ}
    {P : ∀ i : Fin k, Piece (ports i)} (i : Fin k) {v : ℕ}
    (hnp : ¬ ∃ p ∈ ports i, (P i).portVert p = v) :
    assembleEmb C ports P i v = assembleOffset C ports P i + (P i).privList.idxOf v := by
  unfold assembleEmb
  simp only [hnp, ↓reduceDIte]

theorem assembleEmb_lt {C : Graph} {k : ℕ} {ports : Fin k → Finset ℕ}
    {P : ∀ i : Fin k, Piece (ports i)}
    (hports : ∀ i, ports i ⊆ Finset.range C.n) (i : Fin k) {v : ℕ} (hv : v < (P i).graph.n) :
    assembleEmb C ports P i v < assembleVerts C ports P := by
  by_cases hp : ∃ p ∈ ports i, (P i).portVert p = v
  · rcases hp with ⟨p, hpi, rfl⟩
    rw [assembleEmb_port i hpi]
    have hlt : p < C.n := Finset.mem_range.1 (hports i hpi)
    unfold assembleVerts
    omega
  · rw [assembleEmb_priv i hp]
    have hmem : v ∈ (P i).privList := (P i).mem_privList.2 ⟨hv, hp⟩
    have hidx : (P i).privList.idxOf v < (P i).privList.length := List.idxOf_lt_length_of_mem hmem
    have hle := assembleOffset_add_le (C := C) (P := P) i
    omega

theorem assembleEmb_inj {C : Graph} {k : ℕ} {ports : Fin k → Finset ℕ}
    {P : ∀ i : Fin k, Piece (ports i)}
    (hports : ∀ i, ports i ⊆ Finset.range C.n) (i : Fin k) :
    Set.InjOn (assembleEmb C ports P i) (Set.Iio (P i).graph.n) := by
  intro u hu v hv heq
  have hu' : u < (P i).graph.n := hu
  have hv' : v < (P i).graph.n := hv
  by_cases hpu : ∃ p ∈ ports i, (P i).portVert p = u <;>
    by_cases hpv : ∃ q ∈ ports i, (P i).portVert q = v
  · rcases hpu with ⟨p, hpi, rfl⟩
    rcases hpv with ⟨q, hqi, rfl⟩
    rw [assembleEmb_port i hpi, assembleEmb_port i hqi] at heq
    rw [heq]
  · rcases hpu with ⟨p, hpi, rfl⟩
    rw [assembleEmb_port i hpi, assembleEmb_priv i hpv] at heq
    have hlt : p < C.n := Finset.mem_range.1 (hports i hpi)
    unfold assembleOffset at heq
    omega
  · rcases hpv with ⟨q, hqi, rfl⟩
    rw [assembleEmb_priv i hpu, assembleEmb_port i hqi] at heq
    have hlt : q < C.n := Finset.mem_range.1 (hports i hqi)
    unfold assembleOffset at heq
    omega
  · rw [assembleEmb_priv i hpu, assembleEmb_priv i hpv] at heq
    have hidx : (P i).privList.idxOf u = (P i).privList.idxOf v := Nat.add_left_cancel heq
    have hmu : u ∈ (P i).privList := (P i).mem_privList.2 ⟨hu', hpu⟩
    have hmv : v ∈ (P i).privList := (P i).mem_privList.2 ⟨hv', hpv⟩
    have h1 := List.getElem_idxOf (List.idxOf_lt_length_of_mem hmu)
    have h2 := List.getElem_idxOf (List.idxOf_lt_length_of_mem hmv)
    rw [← h1, ← h2]
    congr 1

/-- `assemble C ports P` is a valid graph when `C` is valid and all terminals lie in `C`. -/
theorem assemble_isValid {C : Graph} (hC : C.IsValid) {k : ℕ}
    (ports : Fin k → Finset ℕ) (P : ∀ i : Fin k, Piece (ports i))
    (hports : ∀ i, ports i ⊆ Finset.range C.n) :
    (assemble C ports P).IsValid := by
  intro e he
  simp only [assemble, List.mem_append, List.mem_flatMap, List.mem_finRange, true_and,
    List.mem_map] at he
  rcases he with heC | ⟨i, e', he', rfl⟩
  · rcases hC e heC with ⟨h1, h2⟩
    change e.1 < assembleVerts C ports P ∧ e.2 < assembleVerts C ports P
    unfold assembleVerts
    omega
  · rcases (P i).valid e' he' with ⟨h1, h2⟩
    exact ⟨assembleEmb_lt hports i h1, assembleEmb_lt hports i h2⟩

/-- `assemble C ports P` satisfies `Assembly` for the context `Context.ofGraph C hC` and pieces
`P`, witnessing in particular that the `Assembly` contract is satisfiable. -/
noncomputable def assemble_assembly {C : Graph} (hC : C.IsValid) {k : ℕ}
    (ports : Fin k → Finset ℕ) (P : ∀ i : Fin k, Piece (ports i))
    (hports : ∀ i, ports i ⊆ Finset.range C.n) :
    Assembly (assemble C ports P) (Context.ofGraph C hC) ports P where
  ports_subset := hports
  ctx_lt v hv := by
    have hlt : v < C.n := Finset.mem_range.1 hv
    change v < assembleVerts C ports P
    unfold assembleVerts
    omega
  emb := assembleEmb C ports P
  emb_lt i v hv := assembleEmb_lt hports i hv
  emb_inj i := assembleEmb_inj hports i
  emb_port i p hp := assembleEmb_port i hp
  emb_mem_ctx i v hv := by
    change assembleEmb C ports P i v ∈ Finset.range C.n ↔ _
    rw [Finset.mem_range]
    constructor
    · intro hlt
      by_contra hnp
      rw [assembleEmb_priv i hnp] at hlt
      unfold assembleOffset at hlt
      omega
    · rintro ⟨p, hpi, rfl⟩
      rw [assembleEmb_port i hpi]
      exact Finset.mem_range.1 (hports i hpi)
  private_disjoint i j hij u hu v hv heq := by
    change assembleEmb C ports P i u ∈ Finset.range C.n
    rw [Finset.mem_range]
    by_contra hge
    have hpu : ¬ ∃ p ∈ ports i, (P i).portVert p = u := by
      rintro ⟨p, hpi, rfl⟩
      rw [assembleEmb_port i hpi] at hge
      exact hge (Finset.mem_range.1 (hports i hpi))
    have hpv : ¬ ∃ q ∈ ports j, (P j).portVert q = v := by
      rintro ⟨q, hqj, rfl⟩
      rw [assembleEmb_port j hqj] at heq
      rw [heq] at hge
      exact hge (Finset.mem_range.1 (hports j hqj))
    rw [assembleEmb_priv i hpu, assembleEmb_priv j hpv] at heq
    have hmu : u ∈ (P i).privList := (P i).mem_privList.2 ⟨hu, hpu⟩
    have hmv : v ∈ (P j).privList := (P j).mem_privList.2 ⟨hv, hpv⟩
    have hiu : (P i).privList.idxOf u < (P i).privList.length := List.idxOf_lt_length_of_mem hmu
    have hiv : (P j).privList.idxOf v < (P j).privList.length := List.idxOf_lt_length_of_mem hmv
    rcases lt_or_gt_of_ne hij with hlt | hgt
    · have := assembleOffset_add_le_of_lt (C := C) (P := P) hlt
      omega
    · have := assembleOffset_add_le_of_lt (C := C) (P := P) hgt
      omega
  vert_cover w hw := by
    change w < assembleVerts C ports P at hw
    by_cases hC_lt : w < C.n
    · exact Or.inl (Finset.mem_range.2 hC_lt)
    · right
      have hk : 0 < k := by
        by_contra hk0
        have hk' : k = 0 := by omega
        subst hk'
        unfold assembleVerts at hw
        simp at hw
        omega
      let S : Finset (Fin k) := Finset.univ.filter fun i => assembleOffset C ports P i ≤ w
      have h0 : (⟨0, hk⟩ : Fin k) ∈ S := by
        simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
        unfold assembleOffset
        have hemp : Finset.univ.filter (· < (⟨0, hk⟩ : Fin k)) = ∅ := by
          ext j; simp [Fin.lt_def]
        rw [hemp, Finset.sum_empty, add_zero]
        omega
      let i : Fin k := S.max' ⟨⟨0, hk⟩, h0⟩
      have hi_mem : i ∈ S := Finset.max'_mem S ⟨⟨0, hk⟩, h0⟩
      have hi_le : assembleOffset C ports P i ≤ w :=
        (Finset.mem_filter.1 hi_mem).2
      have hi_lt : w < assembleOffset C ports P i + (P i).privList.length := by
        by_contra hge
        by_cases hnext : i.1 + 1 < k
        · let i' : Fin k := ⟨i.1 + 1, hnext⟩
          have hfilt : Finset.univ.filter (· < i') =
              insert i (Finset.univ.filter (· < i)) := by
            ext j
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
              Fin.lt_def, Fin.ext_iff, i']
            omega
          have hoff : assembleOffset C ports P i' =
              assembleOffset C ports P i + (P i).privList.length := by
            unfold assembleOffset
            rw [hfilt, Finset.sum_insert (by simp)]
            omega
          have hi'_mem : i' ∈ S := by
            simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
            omega
          have hle_max : i' ≤ i := Finset.le_max' S i' hi'_mem
          change i.1 + 1 ≤ i.1 at hle_max
          omega
        · have hfull : insert i (Finset.univ.filter (· < i)) = Finset.univ := by
            ext j
            simp only [Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and,
              iff_true, Fin.lt_def, Fin.ext_iff]
            have hj := j.2
            omega
          have htot : assembleOffset C ports P i + (P i).privList.length =
              assembleVerts C ports P := by
            have hsum : ∑ j ∈ insert i (Finset.univ.filter (· < i)), (P j).privList.length =
                (P i).privList.length + ∑ j ∈ Finset.univ.filter (· < i), (P j).privList.length :=
              Finset.sum_insert (by simp)
            rw [hfull] at hsum
            unfold assembleOffset assembleVerts
            omega
          omega
      let idx := w - assembleOffset C ports P i
      have hidx : idx < (P i).privList.length := by omega
      let v := (P i).privList[idx]'hidx
      have hv_mem : v ∈ (P i).privList := List.getElem_mem hidx
      have hv_spec := (P i).mem_privList.1 hv_mem
      refine ⟨i, v, hv_spec.1, ?_⟩
      rw [assembleEmb_priv i hv_spec.2]
      have hidx_eq : (P i).privList.idxOf v = idx :=
        List.Nodup.idxOf_getElem (P i).privList_nodup idx hidx
      rw [hidx_eq]
      omega
  adj_iff u v := by
    constructor
    · rintro ⟨hne, e, he, hj⟩
      simp only [assemble, List.mem_append, List.mem_flatMap, List.mem_finRange, true_and,
        List.mem_map] at he
      rcases he with heC | ⟨i, e', he', rfl⟩
      · exact Or.inl ⟨hne, e, heC, hj⟩
      · rcases (P i).valid e' he' with ⟨h1, h2⟩
        rcases hj with ⟨h1', h2'⟩ | ⟨h1', h2'⟩
        · refine Or.inr ⟨i, e'.1, h1, e'.2, h2, ⟨?_, e', he', Or.inl ⟨rfl, rfl⟩⟩, h1', h2'⟩
          intro heq
          exact hne (by rw [← h1', ← h2', heq])
        · refine Or.inr ⟨i, e'.2, h2, e'.1, h1, ⟨?_, e', he', Or.inr ⟨rfl, rfl⟩⟩, h2', h1'⟩
          intro heq
          exact hne (by rw [← h1', ← h2', heq])
    · rintro (⟨hne, e, he, hj⟩ | ⟨i, a, ha, b, hb, ⟨hne, e', he', hj⟩, rfl, rfl⟩)
      · exact ⟨hne, e, List.mem_append_left _ he, hj⟩
      · refine ⟨?_, (assembleEmb C ports P i e'.1, assembleEmb C ports P i e'.2), ?_, ?_⟩
        · intro heq
          exact hne (assembleEmb_inj hports i ha hb heq)
        · refine List.mem_append_right _ ?_
          simp only [List.mem_flatMap, List.mem_finRange, true_and, List.mem_map]
          exact ⟨i, e', he', rfl⟩
        · rcases hj with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact Or.inl ⟨rfl, rfl⟩
          · exact Or.inr ⟨rfl, rfl⟩

end MinorDecomp
