module

public import MinorDecomp.Flpsz.Section9Flat
import Mathlib.Combinatorics.SimpleGraph.Walk.Operations
import Mathlib.Data.Finset.Card
import Mathlib.Data.List.Nodup
import MinorDecomp.Wram.FastArithHook

/-!
# Section 9 of `[FLPSZ]`: Rooted Topological Minors, Observation 9.1, and Corollary 9.2

This file completes Section 9 of `[FLPSZ]` (Fomin, Lokshtanov, Panolan, Saurabh, and Zehavi,
*Hitting Topological Minors is FPT*, `arXiv:1904.02944v2`, pp. 47–48), together with the rooted
graph and `δ`-folio definitions from Section 4.1 (pp. 19–20):

* `RootedGraph`, `RootedGraph.deleteVerts`, `FinSimpleGraph.edgePairs`,
  `FinSimpleGraph.isolatedVerts`, `RootedTopoMinor`, `RootedTopoMinor.realization`,
  `InDeltaFolio`: rooted graphs, rooted topological minors, and `δ`-folios.
* `WalkDecomp`: structural decomposition of a walk in `G` into maximal subpaths in `G \ A`
  separated by `A`-edges, with exact block-count bound
  `blocks.length ≤ 1 + #(internal vertices in A)` and walk reassembly.
* `observation_9_1`: **Observation 9.1** (`[FLPSZ]`, p. 47), decomposing the realization `J \ A`
  of a rooted topological minor `M : RootedTopoMinor H G` (with `|E(H)| + isolated(H) ≤ δ_star`
  and `|A| ≤ t`) into a `Dis-Paths` solution `P` in `G \ A` with `T.length ≤ δ_star + t` and
  `terminals T ⊆ M.terminals ∪ N_J(A)`, and reassembling any rerouted solution `P'` in
  `(G \ A) \ Z` (preserving exterior vertices and edges outside `U_all`) into a new
  `M' : RootedTopoMinor H (G \ Z)` with `M'.phi = M.phi`, avoiding `Z`, and preserving exterior
  vertices and edges of the realization outside `U_all`.
* `corollary_9_2`: **Corollary 9.2** (`[FLPSZ]`, pp. 47–48), showing that for a wrapped sequence
  of depth `h (2 * (δ_star + t)) + 1` in a normalized `C`-flat decomposition of `G \ A`, `G` and
  `G \ Z` have the exact same `δ_star`-folio, and every witness `M` whose terminals and
  `A`-incident edges avoid `wrapSeqRegion D seq` can be rerouted to a witness `M'` in `G \ Z`
  with identical branch vertices `M'.phi = M.phi` and preserving all realization vertices and edges
  outside `wrapSeqRegion D seq`.
-/

namespace MinorDecomp

/-! ## Rooted graphs, topological minors, and `δ`-folios (`[FLPSZ]`, Section 4.1) -/

@[expose] public section

/-- A *rooted graph* (`[FLPSZ]`, Section 4.1, p. 19): a finite simple graph `graph`, a subset
`roots ⊆ graph.verts` of root vertices, and a labeling `label : ℕ → ℕ` that is injective on
`roots`. -/
structure RootedGraph where
  /-- The underlying finite simple graph. -/
  graph : FinSimpleGraph
  /-- The set of root vertices `R(G)`. -/
  roots : Finset ℕ
  /-- `R(G) ⊆ V(G)`. -/
  roots_sub : roots ⊆ graph.verts
  /-- The root-labeling function `ρ_G`. -/
  label : ℕ → ℕ
  /-- `ρ_G` is injective on `R(G)`. -/
  label_inj : ∀ u ∈ roots, ∀ v ∈ roots, label u = label v → u = v

/-- Deleting a set `Z` of vertices from a rooted graph `G`: deletes `Z` from both `G.graph` and
`G.roots`, keeping `G.label`. When `Z` is disjoint from `G.roots`, the roots are unchanged. -/
def RootedGraph.deleteVerts (G : RootedGraph) (Z : Finset ℕ) : RootedGraph where
  graph := G.graph.deleteVerts Z
  roots := G.roots \ Z
  roots_sub v hv := by
    obtain ⟨hvR, hvZ⟩ := Finset.mem_sdiff.mp hv
    exact FinSimpleGraph.mem_deleteVerts_verts.mpr ⟨G.roots_sub hvR, hvZ⟩
  label := G.label
  label_inj u hu v hv := G.label_inj u (Finset.mem_sdiff.mp hu).1 v (Finset.mem_sdiff.mp hv).1

open Classical in
/-- The set of oriented edge pairs `{(u, v) | u < v ∧ H.adj u v}` of `H`; its cardinality is
`|E(H)|`. -/
noncomputable def FinSimpleGraph.edgePairs (H : FinSimpleGraph) : Finset (ℕ × ℕ) :=
  (H.verts ×ˢ H.verts).filter fun p => p.1 < p.2 ∧ H.adj.Adj p.1 p.2

open Classical in
/-- The set of isolated vertices of `H`. -/
noncomputable def FinSimpleGraph.isolatedVerts (H : FinSimpleGraph) : Finset ℕ :=
  H.verts.filter fun v => ∀ w ∈ H.verts, ¬ H.adj.Adj v w

/-- A witness `(phi, varphi)` that the rooted graph `H` is a *topological minor* of the rooted
graph `G` (`[FLPSZ]`, Section 4.1, p. 20). -/
structure RootedTopoMinor (H G : RootedGraph) where
  /-- Injection `φ : V(H) → V(G)` mapping branch vertices. -/
  phi : ℕ → ℕ
  /-- `φ(V(H)) ⊆ V(G)`. -/
  phi_maps : ∀ h ∈ H.graph.verts, phi h ∈ G.graph.verts
  /-- `φ` is injective on `V(H)`. -/
  phi_inj : ∀ h₁ ∈ H.graph.verts, ∀ h₂ ∈ H.graph.verts, phi h₁ = phi h₂ → h₁ = h₂
  /-- `φ` preserves roots and their labels: `∀ v ∈ R(H), φ(v) ∈ R(G) ∧ ρ_H(v) = ρ_G(φ(v))`. -/
  phi_roots : ∀ h ∈ H.roots, phi h ∈ G.roots ∧ H.label h = G.label (phi h)
  /-- For each edge `{u, v} ∈ E(H)` (oriented with `u < v`), a simple path `ψ({u, v})` in `G`
  between `φ(u)` and `φ(v)`. -/
  varphi : ∀ (u v : ℕ), u < v → H.graph.adj.Adj u v → G.graph.adj.Walk (phi u) (phi v)
  /-- Each `ψ(e)` is a simple path. -/
  varphi_isPath : ∀ u v (hlt : u < v) (hadj : H.graph.adj.Adj u v), (varphi u v hlt hadj).IsPath
  /-- No branch vertex `φ(h)` is an internal vertex of any path `ψ(e)`. -/
  intern_avoid_branch : ∀ u v (hlt : u < v) (hadj : H.graph.adj.Adj u v) (h : ℕ),
    h ∈ H.graph.verts → phi h ∉ (varphi u v hlt hadj).support.tail.dropLast
  /-- Distinct edges of `H` map to internally vertex-disjoint paths. -/
  intern_disjoint : ∀ u₁ v₁ (h1 : u₁ < v₁) (ha1 : H.graph.adj.Adj u₁ v₁)
    u₂ v₂ (h2 : u₂ < v₂) (ha2 : H.graph.adj.Adj u₂ v₂),
    (u₁, v₁) ≠ (u₂, v₂) → ∀ x,
    x ∈ (varphi u₁ v₁ h1 ha1).support.tail.dropLast →
    x ∉ (varphi u₂ v₂ h2 ha2).support.tail.dropLast

/-- The set of branch vertices (terminals) `φ(V(H))` of a rooted topological minor witness `M`. -/
def RootedTopoMinor.terminals {H G : RootedGraph} (M : RootedTopoMinor H G) : Finset ℕ :=
  H.graph.verts.image M.phi

open Classical in
/-- The realization subgraph `J ≤ G` of a rooted topological minor witness `M`. -/
noncomputable def RootedTopoMinor.realization {H G : RootedGraph} (M : RootedTopoMinor H G) :
    FinSimpleGraph where
  verts := M.terminals ∪ H.graph.edgePairs.biUnion fun p =>
    if hp : p.1 < p.2 ∧ H.graph.adj.Adj p.1 p.2 then
      (M.varphi p.1 p.2 hp.1 hp.2).support.toFinset
    else ∅
  adj :=
    { Adj := fun a b => ∃ (p : ℕ × ℕ) (hp : p.1 < p.2 ∧ H.graph.adj.Adj p.1 p.2),
        s(a, b) ∈ (M.varphi p.1 p.2 hp.1 hp.2).edges
      symm := ⟨fun _ _ ⟨p, hp, he⟩ => ⟨p, hp, by rwa [Sym2.eq_swap]⟩⟩
      loopless := ⟨fun a ⟨p, hp, he⟩ =>
        G.graph.adj.loopless.irrefl a ((M.varphi p.1 p.2 hp.1 hp.2).adj_of_mem_edges he)⟩ }
  adj_verts a b := by
    rintro ⟨p, hp, he⟩
    have hp_mem : p ∈ H.graph.edgePairs := by
      simp only [FinSimpleGraph.edgePairs, Finset.mem_filter, Finset.mem_product]
      exact ⟨⟨(H.graph.adj_verts p.1 p.2 hp.2).1, (H.graph.adj_verts p.1 p.2 hp.2).2⟩, hp⟩
    refine ⟨Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨p, hp_mem, ?_⟩),
      Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨p, hp_mem, ?_⟩)⟩
    · rw [dite_eq_left_of_eq_true (eq_true hp), List.mem_toFinset]
      exact (M.varphi p.1 p.2 hp.1 hp.2).fst_mem_support_of_mem_edges he
    · rw [dite_eq_left_of_eq_true (eq_true hp), List.mem_toFinset]
      exact (M.varphi p.1 p.2 hp.1 hp.2).snd_mem_support_of_mem_edges he

/-- `H` belongs to the `δ`-folio of `G` (`[FLPSZ]`, Section 4.1, p. 20):
`|E(H)| + isolated(H) ≤ δ` and `H` is a rooted topological minor of `G`. -/
def InDeltaFolio (δ : ℕ) (G H : RootedGraph) : Prop :=
  H.graph.edgePairs.card + H.graph.isolatedVerts.card ≤ δ ∧ Nonempty (RootedTopoMinor H G)

end

/-! ## Basic properties of `RootedTopoMinor` -/

public section

theorem RootedTopoMinor.realization_le {H G : RootedGraph} (M : RootedTopoMinor H G) :
    M.realization.IsSubgraph G.graph := by
  have hwalk_verts : ∀ {a b : ℕ} (w : G.graph.adj.Walk a b), a ∈ G.graph.verts →
      ∀ x ∈ w.support, x ∈ G.graph.verts := by
    intro a b w ha x hx
    induction w with
    | nil =>
      simp only [SimpleGraph.Walk.support_nil, List.mem_singleton] at hx
      exact hx ▸ ha
    | @cons p q r hpq rest ih =>
      rw [SimpleGraph.Walk.support_cons, List.mem_cons] at hx
      rcases hx with rfl | hx
      · exact ha
      · exact ih (G.graph.adj_verts p q hpq).2 hx
  refine ⟨fun v hv => ?_, fun a b ⟨p, hp, he⟩ => (M.varphi p.1 p.2 hp.1 hp.2).adj_of_mem_edges he⟩
  rcases Finset.mem_union.mp hv with ht | hbi
  · rcases Finset.mem_image.mp ht with ⟨h, hh, rfl⟩
    exact M.phi_maps h hh
  · rcases Finset.mem_biUnion.mp hbi with ⟨p, _, hvp⟩
    split_ifs at hvp with hp
    · exact hwalk_verts (M.varphi p.1 p.2 hp.1 hp.2)
        (M.phi_maps p.1 (H.graph.adj_verts p.1 p.2 hp.2).1) v (List.mem_toFinset.mp hvp)
    · simp at hvp

/-- Distinct edges of a `RootedTopoMinor` map to edge-disjoint paths. -/
theorem RootedTopoMinor.edge_disjoint {H G : RootedGraph} (M : RootedTopoMinor H G)
    {u₁ v₁ u₂ v₂ : ℕ} (h1 : u₁ < v₁) (ha1 : H.graph.adj.Adj u₁ v₁)
    (h2 : u₂ < v₂) (ha2 : H.graph.adj.Adj u₂ v₂) (hne : (u₁, v₁) ≠ (u₂, v₂))
    {e : Sym2 ℕ} (he1 : e ∈ (M.varphi u₁ v₁ h1 ha1).edges) :
    e ∉ (M.varphi u₂ v₂ h2 ha2).edges := by
  intro he2
  induction e using Sym2.ind with
  | _ a b =>
    have h1a := (M.varphi u₁ v₁ h1 ha1).fst_mem_support_of_mem_edges he1
    have h1b := (M.varphi u₁ v₁ h1 ha1).snd_mem_support_of_mem_edges he1
    have h2a := (M.varphi u₂ v₂ h2 ha2).fst_mem_support_of_mem_edges he2
    have h2b := (M.varphi u₂ v₂ h2 ha2).snd_mem_support_of_mem_edges he2
    have hno_int : ∀ x, x ∈ (M.varphi u₁ v₁ h1 ha1).support → x ∈ (M.varphi u₂ v₂ h2 ha2).support →
        (x = M.phi u₁ ∨ x = M.phi v₁) ∧ (x = M.phi u₂ ∨ x = M.phi v₂) := by
      intro x hx1 hx2
      have h1end : x = M.phi u₁ ∨ x = M.phi v₁ := by
        by_contra h
        rw [not_or] at h
        have hx1i := mem_intern_of_mem_support _ (M.varphi_isPath u₁ v₁ h1 ha1) hx1 h.1 h.2
        by_cases h2e : x = M.phi u₂ ∨ x = M.phi v₂
        · rcases h2e with rfl | rfl
          · exact M.intern_avoid_branch u₁ v₁ h1 ha1 u₂ (H.graph.adj_verts _ _ ha2).1 hx1i
          · exact M.intern_avoid_branch u₁ v₁ h1 ha1 v₂ (H.graph.adj_verts _ _ ha2).2 hx1i
        · rw [not_or] at h2e
          have hx2i := mem_intern_of_mem_support _ (M.varphi_isPath u₂ v₂ h2 ha2) hx2 h2e.1 h2e.2
          exact M.intern_disjoint u₁ v₁ h1 ha1 u₂ v₂ h2 ha2 hne x hx1i hx2i
      have h2end : x = M.phi u₂ ∨ x = M.phi v₂ := by
        by_contra h
        rw [not_or] at h
        have hx2i := mem_intern_of_mem_support _ (M.varphi_isPath u₂ v₂ h2 ha2) hx2 h.1 h.2
        rcases h1end with rfl | rfl
        · exact M.intern_avoid_branch u₂ v₂ h2 ha2 u₁ (H.graph.adj_verts _ _ ha1).1 hx2i
        · exact M.intern_avoid_branch u₂ v₂ h2 ha2 v₁ (H.graph.adj_verts _ _ ha1).2 hx2i
      exact ⟨h1end, h2end⟩
    have hab_ne : a ≠ b := G.graph.adj.ne_of_adj ((M.varphi u₁ v₁ h1 ha1).adj_of_mem_edges he1)
    obtain ⟨ha1e, ha2e⟩ := hno_int a h1a h2a
    obtain ⟨hb1e, hb2e⟩ := hno_int b h1b h2b
    have hu1 := (H.graph.adj_verts _ _ ha1).1
    have hv1 := (H.graph.adj_verts _ _ ha1).2
    have hu2 := (H.graph.adj_verts _ _ ha2).1
    have hv2 := (H.graph.adj_verts _ _ ha2).2
    rcases ha1e with rfl | rfl <;> rcases hb1e with rfl | rfl
    · exact hab_ne rfl
    · rcases ha2e with heq1 | heq1 <;> rcases hb2e with heq2 | heq2
      · exact hab_ne (heq1.trans heq2.symm)
      · exact hne (Prod.ext (M.phi_inj _ hu1 _ hu2 heq1) (M.phi_inj _ hv1 _ hv2 heq2))
      · have h1' := M.phi_inj _ hu1 _ hv2 heq1
        have h2' := M.phi_inj _ hv1 _ hu2 heq2
        omega
      · exact hab_ne (heq1.trans heq2.symm)
    · rcases ha2e with heq1 | heq1 <;> rcases hb2e with heq2 | heq2
      · exact hab_ne (heq1.trans heq2.symm)
      · have h1' := M.phi_inj _ hv1 _ hu2 heq1
        have h2' := M.phi_inj _ hu1 _ hv2 heq2
        omega
      · exact hne (Prod.ext (M.phi_inj _ hu1 _ hu2 heq2) (M.phi_inj _ hv1 _ hv2 heq1))
      · exact hab_ne (heq1.trans heq2.symm)
    · exact hab_ne rfl

private theorem rooted_deleteVerts_adj_le (G : RootedGraph) (Z : Finset ℕ) :
    (G.deleteVerts Z).graph.adj ≤ G.graph.adj :=
  (G.graph.deleteVerts_le Z).2

/-- Lifting a `RootedTopoMinor H (G.deleteVerts Z)` back to `G` (the reverse direction of
Corollary 9.2). -/
def RootedTopoMinor.ofDeleteVerts {H G : RootedGraph} {Z : Finset ℕ}
    (M : RootedTopoMinor H (G.deleteVerts Z)) : RootedTopoMinor H G where
  phi := M.phi
  phi_maps h hh := (FinSimpleGraph.mem_deleteVerts_verts.mp (M.phi_maps h hh)).1
  phi_inj := M.phi_inj
  phi_roots h hh := ⟨(Finset.mem_sdiff.mp (M.phi_roots h hh).1).1, (M.phi_roots h hh).2⟩
  varphi u v hlt hadj := (M.varphi u v hlt hadj).map (SimpleGraph.Hom.ofLE (rooted_deleteVerts_adj_le G Z))
  varphi_isPath u v hlt hadj := by
    rw [SimpleGraph.Walk.isPath_def, SimpleGraph.Walk.support_map]
    simpa using (M.varphi_isPath u v hlt hadj).support_nodup
  intern_avoid_branch u v hlt hadj h hh := by
    rw [SimpleGraph.Walk.support_map]; simpa using M.intern_avoid_branch u v hlt hadj h hh
  intern_disjoint u₁ v₁ h1 ha1 u₂ v₂ h2 ha2 hne x := by
    rw [SimpleGraph.Walk.support_map, SimpleGraph.Walk.support_map]
    simpa using M.intern_disjoint u₁ v₁ h1 ha1 u₂ v₂ h2 ha2 hne x

/-! ## Structural walk decomposition along `A` (Observation 9.1) -/

/-- Structural decomposition of a walk in `G` into maximal subpaths in `G \ A` separated by edges
incident to `A`. -/
inductive WalkDecomp (G : FinSimpleGraph) (A : Finset ℕ) : ℕ → ℕ → Type where
  | nilA {a : ℕ} (ha : a ∈ A) : WalkDecomp G A a a
  | stepA {a c b : ℕ} (ha : a ∈ A) (hac : G.adj.Adj a c) (rest : WalkDecomp G A c b) :
      WalkDecomp G A a b
  | blockEnd {a b : ℕ} (q : (G.deleteVerts A).adj.Walk a b) (ha : a ∉ A) : WalkDecomp G A a b
  | blockStep {a t c b : ℕ} (q : (G.deleteVerts A).adj.Walk a t) (ha : a ∉ A)
      (htc : G.adj.Adj t c) (hc : c ∈ A) (rest : WalkDecomp G A c b) :
      WalkDecomp G A a b

namespace WalkDecomp

/-- Reconstruct the original walk in `G` from a `WalkDecomp`. -/
def toWalk {G : FinSimpleGraph} {A : Finset ℕ} :
    ∀ {a b : ℕ}, WalkDecomp G A a b → G.adj.Walk a b
  | _, _, .nilA _ => .nil
  | _, _, .stepA _ hac rest => .cons hac rest.toWalk
  | _, _, .blockEnd q _ => q.map (SimpleGraph.Hom.ofLE (G.deleteVerts_le A).2)
  | _, _, .blockStep q _ htc _ rest =>
    (q.map (SimpleGraph.Hom.ofLE (G.deleteVerts_le A).2)).append (.cons htc rest.toWalk)

/-- The list of `G \ A` blocks (each paired with its endpoints `(s, t)`). -/
def blocks {G : FinSimpleGraph} {A : Finset ℕ} :
    ∀ {a b : ℕ}, WalkDecomp G A a b → List (Σ p : ℕ × ℕ, (G.deleteVerts A).adj.Walk p.1 p.2)
  | _, _, .nilA _ => []
  | _, _, .stepA _ _ rest => rest.blocks
  | a, b, .blockEnd q _ => [⟨(a, b), q⟩]
  | a, _, .blockStep q _ _ _ rest => ⟨(a, _), q⟩ :: rest.blocks

/-- Decompose any walk `w : G.adj.Walk a b` into a `WalkDecomp G A a b`. -/
def ofWalk {G : FinSimpleGraph} (A : Finset ℕ) [DecidablePred (· ∈ A)] :
    ∀ {a b : ℕ}, G.adj.Walk a b → WalkDecomp G A a b
  | a, _, .nil =>
    if ha : a ∈ A then .nilA ha else .blockEnd .nil ha
  | a, _, .cons hab rest =>
    if ha : a ∈ A then
      .stepA ha hab (ofWalk A rest)
    else
      match ofWalk A rest with
      | .nilA hc => .blockStep .nil ha hab hc (.nilA hc)
      | .stepA hc hcd r' => .blockStep .nil ha hab hc (.stepA hc hcd r')
      | .blockEnd q hc =>
        .blockEnd (.cons (FinSimpleGraph.deleteVerts_adj_iff.mpr ⟨hab, ha, hc⟩) q) ha
      | .blockStep q hc htd hd r' =>
        .blockStep (.cons (FinSimpleGraph.deleteVerts_adj_iff.mpr ⟨hab, ha, hc⟩) q) ha htd hd r'

theorem ofWalk_toWalk {G : FinSimpleGraph} (A : Finset ℕ) [DecidablePred (· ∈ A)] :
    ∀ {a b : ℕ} (w : G.adj.Walk a b), (ofWalk A w).toWalk = w
  | _, _, .nil => by
    dsimp only [ofWalk]; split_ifs <;> rfl
  | _, _, .cons hab rest => by
    dsimp only [ofWalk]
    split_ifs with ha
    · dsimp only [toWalk]; rw [ofWalk_toWalk A rest]
    · have ih := ofWalk_toWalk A rest
      cases h : ofWalk A rest with
      | nilA hc => rw [h] at ih; dsimp only [toWalk] at ih ⊢; rw [← ih]; rfl
      | stepA hc hcd r' => rw [h] at ih; dsimp only [toWalk] at ih ⊢; rw [← ih]; rfl
      | blockEnd q hc => rw [h] at ih; dsimp only [toWalk] at ih ⊢; rw [← ih]; rfl
      | blockStep q hc htd hd r' => rw [h] at ih; dsimp only [toWalk] at ih ⊢; rw [← ih]; rfl

/-- Helper: counting internal `A`-vertices on a walk. -/
private theorem filter_tail_dropLast_cons {α : Type*} (p : α → Bool) (a : α) :
    ∀ (l : List α), l ≠ [] →
      ((a :: l).tail.dropLast.filter p).length =
        (l.tail.dropLast.filter p).length +
          (match l with | [] => 0 | [_] => 0 | c :: _ :: _ => if p c then 1 else 0)
  | [], h => absurd rfl h
  | [_], _ => by simp
  | c :: d :: tl, _ => by
    simp only [List.tail_cons, List.dropLast_cons_of_ne_nil (List.cons_ne_nil d tl),
      List.filter_cons]
    cases p c <;> simp

theorem ofWalk_blocks_length_le {G : FinSimpleGraph} (A : Finset ℕ) [DecidablePred (· ∈ A)] :
    ∀ {a b : ℕ} (w : G.adj.Walk a b),
      (ofWalk A w).blocks.length ≤ 1 + (w.support.tail.dropLast.filter (fun x => decide (x ∈ A))).length
  | _, _, .nil => by
    dsimp only [ofWalk]; split_ifs <;> simp [blocks]
  | a, b, .cons (v := c) hab rest => by
    have ih := ofWalk_blocks_length_le A rest
    have hcount := filter_tail_dropLast_cons (fun x => decide (x ∈ A)) a rest.support rest.support_ne_nil
    have hmono : (rest.support.tail.dropLast.filter (fun x => decide (x ∈ A))).length ≤
        ((a :: rest.support).tail.dropLast.filter (fun x => decide (x ∈ A))).length := by
      rw [hcount]; omega
    rw [SimpleGraph.Walk.support_cons]
    dsimp only [ofWalk]
    split_ifs with ha
    · dsimp only [blocks]; omega
    · cases h : ofWalk A rest with
      | nilA hc =>
        dsimp only [blocks]; simp
      | stepA hc hcd r' =>
        have hrest_eq := ofWalk_toWalk A rest
        rw [h] at hrest_eq
        dsimp only [toWalk] at hrest_eq
        have hsupp_rest : ∃ d tl, rest.support = c :: d :: tl := by
          rw [← hrest_eq, SimpleGraph.Walk.support_cons]
          cases hts : r'.toWalk.support with
          | nil => exact absurd hts r'.toWalk.support_ne_nil
          | cons d tl => exact ⟨d, tl, rfl⟩
        rcases hsupp_rest with ⟨d, tl, hsupp⟩
        rw [hsupp] at hcount
        simp only [hc, decide_true, ↓reduceIte] at hcount
        rw [h] at ih
        dsimp only [blocks] at ih ⊢
        rw [hsupp] at ih ⊢
        change r'.blocks.length + 1 ≤ _
        omega
      | blockEnd q hc =>
        rw [h] at ih; simp only [blocks, List.length_cons, List.length_nil] at ih ⊢; omega
      | blockStep q hc htd hd r' =>
        rw [h] at ih; simp only [blocks, List.length_cons] at ih ⊢; omega

/-- Every block `q` of `d` has support and edges contained in `d.toWalk`, is a simple path when
`d.toWalk.IsPath`, and stays outside `A`. -/
theorem mem_blocks_props {G : FinSimpleGraph} {A : Finset ℕ} :
    ∀ {a b : ℕ} (d : WalkDecomp G A a b)
      (blk : Σ p : ℕ × ℕ, (G.deleteVerts A).adj.Walk p.1 p.2),
      blk ∈ d.blocks →
      (∀ x ∈ blk.2.support, x ∈ d.toWalk.support ∧ x ∉ A) ∧
      (∀ e ∈ blk.2.edges, e ∈ d.toWalk.edges) ∧
      (d.toWalk.IsPath → blk.2.IsPath) ∧
      ((blk.1.1 = a ∨ ∃ u ∈ A, s(u, blk.1.1) ∈ d.toWalk.edges) ∧
       (blk.1.2 = b ∨ ∃ u ∈ A, s(blk.1.2, u) ∈ d.toWalk.edges))
  | _, _, .nilA _, _, h => by simp [blocks] at h
  | a, b, .stepA ha hac rest, blk, h => by
    dsimp only [blocks] at h
    obtain ⟨hV, hE, hP, hS, hT⟩ := mem_blocks_props rest blk h
    refine ⟨fun x hx => ⟨by rw [toWalk, SimpleGraph.Walk.support_cons]; exact List.mem_cons_of_mem _ (hV x hx).1,
        (hV x hx).2⟩,
      fun e he => by rw [toWalk, SimpleGraph.Walk.edges_cons]; exact List.mem_cons_of_mem _ (hE e he),
      fun hp => hP (by dsimp only [toWalk] at hp; exact hp.of_cons),
      ⟨?_, ?_⟩⟩
    · rcases hS with rfl | ⟨u, huA, heu⟩
      · exact Or.inr ⟨a, ha, by simp [toWalk, SimpleGraph.Walk.edges_cons]⟩
      · exact Or.inr ⟨u, huA, by rw [toWalk, SimpleGraph.Walk.edges_cons]; exact List.mem_cons_of_mem _ heu⟩
    · rcases hT with rfl | ⟨u, huA, heu⟩
      · exact Or.inl rfl
      · exact Or.inr ⟨u, huA, by rw [toWalk, SimpleGraph.Walk.edges_cons]; exact List.mem_cons_of_mem _ heu⟩
  | a, b, .blockEnd q ha, blk, h => by
    simp only [blocks, List.mem_singleton] at h
    subst h
    have hnoA : ∀ x ∈ q.support, x ∉ A := by
      have hsub : ∀ {u v : ℕ} (w : (G.deleteVerts A).adj.Walk u v), u ∉ A →
          ∀ x ∈ w.support, x ∉ A := by
        intro u v w hu x hx
        induction w with
        | nil => simp at hx; exact hx ▸ hu
        | @cons p r s hpr rest ih =>
          rw [SimpleGraph.Walk.support_cons, List.mem_cons] at hx
          rcases hx with rfl | hx
          · exact hu
          · exact ih (FinSimpleGraph.deleteVerts_adj_iff.mp hpr).2.2 hx
      exact hsub q ha
    refine ⟨fun x hx => ⟨by dsimp only [toWalk]; simpa using hx, hnoA x hx⟩,
      fun e he => by dsimp only [toWalk]; simpa using he,
      fun hp => by
        dsimp only [toWalk] at hp
        rw [SimpleGraph.Walk.isPath_def] at hp ⊢
        simpa using hp,
      ⟨Or.inl rfl, Or.inl rfl⟩⟩
  | a, b, .blockStep q ha htc hc rest, blk, h => by
    simp only [blocks, List.mem_cons] at h
    rcases h with rfl | h
    · have hnoA : ∀ x ∈ q.support, x ∉ A := by
        have hsub : ∀ {u v : ℕ} (w : (G.deleteVerts A).adj.Walk u v), u ∉ A →
            ∀ x ∈ w.support, x ∉ A := by
          intro u v w hu x hx
          induction w with
          | nil => simp at hx; exact hx ▸ hu
          | @cons p r s hpr rest' ih =>
            rw [SimpleGraph.Walk.support_cons, List.mem_cons] at hx
            rcases hx with rfl | hx
            · exact hu
            · exact ih (FinSimpleGraph.deleteVerts_adj_iff.mp hpr).2.2 hx
        exact hsub q ha
      refine ⟨fun x hx => ⟨?_, hnoA x hx⟩, fun e he => ?_, fun hp => ?_,
        ⟨Or.inl rfl, Or.inr ⟨_, hc, ?_⟩⟩⟩
      · dsimp only [toWalk]
        exact (SimpleGraph.Walk.mem_support_append_iff _ _).mpr (Or.inl (by simpa using hx))
      · dsimp only [toWalk]
        rw [SimpleGraph.Walk.edges_append, List.mem_append]
        exact Or.inl (by simpa using he)
      · dsimp only [toWalk] at hp
        have h1 := hp.of_append_left
        rw [SimpleGraph.Walk.isPath_def] at h1 ⊢
        simpa using h1
      · dsimp only [toWalk]
        rw [SimpleGraph.Walk.edges_append, List.mem_append, SimpleGraph.Walk.edges_cons, List.mem_cons]
        exact Or.inr (Or.inl rfl)
    · obtain ⟨hV, hE, hP, hS, hT⟩ := mem_blocks_props rest blk h
      refine ⟨fun x hx => ⟨?_, (hV x hx).2⟩, fun e he => ?_, fun hp => ?_, ⟨?_, ?_⟩⟩
      · dsimp only [toWalk]
        exact (SimpleGraph.Walk.mem_support_append_iff _ _).mpr
          (Or.inr (by rw [SimpleGraph.Walk.support_cons]; exact List.mem_cons_of_mem _ (hV x hx).1))
      · dsimp only [toWalk]
        rw [SimpleGraph.Walk.edges_append, List.mem_append, SimpleGraph.Walk.edges_cons]
        exact Or.inr (List.mem_cons_of_mem _ (hE e he))
      · dsimp only [toWalk] at hp
        exact hP hp.of_append_right.of_cons
      · rcases hS with h1 | ⟨u, huA, heu⟩
        · exact absurd (h1 ▸ hc) (hV blk.1.1 blk.2.start_mem_support).2
        · exact Or.inr ⟨u, huA, by
            dsimp only [toWalk]
            rw [SimpleGraph.Walk.edges_append, List.mem_append, SimpleGraph.Walk.edges_cons]
            exact Or.inr (List.mem_cons_of_mem _ heu)⟩
      · rcases hT with rfl | ⟨u, huA, heu⟩
        · exact Or.inl rfl
        · exact Or.inr ⟨u, huA, by
            dsimp only [toWalk]
            rw [SimpleGraph.Walk.edges_append, List.mem_append, SimpleGraph.Walk.edges_cons]
            exact Or.inr (List.mem_cons_of_mem _ heu)⟩

/-- Distinct blocks of the same path `d` (`d.toWalk.IsPath`) have completely disjoint supports and
disjoint edge sets. -/
theorem blocks_pairwise_disj {G : FinSimpleGraph} {A : Finset ℕ} :
    ∀ {a b : ℕ} (d : WalkDecomp G A a b), d.toWalk.IsPath →
      ∀ (i j : Fin d.blocks.length), i ≠ j →
        (∀ x ∈ d.blocks[i].2.support, x ∉ d.blocks[j].2.support) ∧
        (∀ e ∈ d.blocks[i].2.edges, e ∉ d.blocks[j].2.edges)
  | _, _, .nilA _, _, i, _, _ => Fin.elim0 i
  | _, _, .stepA _ _ rest, hp, i, j, hij =>
    blocks_pairwise_disj rest (by dsimp only [toWalk] at hp; exact hp.of_cons) i j hij
  | _, _, .blockEnd _ _, _, i, j, hij => by
    exfalso; exact hij (Fin.ext (by have hi := i.2; have hj := j.2; simp [blocks] at hi hj; omega))
  | a, b, .blockStep (t := t) (c := c) q ha htc hc rest, hp, i, j, hij => by
    dsimp only [toWalk] at hp
    have hrest_p : rest.toWalk.IsPath := hp.of_append_right.of_cons
    have hnd := hp.support_nodup
    have hq_supp : (q.map (SimpleGraph.Hom.ofLE (G.deleteVerts_le A).2)).support = q.support := by
      simp [SimpleGraph.Walk.support_map]
    rw [SimpleGraph.Walk.support_append_eq_support_dropLast_append, hq_supp,
        SimpleGraph.Walk.support_cons, List.nodup_append, List.nodup_cons] at hnd
    have hq_disj_rest : ∀ x ∈ q.support, x ∉ rest.toWalk.support := by
      intro x hxq hxr
      by_cases hxt : x = t
      · subst hxt
        exact hnd.2.1.1 hxr
      · have hx_dl : x ∈ q.support.dropLast := by
          have hdec : q.support = q.support.dropLast ++ [t] := by
            conv_lhs => rw [← List.dropLast_append_getLast q.support_ne_nil, q.getLast_support]
          have hx' : x ∈ q.support.dropLast ++ [t] := hdec ▸ hxq
          rw [List.mem_append, List.mem_singleton] at hx'
          exact hx'.resolve_right hxt
        exact hnd.2.2 x hx_dl x (List.mem_cons_of_mem _ hxr) rfl
    rcases i with ⟨i, hi⟩
    rcases j with ⟨j, hj⟩
    cases i with
    | zero =>
      cases j with
      | zero => exact absurd rfl hij
      | succ j' =>
        have hj' : j' < rest.blocks.length := by simp [blocks] at hj; omega
        have hblk := mem_blocks_props rest rest.blocks[j'] (List.getElem_mem hj')
        refine ⟨fun x hx hx' => hq_disj_rest x hx (hblk.1 x hx').1, fun e he he' => ?_⟩
        induction e using Sym2.ind with
        | _ u v =>
          exact hq_disj_rest u (q.fst_mem_support_of_mem_edges he)
            (hblk.1 u (rest.blocks[j'].2.fst_mem_support_of_mem_edges he')).1
    | succ i' =>
      cases j with
      | zero =>
        have hi' : i' < rest.blocks.length := by simp [blocks] at hi; omega
        have hblk := mem_blocks_props rest rest.blocks[i'] (List.getElem_mem hi')
        refine ⟨fun x hx hx' => hq_disj_rest x hx' (hblk.1 x hx).1, fun e he he' => ?_⟩
        induction e using Sym2.ind with
        | _ u v =>
          exact hq_disj_rest u (q.fst_mem_support_of_mem_edges he')
            (hblk.1 u (rest.blocks[i'].2.fst_mem_support_of_mem_edges he)).1
      | succ j' =>
        have hi' : i' < rest.blocks.length := by simp [blocks] at hi; omega
        have hj' : j' < rest.blocks.length := by simp [blocks] at hj; omega
        exact blocks_pairwise_disj rest hrest_p ⟨i', hi'⟩ ⟨j', hj'⟩
          (fun h => hij (Fin.ext (by simpa using congrArg Fin.val h)))

/-- Reassemble a `WalkDecomp G A a b` into a walk in `H` by supplying a replacement walk for each
block in `d.blocks`, assuming every `A`-incident step edge of `d` is present in `H`. -/
def reassemble {G H : FinSimpleGraph} {A : Finset ℕ} :
    ∀ {a b : ℕ} (d : WalkDecomp G A a b),
      (∀ u v, s(u, v) ∈ d.toWalk.edges → (u ∈ A ∨ v ∈ A) → H.adj.Adj u v) →
      (∀ i : Fin d.blocks.length, H.adj.Walk d.blocks[i].1.1 d.blocks[i].1.2) →
      H.adj.Walk a b
  | _, _, .nilA _, _, _ => .nil
  | _, _, .stepA ha hac rest, hA, repl =>
    .cons (hA _ _ (by simp [toWalk, SimpleGraph.Walk.edges_cons]) (Or.inl ha))
      (rest.reassemble
        (fun u v he h => hA u v (by rw [toWalk, SimpleGraph.Walk.edges_cons]; exact List.mem_cons_of_mem _ he) h)
        repl)
  | _, _, .blockEnd _ _, _, repl => repl ⟨0, by simp [blocks]⟩
  | _, _, .blockStep _ _ htc hc rest, hA, repl =>
    (repl ⟨0, by simp [blocks]⟩).append
      (.cons (hA _ _ (by
          dsimp only [toWalk]
          rw [SimpleGraph.Walk.edges_append, List.mem_append, SimpleGraph.Walk.edges_cons]
          exact Or.inr (List.mem_cons_self)) (Or.inr hc))
        (rest.reassemble
          (fun u v he h => hA u v (by
            dsimp only [toWalk]
            rw [SimpleGraph.Walk.edges_append, List.mem_append, SimpleGraph.Walk.edges_cons]
            exact Or.inr (List.mem_cons_of_mem _ he)) h)
          fun i => repl ⟨i.1 + 1, by simp [blocks]⟩))

theorem reassemble_support_subset {G H : FinSimpleGraph} {A : Finset ℕ} :
    ∀ {a b : ℕ} (d : WalkDecomp G A a b)
      (hA : ∀ u v, s(u, v) ∈ d.toWalk.edges → (u ∈ A ∨ v ∈ A) → H.adj.Adj u v)
      (repl : ∀ i : Fin d.blocks.length, H.adj.Walk d.blocks[i].1.1 d.blocks[i].1.2)
      (x : ℕ),
      x ∈ (d.reassemble hA repl).support →
        (x ∈ d.toWalk.support ∧ x ∈ A) ∨ ∃ i : Fin d.blocks.length, x ∈ (repl i).support
  | a, _, .nilA ha, _, _, x, hx => by
    simp only [reassemble, SimpleGraph.Walk.support_nil, List.mem_singleton] at hx
    subst hx; exact Or.inl ⟨by simp [toWalk], ha⟩
  | a, _, .stepA ha hac rest, hA, repl, x, hx => by
    rw [reassemble, SimpleGraph.Walk.support_cons, List.mem_cons] at hx
    rcases hx with rfl | hx
    · exact Or.inl ⟨by simp [toWalk], ha⟩
    · rcases reassemble_support_subset rest _ repl x hx with ⟨hr, hxA⟩ | ⟨i, hxi⟩
      · exact Or.inl ⟨by rw [toWalk, SimpleGraph.Walk.support_cons]; exact List.mem_cons_of_mem _ hr, hxA⟩
      · exact Or.inr ⟨i, hxi⟩
  | _, _, .blockEnd _ _, _, repl, x, hx =>
    Or.inr ⟨⟨0, by simp [blocks]⟩, hx⟩
  | _, _, .blockStep q _ htc hc rest, hA, repl, x, hx => by
    dsimp only [reassemble] at hx
    rcases (SimpleGraph.Walk.mem_support_append_iff _ _).mp hx with hq | hr
    · exact Or.inr ⟨⟨0, by simp [blocks]⟩, hq⟩
    · rw [SimpleGraph.Walk.support_cons, List.mem_cons] at hr
      rcases hr with rfl | hr
      · exact Or.inr ⟨⟨0, by simp [blocks]⟩, (repl ⟨0, by simp [blocks]⟩).end_mem_support⟩
      · rcases reassemble_support_subset rest _ _ x hr with ⟨hmem, hxA⟩ | ⟨i, hxi⟩
        · exact Or.inl ⟨by
            dsimp only [toWalk]
            exact (SimpleGraph.Walk.mem_support_append_iff _ _).mpr
              (Or.inr (by rw [SimpleGraph.Walk.support_cons]; exact List.mem_cons_of_mem _ hmem)), hxA⟩
        · exact Or.inr ⟨⟨i.1 + 1, by simp [blocks]⟩, hxi⟩

theorem reassemble_edges_subset {G H : FinSimpleGraph} {A : Finset ℕ} :
    ∀ {a b : ℕ} (d : WalkDecomp G A a b)
      (hA : ∀ u v, s(u, v) ∈ d.toWalk.edges → (u ∈ A ∨ v ∈ A) → H.adj.Adj u v)
      (repl : ∀ i : Fin d.blocks.length, H.adj.Walk d.blocks[i].1.1 d.blocks[i].1.2)
      (u v : ℕ),
      s(u, v) ∈ (d.reassemble hA repl).edges →
        (s(u, v) ∈ d.toWalk.edges ∧ (u ∈ A ∨ v ∈ A)) ∨
        ∃ i : Fin d.blocks.length, s(u, v) ∈ (repl i).edges
  | _, _, .nilA _, _, _, _, _, he => by simp [reassemble] at he
  | a, _, .stepA ha hac rest, hA, repl, u, v, he => by
    rw [reassemble, SimpleGraph.Walk.edges_cons, List.mem_cons] at he
    rcases he with heq | he
    · left
      rw [Sym2.eq_iff] at heq
      rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact ⟨by simp [toWalk, SimpleGraph.Walk.edges_cons], Or.inl ha⟩
      · exact ⟨by simp [toWalk, SimpleGraph.Walk.edges_cons, Sym2.eq_swap], Or.inr ha⟩
    · rcases reassemble_edges_subset rest _ repl u v he with ⟨h1, h2⟩ | ⟨i, hi⟩
      · exact Or.inl ⟨by rw [toWalk, SimpleGraph.Walk.edges_cons]; exact List.mem_cons_of_mem _ h1, h2⟩
      · exact Or.inr ⟨i, hi⟩
  | _, _, .blockEnd _ _, _, repl, u, v, he =>
    Or.inr ⟨⟨0, by simp [blocks]⟩, he⟩
  | _, _, .blockStep (t := t) (c := c) q ha htc hc rest, hA, repl, u, v, he => by
    change s(u, v) ∈ ((repl ⟨0, by simp [blocks]⟩).append (.cons _ _)).edges at he
    rw [SimpleGraph.Walk.edges_append, List.mem_append, SimpleGraph.Walk.edges_cons,
        List.mem_cons] at he
    rcases he with hq | heq | hr
    · exact Or.inr ⟨⟨0, by simp [blocks]⟩, hq⟩
    · left
      rw [Sym2.eq_iff] at heq
      have hmem : s(t, c) ∈ (blockStep q ha htc hc rest).toWalk.edges := by
        dsimp only [toWalk]
        rw [SimpleGraph.Walk.edges_append, List.mem_append, SimpleGraph.Walk.edges_cons]
        exact Or.inr List.mem_cons_self
      rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact ⟨hmem, Or.inr hc⟩
      · exact ⟨by rwa [Sym2.eq_swap], Or.inl hc⟩
    · rcases reassemble_edges_subset rest _ _ u v hr with ⟨h1, h2⟩ | ⟨i, hi⟩
      · exact Or.inl ⟨by
          dsimp only [toWalk]
          rw [SimpleGraph.Walk.edges_append, List.mem_append, SimpleGraph.Walk.edges_cons]
          exact Or.inr (List.mem_cons_of_mem _ h1), h2⟩
      · exact Or.inr ⟨⟨i.1 + 1, by simp [blocks]⟩, hi⟩

theorem reassemble_isPath {G H : FinSimpleGraph} {A : Finset ℕ} :
    ∀ {a b : ℕ} (d : WalkDecomp G A a b)
      (_hd_path : d.toWalk.IsPath)
      (hA : ∀ u v, s(u, v) ∈ d.toWalk.edges → (u ∈ A ∨ v ∈ A) → H.adj.Adj u v)
      (repl : ∀ i : Fin d.blocks.length, H.adj.Walk d.blocks[i].1.1 d.blocks[i].1.2),
      (∀ i, (repl i).IsPath) →
      (∀ i x, x ∈ (repl i).support → x ∉ A) →
      (∀ i j : Fin d.blocks.length, i ≠ j → ∀ x ∈ (repl i).support, x ∉ (repl j).support) →
      (d.reassemble hA repl).IsPath
  | _, _, .nilA _, _, _, _, _, _, _ => SimpleGraph.Walk.IsPath.nil
  | a, _, .stepA ha hac rest, hd_path, hA, repl, hrepl_p, hrepl_noA, hrepl_disj => by
    dsimp only [toWalk] at hd_path
    have hrest_p := hd_path.of_cons
    have hnd := hd_path.support_nodup
    rw [SimpleGraph.Walk.support_cons, List.nodup_cons] at hnd
    have hA_rest : ∀ u v, s(u, v) ∈ rest.toWalk.edges → (u ∈ A ∨ v ∈ A) → H.adj.Adj u v :=
      fun u v he h => hA u v (by rw [toWalk, SimpleGraph.Walk.edges_cons]; exact List.mem_cons_of_mem _ he) h
    have ih := reassemble_isPath rest hrest_p hA_rest repl hrepl_p hrepl_noA hrepl_disj
    rw [reassemble, SimpleGraph.Walk.isPath_def, SimpleGraph.Walk.support_cons, List.nodup_cons]
    refine ⟨fun ha_in => ?_, ih.support_nodup⟩
    rcases reassemble_support_subset rest hA_rest repl a ha_in with ⟨h1, _⟩ | ⟨i, hi⟩
    · exact hnd.1 h1
    · exact hrepl_noA i a hi ha
  | _, _, .blockEnd _ _, _, _, repl, hrepl_p, _, _ => hrepl_p ⟨0, by simp [blocks]⟩
  | a, b, .blockStep (t := t) (c := c) q ha htc hc rest, hd_path, hA, repl, hrepl_p, hrepl_noA, hrepl_disj => by
    dsimp only [toWalk] at hd_path
    have hrest_p := hd_path.of_append_right.of_cons
    have hA_rest : ∀ u v, s(u, v) ∈ rest.toWalk.edges → (u ∈ A ∨ v ∈ A) → H.adj.Adj u v :=
      fun u v he h => hA u v (by
        dsimp only [toWalk]
        rw [SimpleGraph.Walk.edges_append, List.mem_append, SimpleGraph.Walk.edges_cons]
        exact Or.inr (List.mem_cons_of_mem _ he)) h
    have ih := reassemble_isPath rest hrest_p hA_rest
      (fun i => repl ⟨i.1 + 1, by simp [blocks]⟩)
      (fun i => hrepl_p ⟨i.1 + 1, by simp [blocks]⟩)
      (fun i => hrepl_noA ⟨i.1 + 1, by simp [blocks]⟩)
      (fun i j hij => hrepl_disj ⟨i.1 + 1, by simp [blocks]⟩
        ⟨j.1 + 1, by simp [blocks]⟩
        (fun h => hij (Fin.ext (by have := Fin.mk.inj h; omega))))
    let r0 := repl ⟨0, by simp [blocks]⟩
    have hq0_p : r0.IsPath := hrepl_p ⟨0, by simp [blocks]⟩
    have ht_not_rest : t ∉ (rest.reassemble hA_rest (fun i => repl ⟨i.1 + 1, by simp [blocks]⟩)).support := by
      intro ht
      rcases reassemble_support_subset rest hA_rest _ t ht with ⟨_, htA⟩ | ⟨i, hi⟩
      · exact hrepl_noA ⟨0, by simp [blocks]⟩ t r0.end_mem_support htA
      · exact hrepl_disj ⟨0, by simp [blocks]⟩ ⟨i.1 + 1, by simp [blocks]⟩
          (by intro h; have := Fin.mk.inj h; omega)
          t r0.end_mem_support hi
    change (r0.append (.cons _ (rest.reassemble hA_rest (fun i => repl ⟨i.1 + 1, by simp [blocks]⟩)))).IsPath
    rw [SimpleGraph.Walk.isPath_def, SimpleGraph.Walk.support_append_eq_support_dropLast_append,
        SimpleGraph.Walk.support_cons, List.nodup_append, List.nodup_cons]
    have hdec : r0.support = r0.support.dropLast ++ [t] := by
      conv_lhs => rw [← List.dropLast_append_getLast r0.support_ne_nil, r0.getLast_support]
      rfl
    have hnd0 := hq0_p.support_nodup
    rw [hdec, List.nodup_append] at hnd0
    refine ⟨hnd0.1, ⟨ht_not_rest, ih.support_nodup⟩, fun x hx y hy hxy => ?_⟩
    subst hxy
    rw [List.mem_cons] at hy
    rcases hy with rfl | hy
    · exact hnd0.2.2 x hx x (List.mem_singleton.mpr rfl) rfl
    · have hx0 : x ∈ r0.support := List.mem_of_mem_dropLast hx
      rcases reassemble_support_subset rest hA_rest _ x hy with ⟨_, hxA⟩ | ⟨i, hi⟩
      · exact hrepl_noA ⟨0, by simp [blocks]⟩ x hx0 hxA
      · exact hrepl_disj ⟨0, by simp [blocks]⟩ ⟨i.1 + 1, by simp [blocks]⟩
          (by intro h; have := Fin.mk.inj h; omega) x hx0 hi

/-- Any internal vertex of a block of `d` is an internal vertex of `d.toWalk`. -/
theorem mem_blocks_intern {G : FinSimpleGraph} {A : Finset ℕ} :
    ∀ {a b : ℕ} (d : WalkDecomp G A a b)
      (blk : Σ p : ℕ × ℕ, (G.deleteVerts A).adj.Walk p.1 p.2),
      blk ∈ d.blocks →
      ∀ x ∈ blk.2.support.tail.dropLast, x ∈ d.toWalk.support.tail.dropLast
  | _, _, .nilA _, _, h => by simp [blocks] at h
  | _, _, .stepA _ _ rest, blk, h => by
    dsimp only [blocks] at h
    intro x hx
    have h1 := mem_blocks_intern rest blk h x hx
    rw [toWalk, SimpleGraph.Walk.support_cons, List.tail_cons]
    cases hts : rest.toWalk.support with
    | nil => exact absurd hts rest.toWalk.support_ne_nil
    | cons c tl =>
      rw [hts, List.tail_cons] at h1
      have htl_ne : tl ≠ [] := by intro he; rw [he] at h1; simp at h1
      rw [List.dropLast_cons_of_ne_nil htl_ne]
      exact List.mem_cons_of_mem _ h1
  | _, _, .blockEnd q _, blk, h => by
    simp only [blocks, List.mem_singleton] at h
    subst h
    intro x hx
    dsimp only [toWalk]
    simpa using hx
  | _, _, .blockStep q _ _ _ rest, blk, h => by
    simp only [blocks, List.mem_cons] at h
    rcases h with rfl | h
    · intro x hx
      dsimp only [toWalk]
      have hq_supp : (q.map (SimpleGraph.Hom.ofLE (G.deleteVerts_le A).2)).support = q.support := by
        simp [SimpleGraph.Walk.support_map]
      rw [SimpleGraph.Walk.support_append_eq_support_dropLast_append, hq_supp,
          SimpleGraph.Walk.support_cons]
      cases hqs : q.support with
      | nil => exact absurd hqs q.support_ne_nil
      | cons u tl =>
        rw [hqs, List.tail_cons] at hx
        have htl_ne : tl ≠ [] := by intro he; rw [he] at hx; simp at hx
        rw [List.dropLast_cons_of_ne_nil htl_ne, List.cons_append, List.tail_cons,
            List.dropLast_append_of_ne_nil (List.cons_ne_nil _ _)]
        exact List.mem_append_left _ hx
    · intro x hx
      have h1 := mem_blocks_intern rest blk h x hx
      dsimp only [toWalk]
      have hq_supp : (q.map (SimpleGraph.Hom.ofLE (G.deleteVerts_le A).2)).support = q.support := by
        simp [SimpleGraph.Walk.support_map]
      rw [SimpleGraph.Walk.support_append_eq_support_dropLast_append, hq_supp,
          SimpleGraph.Walk.support_cons]
      have hrest_dl : x ∈ rest.toWalk.support.dropLast := by
        cases hts : rest.toWalk.support with
        | nil => exact absurd hts rest.toWalk.support_ne_nil
        | cons c tl =>
          rw [hts, List.tail_cons] at h1
          have htl_ne : tl ≠ [] := by intro he; rw [he] at h1; simp at h1
          rw [List.dropLast_cons_of_ne_nil htl_ne]
          exact List.mem_cons_of_mem _ h1
      cases hqd : q.support.dropLast with
      | nil =>
        rw [List.nil_append, List.tail_cons]
        exact hrest_dl
      | cons u tl =>
        rw [List.cons_append, List.tail_cons,
            List.dropLast_append_of_ne_nil (List.cons_ne_nil _ _),
            List.dropLast_cons_of_ne_nil rest.toWalk.support_ne_nil]
        exact List.mem_append_right _ (List.mem_cons_of_mem _ hrest_dl)

/-- Every non-`A` endpoint of an `A`-incident edge on `d.toWalk` is an endpoint of some block of
`d`. -/
theorem mem_blocks_end_of_A_edge {G : FinSimpleGraph} {A : Finset ℕ} :
    ∀ {a b : ℕ} (d : WalkDecomp G A a b) {x y : ℕ},
      s(x, y) ∈ d.toWalk.edges → x ∈ A → y ∉ A →
      ∃ blk ∈ d.blocks, blk.1.1 = y ∨ blk.1.2 = y
  | _, _, .nilA _, _, _, he, _, _ => by simp [toWalk] at he
  | a, b, .stepA (c := c) ha hac rest, x, y, he, hxA, hyA => by
    rw [toWalk, SimpleGraph.Walk.edges_cons, List.mem_cons] at he
    rcases he with heq | he
    · rw [Sym2.eq_iff] at heq
      have hc_eq : c = y := by
        rcases heq with ⟨_, rfl⟩ | ⟨_, rfl⟩
        · rfl
        · exact absurd ha hyA
      subst hc_eq
      cases rest with
      | nilA hc => exact absurd hc hyA
      | stepA hc _ _ => exact absurd hc hyA
      | blockEnd q _ => exact ⟨⟨(c, b), q⟩, by simp [blocks], Or.inl rfl⟩
      | blockStep q _ _ _ _ => exact ⟨⟨(c, _), q⟩, by simp [blocks], Or.inl rfl⟩
    · exact mem_blocks_end_of_A_edge rest he hxA hyA
  | a, b, .blockEnd q ha, x, y, he, hxA, _ => by
    dsimp only [toWalk] at he
    have he' : s(x, y) ∈ q.edges := by simpa using he
    have hx_notA := (mem_blocks_props (.blockEnd q ha) ⟨(a, b), q⟩ (by simp [blocks])).1 x
      (q.fst_mem_support_of_mem_edges he')
    exact absurd hxA hx_notA.2
  | a, b, .blockStep (t := t) (c := c) q ha htc hc rest, x, y, he, hxA, hyA => by
    dsimp only [toWalk] at he
    simp only [SimpleGraph.Walk.edges_append, SimpleGraph.Walk.edges_cons, List.mem_append,
      List.mem_cons] at he
    rcases he with hq | heq | hr
    · have hq' : s(x, y) ∈ q.edges := by simpa using hq
      have hx_notA := (mem_blocks_props (.blockStep q ha htc hc rest) ⟨(a, t), q⟩ (by simp [blocks])).1 x
        (q.fst_mem_support_of_mem_edges hq')
      exact absurd hxA hx_notA.2
    · rw [Sym2.eq_iff] at heq
      have ht_eq : t = y := by
        rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact absurd hc hyA
        · rfl
      exact ⟨⟨(a, t), q⟩, by simp [blocks], Or.inr ht_eq⟩
    · rcases mem_blocks_end_of_A_edge rest hr hxA hyA with ⟨blk, hblk, hend⟩
      exact ⟨blk, by simp [blocks, hblk], hend⟩

end WalkDecomp

/-! ## Observation 9.1: Splitting & reassembling a rooted topological minor around `A` -/

open Classical in
private noncomputable def obs91_E_list (H : RootedGraph) : List (ℕ × ℕ) :=
  H.graph.edgePairs.toList

open Classical in
private theorem obs91_E_mem (H : RootedGraph) (p : ℕ × ℕ) :
    p ∈ obs91_E_list H ↔ p.1 < p.2 ∧ H.graph.adj.Adj p.1 p.2 := by
  simp only [obs91_E_list, Finset.mem_toList, FinSimpleGraph.edgePairs, Finset.mem_filter,
    Finset.mem_product]
  exact ⟨fun h => h.2, fun h => ⟨⟨(H.graph.adj_verts p.1 p.2 h.2).1, (H.graph.adj_verts p.1 p.2 h.2).2⟩, h⟩⟩

open Classical in
private noncomputable def obs91_decompEdge {H G : RootedGraph} (M : RootedTopoMinor H G)
    (A : Finset ℕ) (e : Fin (obs91_E_list H).length) :
    WalkDecomp G.graph A (M.phi (obs91_E_list H)[e].1) (M.phi (obs91_E_list H)[e].2) :=
  let hp := (obs91_E_mem H (obs91_E_list H)[e]).mp (List.getElem_mem e.2)
  WalkDecomp.ofWalk A (M.varphi (obs91_E_list H)[e].1 (obs91_E_list H)[e].2 hp.1 hp.2)

open Classical in
private theorem obs91_decomp_toWalk {H G : RootedGraph} (M : RootedTopoMinor H G)
    (A : Finset ℕ) (e : Fin (obs91_E_list H).length) :
    (obs91_decompEdge M A e).toWalk =
      M.varphi (obs91_E_list H)[e].1 (obs91_E_list H)[e].2
        ((obs91_E_mem H (obs91_E_list H)[e]).mp (List.getElem_mem e.2)).1
        ((obs91_E_mem H (obs91_E_list H)[e]).mp (List.getElem_mem e.2)).2 :=
  WalkDecomp.ofWalk_toWalk A _

open Classical in
private noncomputable def obs91_idxList {H G : RootedGraph} (M : RootedTopoMinor H G)
    (A : Finset ℕ) :
    List (Σ e : Fin (obs91_E_list H).length, Fin (obs91_decompEdge M A e).blocks.length) :=
  (List.finRange (obs91_E_list H).length).flatMap fun e =>
    (List.finRange (obs91_decompEdge M A e).blocks.length).map fun b => ⟨e, b⟩

open Classical in
private noncomputable def obs91_T {H G : RootedGraph} (M : RootedTopoMinor H G) (A : Finset ℕ) :
    List (ℕ × ℕ) :=
  (obs91_idxList M A).map fun p => ((obs91_decompEdge M A p.1).blocks[p.2]).1

open Classical in
private theorem obs91_idxList_nodup {H G : RootedGraph} (M : RootedTopoMinor H G) (A : Finset ℕ) :
    (obs91_idxList M A).Nodup := by
  rw [obs91_idxList, List.nodup_flatMap]
  refine ⟨fun e _ => (List.nodup_finRange _).map (fun _ _ h => by cases h; rfl), ?_⟩
  exact (List.nodup_finRange _).imp fun {e₁ e₂} hne x hx1 hx2 => by
    rcases List.mem_map.mp hx1 with ⟨b₁, _, rfl⟩
    rcases List.mem_map.mp hx2 with ⟨b₂, _, heq⟩
    cases heq; exact hne rfl

open Classical in
private theorem obs91_E_nodup (H : RootedGraph) : (obs91_E_list H).Nodup :=
  Finset.nodup_toList _

open Classical in
private theorem obs91_E_length (H : RootedGraph) :
    (obs91_E_list H).length = H.graph.edgePairs.card :=
  Finset.length_toList _

open Classical in
private theorem obs91_E_mem_edgePairs (H : RootedGraph) (e : Fin (obs91_E_list H).length) :
    (obs91_E_list H)[e] ∈ H.graph.edgePairs := by
  rw [Fin.getElem_fin]
  exact Finset.mem_toList.mp (List.getElem_mem e.2)

open Classical in
private theorem obs91_E_get_props (H : RootedGraph) (e : Fin (obs91_E_list H).length) :
    ((obs91_E_list H)[e]).1 < ((obs91_E_list H)[e]).2 ∧
      H.graph.adj.Adj ((obs91_E_list H)[e]).1 ((obs91_E_list H)[e]).2 := by
  rw [Fin.getElem_fin]
  exact (obs91_E_mem H _).mp (List.getElem_mem e.2)

open Classical in
private theorem obs91_decomp_blocks_length_le {H G : RootedGraph} (M : RootedTopoMinor H G)
    (A : Finset ℕ) (e : Fin (obs91_E_list H).length) :
    (obs91_decompEdge M A e).blocks.length ≤
      1 + ((obs91_decompEdge M A e).toWalk.support.tail.dropLast.filter fun x => decide (x ∈ A)).length := by
  rw [obs91_decomp_toWalk M A e]
  exact WalkDecomp.ofWalk_blocks_length_le A _

open Classical in
private theorem obs91_idxList_length {H G : RootedGraph} (M : RootedTopoMinor H G) (A : Finset ℕ) :
    (obs91_idxList M A).length =
      ∑ e : Fin (obs91_E_list H).length, (obs91_decompEdge M A e).blocks.length := by
  simp only [obs91_idxList, List.length_flatMap, List.length_map, List.length_finRange]
  rfl

open Classical in
private theorem obs91_T_length {H G : RootedGraph} (M : RootedTopoMinor H G) (A : Finset ℕ) :
    (obs91_T M A).length = (obs91_idxList M A).length := List.length_map _

open Classical in
private noncomputable def obs91_idxAt {H G : RootedGraph} (M : RootedTopoMinor H G) (A : Finset ℕ)
    (i : Fin (obs91_T M A).length) :
    Σ e : Fin (obs91_E_list H).length, Fin (obs91_decompEdge M A e).blocks.length :=
  (obs91_idxList M A)[i.1]'(obs91_T_length M A ▸ i.2)

open Classical in
private theorem obs91_idxAt_inj {H G : RootedGraph} (M : RootedTopoMinor H G) (A : Finset ℕ)
    {i j : Fin (obs91_T M A).length} (h : obs91_idxAt M A i = obs91_idxAt M A j) : i = j :=
  Fin.ext ((obs91_idxList_nodup M A).getElem_inj_iff.mp h)

open Classical in
private theorem obs91_T_get {H G : RootedGraph} (M : RootedTopoMinor H G) (A : Finset ℕ)
    (i : Fin (obs91_T M A).length) :
    (obs91_T M A)[i] =
      ((obs91_decompEdge M A (obs91_idxAt M A i).1).blocks[(obs91_idxAt M A i).2]).1 := by
  rw [Fin.getElem_fin]
  simp only [obs91_T, obs91_idxAt, List.getElem_map]

open Classical in
private theorem obs91_idxList_mem {H G : RootedGraph} (M : RootedTopoMinor H G) (A : Finset ℕ)
    (e : Fin (obs91_E_list H).length) (b : Fin (obs91_decompEdge M A e).blocks.length) :
    (⟨e, b⟩ : Σ e : Fin (obs91_E_list H).length, Fin (obs91_decompEdge M A e).blocks.length) ∈
      obs91_idxList M A :=
  List.mem_flatMap.mpr ⟨e, List.mem_finRange e, List.mem_map.mpr ⟨b, List.mem_finRange b, rfl⟩⟩

open Classical in
private theorem obs91_flatIdx_exists {H G : RootedGraph} (M : RootedTopoMinor H G) (A : Finset ℕ)
    (e : Fin (obs91_E_list H).length) (b : Fin (obs91_decompEdge M A e).blocks.length) :
    ∃ idx : Fin (obs91_T M A).length, obs91_idxAt M A idx = ⟨e, b⟩ := by
  rcases List.mem_iff_getElem.mp (obs91_idxList_mem M A e b) with ⟨k, hk, hkeq⟩
  exact ⟨⟨k, (obs91_T_length M A).symm ▸ hk⟩, hkeq⟩

open Classical in
private noncomputable def obs91_flatIdx {H G : RootedGraph} (M : RootedTopoMinor H G) (A : Finset ℕ)
    (e : Fin (obs91_E_list H).length) (b : Fin (obs91_decompEdge M A e).blocks.length) :
    Fin (obs91_T M A).length :=
  (obs91_flatIdx_exists M A e b).choose

open Classical in
private theorem obs91_flatIdx_spec {H G : RootedGraph} (M : RootedTopoMinor H G) (A : Finset ℕ)
    (e : Fin (obs91_E_list H).length) (b : Fin (obs91_decompEdge M A e).blocks.length) :
    obs91_idxAt M A (obs91_flatIdx M A e b) = ⟨e, b⟩ :=
  (obs91_flatIdx_exists M A e b).choose_spec

open Classical in
private theorem obs91_flatIdx_inj {H G : RootedGraph} (M : RootedTopoMinor H G) (A : Finset ℕ)
    {e₁ e₂ : Fin (obs91_E_list H).length}
    {b₁ : Fin (obs91_decompEdge M A e₁).blocks.length}
    {b₂ : Fin (obs91_decompEdge M A e₂).blocks.length}
    (heq : obs91_flatIdx M A e₁ b₁ = obs91_flatIdx M A e₂ b₂) :
    (⟨e₁, b₁⟩ : Σ e : Fin (obs91_E_list H).length, Fin (obs91_decompEdge M A e).blocks.length) =
      ⟨e₂, b₂⟩ := by
  rw [← obs91_flatIdx_spec M A e₁ b₁, ← obs91_flatIdx_spec M A e₂ b₂, heq]

open Classical in
private theorem obs91_T_flatIdx {H G : RootedGraph} (M : RootedTopoMinor H G) (A : Finset ℕ)
    (e : Fin (obs91_E_list H).length) (b : Fin (obs91_decompEdge M A e).blocks.length) :
    (obs91_T M A)[obs91_flatIdx M A e b] = ((obs91_decompEdge M A e).blocks[b]).1 := by
  rw [obs91_T_get M A (obs91_flatIdx M A e b)]
  have : ∀ (p q : Σ e : Fin (obs91_E_list H).length, Fin (obs91_decompEdge M A e).blocks.length),
      p = q → ((obs91_decompEdge M A p.1).blocks[p.2]).1 = ((obs91_decompEdge M A q.1).blocks[q.2]).1 := by
    rintro p _ rfl; rfl
  exact this _ _ (obs91_flatIdx_spec M A e b)

attribute [irreducible] obs91_E_list obs91_decompEdge obs91_idxList obs91_T obs91_idxAt obs91_flatIdx

open Classical in
private theorem obs91_T_length_le {H G : RootedGraph} (M : RootedTopoMinor H G)
    {δ_star t : ℕ} (hE_le : H.graph.edgePairs.card ≤ δ_star)
    {A : Finset ℕ} (hA_card : A.card ≤ t) :
    (obs91_T M A).length ≤ δ_star + t := by
  have hE_nodup := obs91_E_nodup H
  have hE_len := obs91_E_length H
  have hT_len := obs91_T_length M A
  have hsum_idx := obs91_idxList_length M A
  let intA (e : Fin (obs91_E_list H).length) : Finset ℕ :=
    ((obs91_decompEdge M A e).toWalk.support.tail.dropLast.filter fun x => decide (x ∈ A)).toFinset
  have hintA_sub : ∀ e : Fin (obs91_E_list H).length, intA e ⊆ A := fun e x hx => by
    simp only [intA, List.mem_toFinset, List.mem_filter, decide_eq_true_eq] at hx; exact hx.2
  have hintA_disj : Pairwise fun e₁ e₂ : Fin (obs91_E_list H).length => Disjoint (intA e₁) (intA e₂) := by
    intro e₁ e₂ hne
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    simp only [intA, List.mem_toFinset, List.mem_filter, decide_eq_true_eq] at hx1 hx2
    have h1 := hx1.1; have h2 := hx2.1
    rw [obs91_decomp_toWalk M A e₁] at h1
    rw [obs91_decomp_toWalk M A e₂] at h2
    have hne_p : (obs91_E_list H)[e₁] ≠ (obs91_E_list H)[e₂] :=
      fun h => hne (Fin.ext (hE_nodup.getElem_inj_iff.mp h))
    have hp1 := obs91_E_get_props H e₁
    have hp2 := obs91_E_get_props H e₂
    exact M.intern_disjoint (obs91_E_list H)[e₁].1 (obs91_E_list H)[e₁].2 hp1.1 hp1.2
      (obs91_E_list H)[e₂].1 (obs91_E_list H)[e₂].2 hp2.1 hp2.2 hne_p x h1 h2
  have hintA_len : ∀ e : Fin (obs91_E_list H).length,
      ((obs91_decompEdge M A e).toWalk.support.tail.dropLast.filter fun x => decide (x ∈ A)).length =
        (intA e).card := by
    intro e
    have hp : (obs91_decompEdge M A e).toWalk.IsPath := by
      rw [obs91_decomp_toWalk]; exact M.varphi_isPath _ _ _ _
    have hnd := ((hp.support_nodup.sublist (List.tail_sublist _)).sublist (List.dropLast_sublist _)).filter
      (fun x => decide (x ∈ A))
    exact (List.toFinset_card_of_nodup hnd).symm
  have hsum_A : ∑ e : Fin (obs91_E_list H).length, (intA e).card ≤ A.card := by
    rw [← Finset.card_biUnion (fun e₁ _ e₂ _ hne => hintA_disj hne)]
    exact Finset.card_le_card (Finset.biUnion_subset.mpr fun e _ => hintA_sub e)
  calc (obs91_T M A).length
      = ∑ e : Fin (obs91_E_list H).length, (obs91_decompEdge M A e).blocks.length := by rw [hT_len, hsum_idx]
    _ ≤ ∑ e : Fin (obs91_E_list H).length, (1 + (intA e).card) := by
        refine Finset.sum_le_sum fun e _ => ?_
        rw [← hintA_len e]
        exact obs91_decomp_blocks_length_le M A e
    _ = (obs91_E_list H).length + ∑ e : Fin (obs91_E_list H).length, (intA e).card := by
        rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one]
    _ ≤ δ_star + t := by omega

open Classical in
private theorem obs91_same_edge_disj {H G : RootedGraph} (M : RootedTopoMinor H G) (A : Finset ℕ)
    {i j : Fin (obs91_T M A).length} (hij : i ≠ j)
    (he : (obs91_idxAt M A i).1 = (obs91_idxAt M A j).1) :
    (∀ v ∈ ((obs91_decompEdge M A (obs91_idxAt M A i).1).blocks[(obs91_idxAt M A i).2]'(obs91_idxAt M A i).2.2).2.support,
       v ∉ ((obs91_decompEdge M A (obs91_idxAt M A j).1).blocks[(obs91_idxAt M A j).2]'(obs91_idxAt M A j).2.2).2.support) ∧
    (∀ e ∈ ((obs91_decompEdge M A (obs91_idxAt M A i).1).blocks[(obs91_idxAt M A i).2]'(obs91_idxAt M A i).2.2).2.edges,
       e ∉ ((obs91_decompEdge M A (obs91_idxAt M A j).1).blocks[(obs91_idxAt M A j).2]'(obs91_idxAt M A j).2.2).2.edges) := by
  generalize hp : obs91_idxAt M A i = p at he ⊢
  generalize hq : obs91_idxAt M A j = q at he ⊢
  rcases p with ⟨pe, pb⟩
  rcases q with ⟨qe, qb⟩
  dsimp only at he ⊢
  subst he
  have hne_b : pb ≠ qb := fun h => hij (obs91_idxAt_inj M A (by rw [hp, hq, h]))
  have hp_path : (obs91_decompEdge M A pe).toWalk.IsPath := by
    rw [obs91_decomp_toWalk]; exact M.varphi_isPath _ _ _ _
  exact WalkDecomp.blocks_pairwise_disj (obs91_decompEdge M A pe) hp_path pb qb hne_b

open Classical in
private theorem obs91_build_P {H G : RootedGraph} (M : RootedTopoMinor H G) (A : Finset ℕ) :
    ∃ P : DisPathsSol (G.graph.deleteVerts A) (obs91_T M A),
      (∀ i : Fin (obs91_T M A).length,
        (P.path i).support =
          ((obs91_decompEdge M A (obs91_idxAt M A i).1).blocks[(obs91_idxAt M A i).2]'(obs91_idxAt M A i).2.2).2.support) ∧
      (∀ x ∈ terminals (obs91_T M A), x ∈ M.terminals ∨ ∃ a ∈ A, M.realization.adj.Adj a x) ∧
      P.toGraph.IsSubgraph M.realization := by
  have hE_nodup := obs91_E_nodup H
  have hT_get := obs91_T_get M A
  have hblk_props (i : Fin (obs91_T M A).length) :=
    WalkDecomp.mem_blocks_props (obs91_decompEdge M A (obs91_idxAt M A i).1)
      ((obs91_decompEdge M A (obs91_idxAt M A i).1).blocks[(obs91_idxAt M A i).2]'(obs91_idxAt M A i).2.2)
      (List.getElem_mem (obs91_idxAt M A i).2.2)
  have hterm_prop : ∀ x ∈ terminals (obs91_T M A), x ∈ M.terminals ∨ ∃ a ∈ A, M.realization.adj.Adj a x := by
    intro x hx
    simp only [terminals, List.mem_toFinset, List.mem_flatMap, List.mem_cons, List.not_mem_nil,
      or_false] at hx
    rcases hx with ⟨pair, hpair, hxpair⟩
    rcases List.mem_iff_getElem.mp hpair with ⟨i, hi, rfl⟩
    have hpr := hblk_props ⟨i, hi⟩
    have hget := hT_get ⟨i, hi⟩
    have hp_edge := obs91_E_get_props H (obs91_idxAt M A ⟨i, hi⟩).1
    rw [Fin.getElem_fin] at hget
    rw [hget] at hxpair
    rcases hxpair with rfl | rfl
    · rcases hpr.2.2.2.1 with h1 | ⟨u, huA, heu⟩
      · left; rw [h1]
        exact Finset.mem_image.mpr ⟨((obs91_E_list H)[(obs91_idxAt M A ⟨i, hi⟩).1]'(obs91_idxAt M A ⟨i, hi⟩).1.2).1,
          (H.graph.adj_verts _ _ hp_edge.2).1, rfl⟩
      · right; rw [obs91_decomp_toWalk] at heu
        exact ⟨u, huA, (obs91_E_list H)[(obs91_idxAt M A ⟨i, hi⟩).1]'(obs91_idxAt M A ⟨i, hi⟩).1.2, hp_edge, heu⟩
    · rcases hpr.2.2.2.2 with h2 | ⟨u, huA, heu⟩
      · left; rw [h2]
        exact Finset.mem_image.mpr ⟨((obs91_E_list H)[(obs91_idxAt M A ⟨i, hi⟩).1]'(obs91_idxAt M A ⟨i, hi⟩).1.2).2,
          (H.graph.adj_verts _ _ hp_edge.2).2, rfl⟩
      · right; rw [obs91_decomp_toWalk] at heu
        exact ⟨u, huA, (obs91_E_list H)[(obs91_idxAt M A ⟨i, hi⟩).1]'(obs91_idxAt M A ⟨i, hi⟩).1.2, hp_edge,
          by rwa [Sym2.eq_swap]⟩
  let pathP (i : Fin (obs91_T M A).length) :
      (G.graph.deleteVerts A).adj.Walk ((obs91_T M A)[i]'i.2).1 ((obs91_T M A)[i]'i.2).2 :=
    SimpleGraph.Walk.copy
      ((obs91_decompEdge M A (obs91_idxAt M A i).1).blocks[(obs91_idxAt M A i).2]'(obs91_idxAt M A i).2.2).2
      (congrArg Prod.fst (hT_get i)).symm (congrArg Prod.snd (hT_get i)).symm
  have hpathP_supp (i : Fin (obs91_T M A).length) :
      (pathP i).support =
        ((obs91_decompEdge M A (obs91_idxAt M A i).1).blocks[(obs91_idxAt M A i).2]'(obs91_idxAt M A i).2.2).2.support := by
    simp [pathP]
  have hpathP_edges (i : Fin (obs91_T M A).length) :
      (pathP i).edges =
        ((obs91_decompEdge M A (obs91_idxAt M A i).1).blocks[(obs91_idxAt M A i).2]'(obs91_idxAt M A i).2.2).2.edges := by
    simp [pathP]
  have hpathP_intern_in_edge : ∀ (i : Fin (obs91_T M A).length) (x : ℕ),
      x ∈ (pathP i).support.tail.dropLast →
      x ∈ (obs91_decompEdge M A (obs91_idxAt M A i).1).toWalk.support.tail.dropLast := by
    intro i x hx
    rw [hpathP_supp] at hx
    exact WalkDecomp.mem_blocks_intern (obs91_decompEdge M A (obs91_idxAt M A i).1)
      ((obs91_decompEdge M A (obs91_idxAt M A i).1).blocks[(obs91_idxAt M A i).2]'(obs91_idxAt M A i).2.2)
      (List.getElem_mem (obs91_idxAt M A i).2.2) x hx
  have hP_isPath : ∀ i : Fin (obs91_T M A).length, (pathP i).IsPath := by
    intro i
    rw [SimpleGraph.Walk.isPath_def, hpathP_supp]
    have hp : (obs91_decompEdge M A (obs91_idxAt M A i).1).toWalk.IsPath := by
      rw [obs91_decomp_toWalk]; exact M.varphi_isPath _ _ _ _
    exact ((hblk_props i).2.2.1 hp).support_nodup
  have hP_intern_avoid_T : ∀ (i : Fin (obs91_T M A).length) (v : ℕ),
      v ∈ (pathP i).support.tail.dropLast → v ∉ terminals (obs91_T M A) := by
    intro i v hv hvT
    have hv_e := hpathP_intern_in_edge i v hv
    simp only [terminals, List.mem_toFinset, List.mem_flatMap, List.mem_cons, List.not_mem_nil,
      or_false] at hvT
    rcases hvT with ⟨pair, hpair, hvpair⟩
    rcases List.mem_iff_getElem.mp hpair with ⟨j, hj, rfl⟩
    have hgetj := hT_get ⟨j, hj⟩
    rw [Fin.getElem_fin] at hgetj
    have hv_q_supp : v ∈ ((obs91_decompEdge M A (obs91_idxAt M A ⟨j, hj⟩).1).blocks[(obs91_idxAt M A ⟨j, hj⟩).2]'(obs91_idxAt M A ⟨j, hj⟩).2.2).2.support := by
      rw [hgetj] at hvpair
      rcases hvpair with rfl | rfl
      · exact ((obs91_decompEdge M A (obs91_idxAt M A ⟨j, hj⟩).1).blocks[(obs91_idxAt M A ⟨j, hj⟩).2]'(obs91_idxAt M A ⟨j, hj⟩).2.2).2.start_mem_support
      · exact ((obs91_decompEdge M A (obs91_idxAt M A ⟨j, hj⟩).1).blocks[(obs91_idxAt M A ⟨j, hj⟩).2]'(obs91_idxAt M A ⟨j, hj⟩).2.2).2.end_mem_support
    by_cases heq_e : (obs91_idxAt M A i).1 = (obs91_idxAt M A ⟨j, hj⟩).1
    · by_cases hij : i = ⟨j, hj⟩
      · subst hij
        obtain ⟨hv1, hv2⟩ := walk_mem_intern_ne_ends (pathP ⟨j, hj⟩) (hP_isPath ⟨j, hj⟩) hv
        exact hvpair.elim hv1 hv2
      · rw [hpathP_supp] at hv
        have hv_p_supp := List.mem_of_mem_tail (List.mem_of_mem_dropLast hv)
        exact (obs91_same_edge_disj M A hij heq_e).1 v hv_p_supp hv_q_supp
    · have hv_q_toW := ((hblk_props ⟨j, hj⟩).1 v hv_q_supp).1
      rw [obs91_decomp_toWalk] at hv_e hv_q_toW
      have hne_E : (obs91_E_list H)[(obs91_idxAt M A i).1]'(obs91_idxAt M A i).1.2 ≠
          (obs91_E_list H)[(obs91_idxAt M A ⟨j, hj⟩).1]'(obs91_idxAt M A ⟨j, hj⟩).1.2 :=
        fun h => heq_e (Fin.ext (hE_nodup.getElem_inj_iff.mp h))
      have hp_edge := obs91_E_get_props H (obs91_idxAt M A i).1
      have hq_edge := obs91_E_get_props H (obs91_idxAt M A ⟨j, hj⟩).1
      by_cases hq_end : v = M.phi ((obs91_E_list H)[(obs91_idxAt M A ⟨j, hj⟩).1]'(obs91_idxAt M A ⟨j, hj⟩).1.2).1 ∨
          v = M.phi ((obs91_E_list H)[(obs91_idxAt M A ⟨j, hj⟩).1]'(obs91_idxAt M A ⟨j, hj⟩).1.2).2
      · rcases hq_end with rfl | rfl
        · exact M.intern_avoid_branch _ _ hp_edge.1 hp_edge.2
            ((obs91_E_list H)[(obs91_idxAt M A ⟨j, hj⟩).1]'(obs91_idxAt M A ⟨j, hj⟩).1.2).1
            (H.graph.adj_verts _ _ hq_edge.2).1 hv_e
        · exact M.intern_avoid_branch _ _ hp_edge.1 hp_edge.2
            ((obs91_E_list H)[(obs91_idxAt M A ⟨j, hj⟩).1]'(obs91_idxAt M A ⟨j, hj⟩).1.2).2
            (H.graph.adj_verts _ _ hq_edge.2).2 hv_e
      · rw [not_or] at hq_end
        have hv_q_int := mem_intern_of_mem_support _ (M.varphi_isPath _ _ hq_edge.1 hq_edge.2) hv_q_toW hq_end.1 hq_end.2
        exact M.intern_disjoint _ _ hp_edge.1 hp_edge.2 _ _ hq_edge.1 hq_edge.2 hne_E v hv_e hv_q_int
  let P : DisPathsSol (G.graph.deleteVerts A) (obs91_T M A) :=
    { path := pathP
      terminals_in := fun t ht => by
        simp only [terminals, List.mem_toFinset, List.mem_flatMap, List.mem_cons, List.not_mem_nil,
          or_false] at ht
        rcases ht with ⟨pair, hpair, htpair⟩
        rcases List.mem_iff_getElem.mp hpair with ⟨i, hi, rfl⟩
        have hpr := hblk_props ⟨i, hi⟩
        have hgeti := hT_get ⟨i, hi⟩
        rw [Fin.getElem_fin] at hgeti
        rw [hgeti] at htpair
        have ht_supp : t ∈ ((obs91_decompEdge M A (obs91_idxAt M A ⟨i, hi⟩).1).blocks[(obs91_idxAt M A ⟨i, hi⟩).2]'(obs91_idxAt M A ⟨i, hi⟩).2.2).2.support := by
          rcases htpair with rfl | rfl
          · exact ((obs91_decompEdge M A (obs91_idxAt M A ⟨i, hi⟩).1).blocks[(obs91_idxAt M A ⟨i, hi⟩).2]'(obs91_idxAt M A ⟨i, hi⟩).2.2).2.start_mem_support
          · exact ((obs91_decompEdge M A (obs91_idxAt M A ⟨i, hi⟩).1).blocks[(obs91_idxAt M A ⟨i, hi⟩).2]'(obs91_idxAt M A ⟨i, hi⟩).2.2).2.end_mem_support
        have ⟨htW, htA⟩ := hpr.1 t ht_supp
        have htG : t ∈ G.graph.verts := by
          have hp_edge := obs91_E_get_props H (obs91_idxAt M A ⟨i, hi⟩).1
          have hp_mem := obs91_E_mem_edgePairs H (obs91_idxAt M A ⟨i, hi⟩).1
          rw [obs91_decomp_toWalk] at htW
          exact M.realization_le.1 (Finset.mem_union_right _ (Finset.mem_biUnion.mpr
            ⟨(obs91_E_list H)[(obs91_idxAt M A ⟨i, hi⟩).1]'(obs91_idxAt M A ⟨i, hi⟩).1.2, hp_mem, by
              rw [dite_eq_left_of_eq_true (eq_true hp_edge), List.mem_toFinset]; exact htW⟩))
        exact FinSimpleGraph.mem_deleteVerts_verts.mpr ⟨htG, htA⟩
      isPath := hP_isPath
      intern_avoid_terminals := hP_intern_avoid_T
      intern_disjoint := fun i j hij v hvi hvj => by
        by_cases heq_e : (obs91_idxAt M A i).1 = (obs91_idxAt M A j).1
        · rw [hpathP_supp] at hvi hvj
          exact (obs91_same_edge_disj M A hij heq_e).1 v
            (List.mem_of_mem_tail (List.mem_of_mem_dropLast hvi))
            (List.mem_of_mem_tail (List.mem_of_mem_dropLast hvj))
        · have hv1 := hpathP_intern_in_edge i v hvi
          have hv2 := hpathP_intern_in_edge j v hvj
          rw [obs91_decomp_toWalk] at hv1 hv2
          have hne_E : (obs91_E_list H)[(obs91_idxAt M A i).1]'(obs91_idxAt M A i).1.2 ≠
              (obs91_E_list H)[(obs91_idxAt M A j).1]'(obs91_idxAt M A j).1.2 :=
            fun h => heq_e (Fin.ext (hE_nodup.getElem_inj_iff.mp h))
          have hp_edge := obs91_E_get_props H (obs91_idxAt M A i).1
          have hq_edge := obs91_E_get_props H (obs91_idxAt M A j).1
          exact M.intern_disjoint _ _ hp_edge.1 hp_edge.2 _ _ hq_edge.1 hq_edge.2 hne_E v hv1 hv2
      edge_disjoint := fun i j hij e hei hej => by
        rw [hpathP_edges] at hei hej
        by_cases heq_e : (obs91_idxAt M A i).1 = (obs91_idxAt M A j).1
        · exact (obs91_same_edge_disj M A hij heq_e).2 e hei hej
        · have he1 := (hblk_props i).2.1 e hei
          have he2 := (hblk_props j).2.1 e hej
          rw [obs91_decomp_toWalk] at he1 he2
          have hne_E : (obs91_E_list H)[(obs91_idxAt M A i).1]'(obs91_idxAt M A i).1.2 ≠
              (obs91_E_list H)[(obs91_idxAt M A j).1]'(obs91_idxAt M A j).1.2 :=
            fun h => heq_e (Fin.ext (hE_nodup.getElem_inj_iff.mp h))
          have hp_edge := obs91_E_get_props H (obs91_idxAt M A i).1
          have hq_edge := obs91_E_get_props H (obs91_idxAt M A j).1
          exact M.edge_disjoint hp_edge.1 hp_edge.2 hq_edge.1 hq_edge.2 hne_E he1 he2 }
  have hP_le_M : P.toGraph.IsSubgraph M.realization := by
    refine ⟨fun v hv => ?_, fun a b ⟨i, hi⟩ => ?_⟩
    · rcases Finset.mem_union.mp hv with hvT | hvbi
      · rcases hterm_prop v hvT with hvM | ⟨a, _, hav⟩
        · exact Finset.mem_union_left _ hvM
        · exact (M.realization.adj_verts a v hav).2
      · rcases Finset.mem_biUnion.mp hvbi with ⟨i, _, hvi⟩
        have hmem := List.mem_toFinset.mp hvi
        rw [show (P.path i).support = (pathP i).support from rfl, hpathP_supp] at hmem
        have hvW := ((hblk_props i).1 v hmem).1
        rw [obs91_decomp_toWalk] at hvW
        have hp_edge := obs91_E_get_props H (obs91_idxAt M A i).1
        have hp_mem := obs91_E_mem_edgePairs H (obs91_idxAt M A i).1
        exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr
          ⟨(obs91_E_list H)[(obs91_idxAt M A i).1]'(obs91_idxAt M A i).1.2, hp_mem, by
            rw [dite_eq_left_of_eq_true (eq_true hp_edge), List.mem_toFinset]; exact hvW⟩)
    · rw [show (P.path i).edges = (pathP i).edges from rfl, hpathP_edges] at hi
      have heW := (hblk_props i).2.1 s(a, b) hi
      rw [obs91_decomp_toWalk] at heW
      exact ⟨(obs91_E_list H)[(obs91_idxAt M A i).1]'(obs91_idxAt M A i).1.2,
        obs91_E_get_props H (obs91_idxAt M A i).1, heW⟩
  exact ⟨P, hpathP_supp, hterm_prop, hP_le_M⟩

open Classical in
private theorem obs91_reassemble {H G : RootedGraph} (M : RootedTopoMinor H G) (A : Finset ℕ)
    (P : DisPathsSol (G.graph.deleteVerts A) (obs91_T M A))
    (hP_supp : ∀ i : Fin (obs91_T M A).length,
      (P.path i).support =
        ((obs91_decompEdge M A (obs91_idxAt M A i).1).blocks[(obs91_idxAt M A i).2]'(obs91_idxAt M A i).2.2).2.support)
    (hP_le_M : P.toGraph.IsSubgraph M.realization)
    (Z U_all : Finset ℕ)
    (hZ_notA : ∀ z ∈ Z, z ∉ A)
    (hM_notU : ∀ x ∈ M.terminals, x ∉ U_all)
    (hZ_notM : ∀ z ∈ Z, z ∉ M.terminals)
    (P' : DisPathsSol ((G.graph.deleteVerts A).deleteVerts Z) (obs91_T M A))
    (hP'_V : ∀ x ∈ P'.toGraph.verts, x ∉ U_all → x ∈ P.toGraph.verts)
    (hP'_E : ∀ u w, P'.toGraph.adj.Adj u w → ¬ (u ∈ U_all ∧ w ∈ U_all) → P.toGraph.adj.Adj u w) :
    ∃ M' : RootedTopoMinor H (G.deleteVerts Z),
      M'.phi = M.phi ∧
      (∀ x ∈ M'.realization.verts, x ∉ U_all → x ∈ M.realization.verts) ∧
      (∀ u w, M'.realization.adj.Adj u w →
        ¬ (u ∈ U_all ∧ w ∈ U_all) → M.realization.adj.Adj u w) := by
  have hE_nodup := obs91_E_nodup H
  have hpathP_intern_in_edge : ∀ (i : Fin (obs91_T M A).length) (x : ℕ),
      x ∈ (P.path i).support.tail.dropLast →
      x ∈ (obs91_decompEdge M A (obs91_idxAt M A i).1).toWalk.support.tail.dropLast := by
    intro i x hx
    rw [hP_supp i] at hx
    exact WalkDecomp.mem_blocks_intern (obs91_decompEdge M A (obs91_idxAt M A i).1)
      ((obs91_decompEdge M A (obs91_idxAt M A i).1).blocks[(obs91_idxAt M A i).2]'(obs91_idxAt M A i).2.2)
      (List.getElem_mem (obs91_idxAt M A i).2.2) x hx
  -- `(G.graph.deleteVerts A).deleteVerts Z ≤ (G.deleteVerts Z).graph`.
  have hsub_GZ : ((G.graph.deleteVerts A).deleteVerts Z).IsSubgraph (G.deleteVerts Z).graph := by
    refine ⟨fun v hv => ?_, fun a b hab => ?_⟩
    · obtain ⟨hvS, hvZ⟩ := FinSimpleGraph.mem_deleteVerts_verts.mp hv
      exact FinSimpleGraph.mem_deleteVerts_verts.mpr
        ⟨(FinSimpleGraph.mem_deleteVerts_verts.mp hvS).1, hvZ⟩
    · obtain ⟨habS, haZ, hbZ⟩ := FinSimpleGraph.deleteVerts_adj_iff.mp hab
      exact FinSimpleGraph.deleteVerts_adj_iff.mpr
        ⟨(FinSimpleGraph.deleteVerts_adj_iff.mp habS).1, haZ, hbZ⟩
  -- Every `A`-incident edge of `(obs91_decompEdge M A e).toWalk` lies in `(G.deleteVerts Z).graph`.
  have hA_edge_GZ : ∀ (e : Fin (obs91_E_list H).length) (u v : ℕ),
      s(u, v) ∈ (obs91_decompEdge M A e).toWalk.edges → (u ∈ A ∨ v ∈ A) →
      (G.deleteVerts Z).graph.adj.Adj u v := by
    intro e u v he hAuv
    have huvG := (obs91_decompEdge M A e).toWalk.adj_of_mem_edges he
    have hnotZ : ∀ x y, s(x, y) ∈ (obs91_decompEdge M A e).toWalk.edges → x ∈ A → y ∉ Z := by
      intro x y hxy hxA hyZ
      by_cases hyA : y ∈ A
      · exact hZ_notA y hyZ hyA
      · obtain ⟨blk, hblk, hy_end⟩ := WalkDecomp.mem_blocks_end_of_A_edge (obs91_decompEdge M A e) hxy hxA hyA
        rcases List.mem_iff_getElem.mp hblk with ⟨b, hb, rfl⟩
        have hyT : y ∈ terminals (obs91_T M A) := by
          have htf : (obs91_T M A)[obs91_flatIdx M A e ⟨b, hb⟩]'(obs91_flatIdx M A e ⟨b, hb⟩).2 =
              ((obs91_decompEdge M A e).blocks[b]'hb).1 :=
            obs91_T_flatIdx M A e ⟨b, hb⟩
          rcases hy_end with hy1 | hy2
          · rw [← hy1, ← congrArg Prod.fst htf]; exact mem_terminals_fst (obs91_flatIdx M A e ⟨b, hb⟩)
          · rw [← hy2, ← congrArg Prod.snd htf]; exact mem_terminals_snd (obs91_flatIdx M A e ⟨b, hb⟩)
        exact (FinSimpleGraph.mem_deleteVerts_verts.mp (P'.terminals_in y hyT)).2 hyZ
    refine FinSimpleGraph.deleteVerts_adj_iff.mpr ⟨huvG, ?_, ?_⟩
    · rcases hAuv with huA | hvA
      · exact fun huZ => hZ_notA u huZ huA
      · exact hnotZ v u (by rwa [Sym2.eq_swap]) hvA
    · rcases hAuv with huA | hvA
      · exact hnotZ u v he huA
      · exact fun hvZ => hZ_notA v hvZ hvA
  -- Build the replacement walk in `(G.deleteVerts Z).graph` for every block `(e, b)`.
  let repl (e : Fin (obs91_E_list H).length) (b : Fin (obs91_decompEdge M A e).blocks.length) :
      (G.deleteVerts Z).graph.adj.Walk ((obs91_decompEdge M A e).blocks[b]'b.2).1.1
        ((obs91_decompEdge M A e).blocks[b]'b.2).1.2 :=
    SimpleGraph.Walk.copy (walk_lift hsub_GZ (P'.path (obs91_flatIdx M A e b)))
      (congrArg Prod.fst (obs91_T_flatIdx M A e b)) (congrArg Prod.snd (obs91_T_flatIdx M A e b))
  have hrepl_supp (e : Fin (obs91_E_list H).length) (b : Fin (obs91_decompEdge M A e).blocks.length) :
      (repl e b).support = (P'.path (obs91_flatIdx M A e b)).support := by
    simp [repl, walk_lift_support]
  have hrepl_edges (e : Fin (obs91_E_list H).length) (b : Fin (obs91_decompEdge M A e).blocks.length) :
      (repl e b).edges = (P'.path (obs91_flatIdx M A e b)).edges := by
    simp [repl, walk_lift_edges]
  have hrepl_isPath (e : Fin (obs91_E_list H).length) (b : Fin (obs91_decompEdge M A e).blocks.length) :
      (repl e b).IsPath := by
    rw [SimpleGraph.Walk.isPath_def, hrepl_supp]; exact (P'.isPath (obs91_flatIdx M A e b)).support_nodup
  have hrepl_noA (e : Fin (obs91_E_list H).length) (b : Fin (obs91_decompEdge M A e).blocks.length)
      (x : ℕ) (hx : x ∈ (repl e b).support) : x ∉ A := by
    rw [hrepl_supp] at hx
    have hxV : x ∈ ((G.graph.deleteVerts A).deleteVerts Z).verts :=
      P'.toGraph_le.1 (Finset.mem_union_right _
        (Finset.mem_biUnion.mpr ⟨obs91_flatIdx M A e b, Finset.mem_univ _, List.mem_toFinset.mpr hx⟩))
    exact (FinSimpleGraph.mem_deleteVerts_verts.mp (FinSimpleGraph.mem_deleteVerts_verts.mp hxV).1).2
  -- Distinct blocks of the same edge `e` are completely vertex-disjoint.
  have hrepl_disj_same : ∀ (e : Fin (obs91_E_list H).length)
      (b₁ b₂ : Fin (obs91_decompEdge M A e).blocks.length),
      b₁ ≠ b₂ → ∀ x ∈ (repl e b₁).support, x ∉ (repl e b₂).support := by
    intro e b₁ b₂ hne x hx1 hx2
    rw [hrepl_supp] at hx1 hx2
    have hfi_ne : obs91_flatIdx M A e b₁ ≠ obs91_flatIdx M A e b₂ := fun h => by
      have hsig := obs91_flatIdx_inj M A h
      cases hsig; exact hne rfl
    by_cases h1end : x = ((obs91_T M A)[obs91_flatIdx M A e b₁]'(obs91_flatIdx M A e b₁).2).1 ∨
        x = ((obs91_T M A)[obs91_flatIdx M A e b₁]'(obs91_flatIdx M A e b₁).2).2
    · have hxT : x ∈ terminals (obs91_T M A) :=
        h1end.elim (fun h => h ▸ mem_terminals_fst _) (fun h => h ▸ mem_terminals_snd _)
      have h2end : x = ((obs91_T M A)[obs91_flatIdx M A e b₂]'(obs91_flatIdx M A e b₂).2).1 ∨
          x = ((obs91_T M A)[obs91_flatIdx M A e b₂]'(obs91_flatIdx M A e b₂).2).2 := by
        by_contra h2; rw [not_or] at h2
        exact P'.intern_avoid_terminals (obs91_flatIdx M A e b₂) x
          (mem_intern_of_mem_support _ (P'.isPath _) hx2 h2.1 h2.2) hxT
      rw [obs91_T_flatIdx M A e b₁] at h1end
      rw [obs91_T_flatIdx M A e b₂] at h2end
      have hx_b1 : x ∈ ((obs91_decompEdge M A e).blocks[b₁]'b₁.2).2.support :=
        h1end.elim (fun h => h ▸ ((obs91_decompEdge M A e).blocks[b₁]'b₁.2).2.start_mem_support)
          (fun h => h ▸ ((obs91_decompEdge M A e).blocks[b₁]'b₁.2).2.end_mem_support)
      have hx_b2 : x ∈ ((obs91_decompEdge M A e).blocks[b₂]'b₂.2).2.support :=
        h2end.elim (fun h => h ▸ ((obs91_decompEdge M A e).blocks[b₂]'b₂.2).2.start_mem_support)
          (fun h => h ▸ ((obs91_decompEdge M A e).blocks[b₂]'b₂.2).2.end_mem_support)
      have hp_e : (obs91_decompEdge M A e).toWalk.IsPath := by
        rw [obs91_decomp_toWalk]; exact M.varphi_isPath _ _ _ _
      exact (WalkDecomp.blocks_pairwise_disj (obs91_decompEdge M A e) hp_e b₁ b₂ hne).1 x hx_b1 hx_b2
    · rw [not_or] at h1end
      have hx1i := mem_intern_of_mem_support _ (P'.isPath _) hx1 h1end.1 h1end.2
      by_cases h2end : x = ((obs91_T M A)[obs91_flatIdx M A e b₂]'(obs91_flatIdx M A e b₂).2).1 ∨
          x = ((obs91_T M A)[obs91_flatIdx M A e b₂]'(obs91_flatIdx M A e b₂).2).2
      · exact P'.intern_avoid_terminals (obs91_flatIdx M A e b₁) x hx1i
          (h2end.elim (fun h => h ▸ mem_terminals_fst _) (fun h => h ▸ mem_terminals_snd _))
      · rw [not_or] at h2end
        have hx2i := mem_intern_of_mem_support _ (P'.isPath _) hx2 h2end.1 h2end.2
        exact P'.intern_disjoint _ _ hfi_ne x hx1i hx2i
  -- Reassembled walk for each edge `e : Fin (obs91_E_list H).length`.
  let walkNew (e : Fin (obs91_E_list H).length) :
      (G.deleteVerts Z).graph.adj.Walk (M.phi ((obs91_E_list H)[e]'e.2).1) (M.phi ((obs91_E_list H)[e]'e.2).2) :=
    (obs91_decompEdge M A e).reassemble (hA_edge_GZ e) (repl e)
  have hwalkNew_isPath (e : Fin (obs91_E_list H).length) : (walkNew e).IsPath :=
    WalkDecomp.reassemble_isPath (obs91_decompEdge M A e)
      (by rw [obs91_decomp_toWalk]; exact M.varphi_isPath _ _ _ _)
      (hA_edge_GZ e) (repl e) (hrepl_isPath e) (hrepl_noA e) (hrepl_disj_same e)
  -- No branch vertex `M.phi h` is internal to `walkNew e` (using `hP'_V` exterior preservation).
  have hwalkNew_avoid_branch : ∀ (e : Fin (obs91_E_list H).length) (h : ℕ), h ∈ H.graph.verts →
      M.phi h ∉ (walkNew e).support.tail.dropLast := by
    intro e h hh hmem
    obtain ⟨hne1, hne2⟩ := walk_mem_intern_ne_ends (walkNew e) (hwalkNew_isPath e) hmem
    have hsupp := List.mem_of_mem_tail (List.mem_of_mem_dropLast hmem)
    rcases WalkDecomp.reassemble_support_subset (obs91_decompEdge M A e) (hA_edge_GZ e) (repl e) (M.phi h) hsupp with
      ⟨hW, _⟩ | ⟨b, hb⟩
    · rw [obs91_decomp_toWalk] at hW
      exact M.intern_avoid_branch _ _ _ _ h hh
        (mem_intern_of_mem_support _ (M.varphi_isPath _ _ _ _) hW hne1 hne2)
    · rw [hrepl_supp] at hb
      by_cases hend : M.phi h = ((obs91_T M A)[obs91_flatIdx M A e b]'(obs91_flatIdx M A e b).2).1 ∨
          M.phi h = ((obs91_T M A)[obs91_flatIdx M A e b]'(obs91_flatIdx M A e b).2).2
      · rw [obs91_T_flatIdx M A e b] at hend
        have hmb : M.phi h ∈ ((obs91_decompEdge M A e).blocks[b]'b.2).2.support :=
          hend.elim (fun h1 => h1.symm ▸ ((obs91_decompEdge M A e).blocks[b]'b.2).2.start_mem_support)
            (fun h2 => h2.symm ▸ ((obs91_decompEdge M A e).blocks[b]'b.2).2.end_mem_support)
        have hW := (WalkDecomp.mem_blocks_props (obs91_decompEdge M A e) _ (List.getElem_mem b.2)).1 _ hmb |>.1
        rw [obs91_decomp_toWalk] at hW
        exact M.intern_avoid_branch _ _ _ _ h hh
          (mem_intern_of_mem_support _ (M.varphi_isPath _ _ _ _) hW hne1 hne2)
      · rw [not_or] at hend
        have hbi := mem_intern_of_mem_support _ (P'.isPath _) hb hend.1 hend.2
        have hphi_M : M.phi h ∈ M.terminals := Finset.mem_image.mpr ⟨h, hh, rfl⟩
        have hphi_P' : M.phi h ∈ P'.toGraph.verts := Finset.mem_union_right _
          (Finset.mem_biUnion.mpr ⟨obs91_flatIdx M A e b, Finset.mem_univ _, List.mem_toFinset.mpr hb⟩)
        have hphi_P : M.phi h ∈ P.toGraph.verts := hP'_V _ hphi_P' (hM_notU _ hphi_M)
        rcases Finset.mem_union.mp hphi_P with hT | hbiP
        · exact P'.intern_avoid_terminals (obs91_flatIdx M A e b) (M.phi h) hbi hT
        · rcases Finset.mem_biUnion.mp hbiP with ⟨j, _, hj⟩
          have hj_supp := List.mem_toFinset.mp hj
          by_cases hjend : M.phi h = ((obs91_T M A)[j]'j.2).1 ∨ M.phi h = ((obs91_T M A)[j]'j.2).2
          · exact P'.intern_avoid_terminals (obs91_flatIdx M A e b) (M.phi h) hbi
              (hjend.elim (fun heq => heq ▸ mem_terminals_fst j) (fun heq => heq ▸ mem_terminals_snd j))
          · rw [not_or] at hjend
            have hji := mem_intern_of_mem_support _ (P.isPath j) hj_supp hjend.1 hjend.2
            have hji_e := hpathP_intern_in_edge j (M.phi h) hji
            rw [obs91_decomp_toWalk] at hji_e
            exact M.intern_avoid_branch _ _ _ _ h hh hji_e
  -- Distinct edges `e₁ ≠ e₂` produce internally vertex-disjoint walks `walkNew e₁, walkNew e₂`.
  have hwalkNew_intern_disj : ∀ (e₁ e₂ : Fin (obs91_E_list H).length), e₁ ≠ e₂ → ∀ x,
      x ∈ (walkNew e₁).support.tail.dropLast → x ∉ (walkNew e₂).support.tail.dropLast := by
    intro e₁ e₂ hne x hx1 hx2
    obtain ⟨h1a, h1b⟩ := walk_mem_intern_ne_ends (walkNew e₁) (hwalkNew_isPath e₁) hx1
    obtain ⟨h2a, h2b⟩ := walk_mem_intern_ne_ends (walkNew e₂) (hwalkNew_isPath e₂) hx2
    have hne_E : (obs91_E_list H)[e₁]'e₁.2 ≠ (obs91_E_list H)[e₂]'e₂.2 :=
      fun h => hne (Fin.ext (hE_nodup.getElem_inj_iff.mp h))
    have hsupp1 := List.mem_of_mem_tail (List.mem_of_mem_dropLast hx1)
    have hsupp2 := List.mem_of_mem_tail (List.mem_of_mem_dropLast hx2)
    rcases WalkDecomp.reassemble_support_subset (obs91_decompEdge M A e₁) (hA_edge_GZ e₁) (repl e₁) x hsupp1 with
      ⟨hW1, hxA⟩ | ⟨b₁, hb1⟩
    · rcases WalkDecomp.reassemble_support_subset (obs91_decompEdge M A e₂) (hA_edge_GZ e₂) (repl e₂) x hsupp2 with
        ⟨hW2, _⟩ | ⟨b₂, hb2⟩
      · rw [obs91_decomp_toWalk] at hW1 hW2
        exact M.intern_disjoint _ _ _ _ _ _ _ _ hne_E x
          (mem_intern_of_mem_support _ (M.varphi_isPath _ _ _ _) hW1 h1a h1b)
          (mem_intern_of_mem_support _ (M.varphi_isPath _ _ _ _) hW2 h2a h2b)
      · exact hrepl_noA e₂ b₂ x hb2 hxA
    · rcases WalkDecomp.reassemble_support_subset (obs91_decompEdge M A e₂) (hA_edge_GZ e₂) (repl e₂) x hsupp2 with
        ⟨_, hxA⟩ | ⟨b₂, hb2⟩
      · exact hrepl_noA e₁ b₁ x hb1 hxA
      · rw [hrepl_supp] at hb1 hb2
        have hfi_ne : obs91_flatIdx M A e₁ b₁ ≠ obs91_flatIdx M A e₂ b₂ := fun h =>
          hne (congrArg Sigma.fst (obs91_flatIdx_inj M A h))
        by_cases h1end : x = ((obs91_T M A)[obs91_flatIdx M A e₁ b₁]'(obs91_flatIdx M A e₁ b₁).2).1 ∨
            x = ((obs91_T M A)[obs91_flatIdx M A e₁ b₁]'(obs91_flatIdx M A e₁ b₁).2).2
        · have hxT : x ∈ terminals (obs91_T M A) :=
            h1end.elim (fun h => h ▸ mem_terminals_fst _) (fun h => h ▸ mem_terminals_snd _)
          have h2end : x = ((obs91_T M A)[obs91_flatIdx M A e₂ b₂]'(obs91_flatIdx M A e₂ b₂).2).1 ∨
              x = ((obs91_T M A)[obs91_flatIdx M A e₂ b₂]'(obs91_flatIdx M A e₂ b₂).2).2 := by
            by_contra h2; rw [not_or] at h2
            exact P'.intern_avoid_terminals (obs91_flatIdx M A e₂ b₂) x
              (mem_intern_of_mem_support _ (P'.isPath _) hb2 h2.1 h2.2) hxT
          rw [obs91_T_flatIdx M A e₁ b₁] at h1end
          rw [obs91_T_flatIdx M A e₂ b₂] at h2end
          have hW1 : x ∈ (obs91_decompEdge M A e₁).toWalk.support :=
            (WalkDecomp.mem_blocks_props (obs91_decompEdge M A e₁) _ (List.getElem_mem b₁.2)).1 x
              (h1end.elim (fun h => h ▸ ((obs91_decompEdge M A e₁).blocks[b₁]'b₁.2).2.start_mem_support)
                (fun h => h ▸ ((obs91_decompEdge M A e₁).blocks[b₁]'b₁.2).2.end_mem_support)) |>.1
          have hW2 : x ∈ (obs91_decompEdge M A e₂).toWalk.support :=
            (WalkDecomp.mem_blocks_props (obs91_decompEdge M A e₂) _ (List.getElem_mem b₂.2)).1 x
              (h2end.elim (fun h => h ▸ ((obs91_decompEdge M A e₂).blocks[b₂]'b₂.2).2.start_mem_support)
                (fun h => h ▸ ((obs91_decompEdge M A e₂).blocks[b₂]'b₂.2).2.end_mem_support)) |>.1
          rw [obs91_decomp_toWalk] at hW1 hW2
          exact M.intern_disjoint _ _ _ _ _ _ _ _ hne_E x
            (mem_intern_of_mem_support _ (M.varphi_isPath _ _ _ _) hW1 h1a h1b)
            (mem_intern_of_mem_support _ (M.varphi_isPath _ _ _ _) hW2 h2a h2b)
        · rw [not_or] at h1end
          have hx1i := mem_intern_of_mem_support _ (P'.isPath _) hb1 h1end.1 h1end.2
          by_cases h2end : x = ((obs91_T M A)[obs91_flatIdx M A e₂ b₂]'(obs91_flatIdx M A e₂ b₂).2).1 ∨
              x = ((obs91_T M A)[obs91_flatIdx M A e₂ b₂]'(obs91_flatIdx M A e₂ b₂).2).2
          · exact P'.intern_avoid_terminals (obs91_flatIdx M A e₁ b₁) x hx1i
              (h2end.elim (fun h => h ▸ mem_terminals_fst _) (fun h => h ▸ mem_terminals_snd _))
          · rw [not_or] at h2end
            have hx2i := mem_intern_of_mem_support _ (P'.isPath _) hb2 h2end.1 h2end.2
            exact P'.intern_disjoint _ _ hfi_ne x hx1i hx2i
  -- Map `(u, v)` with `u < v ∧ H.adj u v` to its index in `obs91_E_list H`.
  have hedge_idx : ∀ (u v : ℕ), u < v → H.graph.adj.Adj u v →
      ∃ e : Fin (obs91_E_list H).length, (obs91_E_list H)[e]'e.2 = (u, v) := by
    intro u v hlt hadj
    have hmem : (u, v) ∈ obs91_E_list H := (obs91_E_mem H (u, v)).mpr ⟨hlt, hadj⟩
    rcases List.mem_iff_getElem.mp hmem with ⟨k, hk, hkeq⟩
    exact ⟨⟨k, hk⟩, hkeq⟩
  let eIdx (u v : ℕ) (hlt : u < v) (hadj : H.graph.adj.Adj u v) : Fin (obs91_E_list H).length :=
    (hedge_idx u v hlt hadj).choose
  have heIdx_eq (u v : ℕ) (hlt : u < v) (hadj : H.graph.adj.Adj u v) :
      (obs91_E_list H)[eIdx u v hlt hadj]'(eIdx u v hlt hadj).2 = (u, v) :=
    (hedge_idx u v hlt hadj).choose_spec
  let varphiNew (u v : ℕ) (hlt : u < v) (hadj : H.graph.adj.Adj u v) :
      (G.deleteVerts Z).graph.adj.Walk (M.phi u) (M.phi v) :=
    SimpleGraph.Walk.copy (walkNew (eIdx u v hlt hadj))
      (congrArg (M.phi ∘ Prod.fst) (heIdx_eq u v hlt hadj))
      (congrArg (M.phi ∘ Prod.snd) (heIdx_eq u v hlt hadj))
  let M' : RootedTopoMinor H (G.deleteVerts Z) :=
    { phi := M.phi
      phi_maps := fun h hh => FinSimpleGraph.mem_deleteVerts_verts.mpr
        ⟨M.phi_maps h hh, fun hZ => hZ_notM _ hZ (Finset.mem_image.mpr ⟨h, hh, rfl⟩)⟩
      phi_inj := M.phi_inj
      phi_roots := fun h hh =>
        ⟨Finset.mem_sdiff.mpr ⟨(M.phi_roots h hh).1,
          fun hZ => hZ_notM _ hZ (Finset.mem_image.mpr ⟨h, H.roots_sub hh, rfl⟩)⟩,
         (M.phi_roots h hh).2⟩
      varphi := varphiNew
      varphi_isPath := fun u v hlt hadj => by
        rw [SimpleGraph.Walk.isPath_def]; simp only [varphiNew, SimpleGraph.Walk.support_copy]
        exact (hwalkNew_isPath (eIdx u v hlt hadj)).support_nodup
      intern_avoid_branch := fun u v hlt hadj h hh => by
        simp only [varphiNew, SimpleGraph.Walk.support_copy]
        exact hwalkNew_avoid_branch (eIdx u v hlt hadj) h hh
      intern_disjoint := fun u₁ v₁ h1 ha1 u₂ v₂ h2 ha2 hne x => by
        simp only [varphiNew, SimpleGraph.Walk.support_copy]
        have hne_i : eIdx u₁ v₁ h1 ha1 ≠ eIdx u₂ v₂ h2 ha2 := fun h => by
          have := congrArg (fun idx : Fin (obs91_E_list H).length => (obs91_E_list H)[idx]'idx.2) h
          rw [heIdx_eq u₁ v₁ h1 ha1, heIdx_eq u₂ v₂ h2 ha2] at this; exact hne this
        exact hwalkNew_intern_disj _ _ hne_i x }
  refine ⟨M', rfl, ?_, ?_⟩
  · -- Vertex exterior preservation outside `U_all`.
    intro x hx hxNotU
    rcases Finset.mem_union.mp hx with hxT | hxbi
    · exact Finset.mem_union_left _ hxT
    · rcases Finset.mem_biUnion.mp hxbi with ⟨p, hp_mem, hxp⟩
      split_ifs at hxp with hp
      · have hmem : x ∈ (walkNew (eIdx p.1 p.2 hp.1 hp.2)).support := by
          simpa only [M', varphiNew, SimpleGraph.Walk.support_copy] using List.mem_toFinset.mp hxp
        rcases WalkDecomp.reassemble_support_subset _ _ _ x hmem with ⟨hW, _⟩ | ⟨b, hb⟩
        · rw [obs91_decomp_toWalk] at hW
          have hW' : x ∈ (M.varphi p.1 p.2 hp.1 hp.2).support := by
            have hcast : ∀ (q : ℕ × ℕ) (hq : q.1 < q.2 ∧ H.graph.adj.Adj q.1 q.2),
                q = p → x ∈ (M.varphi q.1 q.2 hq.1 hq.2).support →
                x ∈ (M.varphi p.1 p.2 hp.1 hp.2).support := by
              rintro q hq rfl hx; exact hx
            exact hcast _ (obs91_E_get_props H _) (heIdx_eq p.1 p.2 hp.1 hp.2) hW
          exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr
            ⟨p, hp_mem, by rw [dite_eq_left_of_eq_true (eq_true hp), List.mem_toFinset]; exact hW'⟩)
        · rw [hrepl_supp] at hb
          have hxP' : x ∈ P'.toGraph.verts := Finset.mem_union_right _
            (Finset.mem_biUnion.mpr ⟨obs91_flatIdx M A _ b, Finset.mem_univ _, List.mem_toFinset.mpr hb⟩)
          exact hP_le_M.1 (hP'_V x hxP' hxNotU)
      · simp at hxp
  · -- Edge exterior preservation outside `U_all`.
    rintro u w ⟨p, hp, he⟩ hnotBoth
    have he' : s(u, w) ∈ (walkNew (eIdx p.1 p.2 hp.1 hp.2)).edges := by
      simpa only [M', varphiNew, SimpleGraph.Walk.edges_copy] using he
    rcases WalkDecomp.reassemble_edges_subset _ _ _ u w he' with ⟨hW, _⟩ | ⟨b, hb⟩
    · rw [obs91_decomp_toWalk] at hW
      exact ⟨(obs91_E_list H)[eIdx p.1 p.2 hp.1 hp.2]'(eIdx p.1 p.2 hp.1 hp.2).2, obs91_E_get_props H _, hW⟩
    · rw [hrepl_edges] at hb
      exact hP_le_M.2 (hP'_E u w ⟨obs91_flatIdx M A _ b, hb⟩ hnotBoth)

open Classical in
/-- **Observation 9.1** (`[FLPSZ]`, p. 47): given a rooted topological minor witness
`M : RootedTopoMinor H G` with `|E(H)| ≤ δ_star` and apex set `A` with `|A| ≤ t`, the subgraph
`J \ A` of `M.realization` decomposes into a `DisPathsSol (G.graph.deleteVerts A) T` with:
1. `T.length ≤ δ_star + t`,
2. every terminal `x ∈ terminals T` either lies in `M.terminals` or is adjacent in `M.realization`
   to some `a ∈ A`,
3. `P.toGraph.IsSubgraph M.realization`, and
4. for any `Z ⊆ V(G) \ A` disjoint from `M.terminals` and any `U_all` disjoint from `M.terminals`,
   every rerouted `DisPathsSol ((G.graph.deleteVerts A).deleteVerts Z) T` preserving exterior
   vertices and edges outside `U_all` reassembles into a `RootedTopoMinor H (G.deleteVerts Z)` `M'`
   with `M'.phi = M.phi` and preserving all vertices and edges of `M.realization` outside `U_all`. -/
public theorem observation_9_1 {H G : RootedGraph} (M : RootedTopoMinor H G)
    {δ_star t : ℕ} (hE_le : H.graph.edgePairs.card ≤ δ_star)
    {A : Finset ℕ} (hA_card : A.card ≤ t) :
    let Gstar := G.graph.deleteVerts A
    ∃ (T : List (ℕ × ℕ)) (P : DisPathsSol Gstar T),
      T.length ≤ δ_star + t ∧
      (∀ x ∈ terminals T, x ∈ M.terminals ∨ ∃ a ∈ A, M.realization.adj.Adj a x) ∧
      P.toGraph.IsSubgraph M.realization ∧
      (∀ (Z U_all : Finset ℕ),
        (∀ z ∈ Z, z ∉ A) →
        (∀ x ∈ M.terminals, x ∉ U_all) →
        (∀ z ∈ Z, z ∉ M.terminals) →
        (∀ a ∈ A, ∀ x ∈ U_all, ¬ M.realization.adj.Adj a x) →
        ∀ P' : DisPathsSol (Gstar.deleteVerts Z) T,
          (∀ x ∈ P'.toGraph.verts, x ∉ U_all → x ∈ P.toGraph.verts) →
          (∀ u w, P'.toGraph.adj.Adj u w → ¬ (u ∈ U_all ∧ w ∈ U_all) → P.toGraph.adj.Adj u w) →
          ∃ M' : RootedTopoMinor H (G.deleteVerts Z),
            M'.phi = M.phi ∧
            (∀ x ∈ M'.realization.verts, x ∉ U_all → x ∈ M.realization.verts) ∧
            (∀ u w, M'.realization.adj.Adj u w →
              ¬ (u ∈ U_all ∧ w ∈ U_all) → M.realization.adj.Adj u w)) := by
  obtain ⟨P, hP_supp, hterm_prop, hP_le_M⟩ := obs91_build_P M A
  exact ⟨obs91_T M A, P, obs91_T_length_le M hE_le hA_card, hterm_prop, hP_le_M,
    fun Z U_all hZ_notA hM_notU hZ_notM _ P' hP'_V hP'_E =>
      obs91_reassemble M A P hP_supp hP_le_M Z U_all hZ_notA hM_notU hZ_notM P' hP'_V hP'_E⟩

/-! ## Corollary 9.2: Wrapped sequence irrelevance for `δ⋆`-folios -/

open Classical in
/-- **Corollary 9.2** (`[FLPSZ]`, pp. 47–48), keeping exterior preservation outside
`wrapSeqRegion D seq` (as required by Lemma 13.4 and the apex-or-folio step of Lemma 14.1).

Let `G` be a rooted graph with apex set `A ⊆ V(G)` (`|A| ≤ t`), and let `(A', B')` be a separation
of `G \ A` with a normalized `C`-flat decomposition `D` of `Bstar = B' + E(C)`. Let `seq` be a
wrapped sequence in `D.plane` of wrap depth `r = h (2 * (δ_star + t)) + 1`, with
`Z = wrapSeqVerts seq` and `U_all = wrapSeqRegion D seq`.

Suppose every `H` in the `δ_star`-folio of `G` has a witness `M : RootedTopoMinor H G` whose
branch vertices avoid `U_all` and whose realization has no edge between `A` and `U_all` (and in
particular `G.roots` is disjoint from `U_all`). Then:
1. `G` and `G.deleteVerts Z` have the exact same `δ_star`-folio:
   `∀ H, InDeltaFolio δ_star G H ↔ InDeltaFolio δ_star (G.deleteVerts Z) H`.
2. For every `H` with `|E(H)| + isolated(H) ≤ δ_star` and every witness `M : RootedTopoMinor H G`
   whose terminals avoid `U_all` and whose realization has no edge between `A` and `U_all`, there
   exists a witness `M' : RootedTopoMinor H (G.deleteVerts Z)` such that:
   - `M'.phi = M.phi` (identical branch vertices / terminals),
   - `∀ z ∈ Z, z ∉ M'.realization.verts` (no vertex of `Z` is used),
   - `∀ x ∈ M'.realization.verts, x ∉ U_all → x ∈ M.realization.verts`,
   - `∀ u w, M'.realization.adj.Adj u w → ¬ (u ∈ U_all ∧ w ∈ U_all) → M.realization.adj.Adj u w`. -/
public theorem corollary_9_2 {h : ℕ → ℕ} (hProp92 : Proposition92Statement h)
    {G : RootedGraph} {A : Finset ℕ} {t δ_star : ℕ} (hA_card : A.card ≤ t)
    {A' B' Bstar : FinSimpleGraph} {D : CFlatDecomp Bstar}
    (hsep : (G.graph.deleteVerts A).IsSep A' B')
    (hB'_verts : Bstar.verts = B'.verts)
    (hB'_le : B'.adj ≤ Bstar.adj)
    (hextra : ∀ u v, Bstar.adj.Adj u v → ¬ B'.adj.Adj u v →
      D.plane.OnCycleVert D.outerCycle u ∧ D.plane.OnCycleVert D.outerCycle v)
    (hsep_C : ∀ v, v ∈ A'.verts ∩ B'.verts ↔ D.plane.OnCycleVert D.outerCycle v)
    (hnorm : D.IsNormalized)
    (seq : List (Finset ℕ × (Fin (h (2 * (δ_star + t)) + 2) → List (Fin D.plane.map.F))))
    (hwrap : IsWrappedSeq D (h (2 * (δ_star + t)) + 1) seq)
    (hsol : ∀ H : RootedGraph, InDeltaFolio δ_star G H →
      ∃ M : RootedTopoMinor H G,
        (∀ x ∈ M.terminals, x ∉ wrapSeqRegion D seq) ∧
        (∀ a ∈ A, ∀ x ∈ wrapSeqRegion D seq, ¬ M.realization.adj.Adj a x)) :
    let Z := wrapSeqVerts seq
    let U_all := wrapSeqRegion D seq
    (∀ H : RootedGraph, InDeltaFolio δ_star G H ↔ InDeltaFolio δ_star (G.deleteVerts Z) H) ∧
    (∀ (H : RootedGraph) (M : RootedTopoMinor H G),
      H.graph.edgePairs.card + H.graph.isolatedVerts.card ≤ δ_star →
      (∀ x ∈ M.terminals, x ∉ U_all) →
      (∀ a ∈ A, ∀ x ∈ U_all, ¬ M.realization.adj.Adj a x) →
      ∃ M' : RootedTopoMinor H (G.deleteVerts Z),
        M'.phi = M.phi ∧
        (∀ z ∈ Z, z ∉ M'.realization.verts) ∧
        (∀ x ∈ M'.realization.verts, x ∉ U_all → x ∈ M.realization.verts) ∧
        (∀ u w, M'.realization.adj.Adj u w →
          ¬ (u ∈ U_all ∧ w ∈ U_all) → M.realization.adj.Adj u w)) := by
  intro Z U_all
  have hh_pos : 1 ≤ h (2 * (δ_star + t)) := hProp92.1 (2 * (δ_star + t))
  -- Every `z ∈ Z` lies in `U_all` and in `D.G0.verts`, hence outside `A`.
  have hZ_sub_Uall : Z ⊆ U_all := by
    intro z hz
    rcases Finset.mem_biUnion.mp hz with ⟨i, _, hzi⟩
    have hspec := hwrap i
    have hz_str := hspec.2.1 z hzi
    have hz_s := hspec.1.inStrictInner_lt (i := 0) (j := h (2 * (δ_star + t)) + 1)
      (by omega) (le_refl _) (Or.inr hz_str)
    have hz_base : z ∈ D.wrapBase ((seq[i]).2 ⟨h (2 * (δ_star + t)) + 1, by omega⟩) :=
      Finset.mem_filter.mpr ⟨(PlaneGraph.mem_verts_iff D.plane z).mpr hz_s.1, Or.inr hz_s⟩
    exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, Finset.mem_union_left _ hz_base⟩
  have hZ_notA : ∀ z ∈ Z, z ∉ A := by
    intro z hz
    rcases Finset.mem_biUnion.mp hz with ⟨i, _, hzi⟩
    have hz_G0 : z ∈ D.G0.verts := by
      rw [D.G0_verts_eq, PlaneGraph.mem_verts_iff]; exact (hwrap i).2.1 z hzi |>.1
    have hz_Gstar : z ∈ (G.graph.deleteVerts A).verts :=
      hsep.2.1.1 (hB'_verts ▸ D.G0_sub.1 hz_G0)
    exact (FinSimpleGraph.mem_deleteVerts_verts.mp hz_Gstar).2
  -- Core rerouting lemma for any single witness `M`.
  have hreroute : ∀ (H : RootedGraph) (M : RootedTopoMinor H G),
      H.graph.edgePairs.card + H.graph.isolatedVerts.card ≤ δ_star →
      (∀ x ∈ M.terminals, x ∉ U_all) →
      (∀ a ∈ A, ∀ x ∈ U_all, ¬ M.realization.adj.Adj a x) →
      ∃ M' : RootedTopoMinor H (G.deleteVerts Z),
        M'.phi = M.phi ∧
        (∀ z ∈ Z, z ∉ M'.realization.verts) ∧
        (∀ x ∈ M'.realization.verts, x ∉ U_all → x ∈ M.realization.verts) ∧
        (∀ u w, M'.realization.adj.Adj u w →
          ¬ (u ∈ U_all ∧ w ∈ U_all) → M.realization.adj.Adj u w) := by
    intro H M hcard hM_notU hnoA_Uall
    obtain ⟨T, P, hT_le, hterm_prop, _, hreassemble⟩ :=
      observation_9_1 M (by omega : H.graph.edgePairs.card ≤ δ_star) hA_card
    have hnoTerm : ∀ x ∈ terminals T, x ∉ U_all := by
      intro x hx hxU
      rcases hterm_prop x hx with hxM | ⟨a, haA, hax⟩
      · exact hM_notU x hxM hxU
      · exact hnoA_Uall a haA x hxU hax
    obtain ⟨P', hP'_V, hP'_E⟩ :=
      lemma_9_2 hProp92 hT_le seq.length hsep hB'_verts hB'_le hextra hsep_C hnorm
        seq rfl hwrap hnoTerm P
    obtain ⟨M', hphi, hV, hE⟩ :=
      hreassemble Z U_all hZ_notA hM_notU (fun z hz hM => hM_notU z hM (hZ_sub_Uall hz))
        hnoA_Uall P' hP'_V hP'_E
    refine ⟨M', hphi, fun z hz hzM' => ?_, hV, hE⟩
    exact (FinSimpleGraph.mem_deleteVerts_verts.mp (M'.realization_le.1 hzM')).2 hz
  refine ⟨fun H => ⟨fun hFolio => ?_, fun hFolio => ?_⟩, hreroute⟩
  · obtain ⟨M, hM_notU, hnoA⟩ := hsol H hFolio
    obtain ⟨M', _⟩ := hreroute H M hFolio.1 hM_notU hnoA
    exact ⟨hFolio.1, ⟨M'⟩⟩
  · rcases hFolio with ⟨hcard, ⟨M⟩⟩
    exact ⟨hcard, ⟨M.ofDeleteVerts⟩⟩

end

end MinorDecomp
