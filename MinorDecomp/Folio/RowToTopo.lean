module

public import MinorDecomp.Folio.ApexGridDefs
public import MinorDecomp.Flpsz.Section9Folio
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Linarith
import MinorDecomp.Wram.FastArithHook

/-!
# Minor-row to rooted-topological-minor bridge (the apex-or-folio step of Lemma 14.1)

This file formalizes the conversion between detail-`d` minor rows (`MinorDecomp.Row`,
`MinorDecomp.RowModel`) and rooted topological minors (`MinorDecomp.RootedTopoMinor`,
`MinorDecomp.InDeltaFolio`), used in our formalization's proof of Lemma 14.1 (`RootedMinor`,
Section 14, which invokes `[KPS, Theorem 3.8]`).

## Main results
* `rootedGraphOfInduced`: builds the `RootedGraph` on `U ⊆ V(F)` with roots `X ⊆ U` and `label = id`.
* `rowModel_to_rootedTopoMinor`: given `M : RowModel F R` on `U` with `R.detail ≤ d`, constructs a
  rooted graph `H` (`H.roots = X`, `H.label = id`) with
  `H.graph.edgePairs.card + H.graph.isolatedVerts.card ≤ folioApexD0 X.card d` together with:
  1. a witness `M_tm : RootedTopoMinor H (rootedGraphOfInduced F hF U X hU hXU)`, and
  2. a recovery function converting ANY `M' : RootedTopoMinor H G'` (for any rooted graph `G'`
     with `G'.roots = X`, `G'.label = id`, `G'.graph.verts ⊆ U'`, `G'.graph.adj ≤ F.adj`) into a
     `RowModel F R` whose branches stay inside `U'`.
* `folioOn_eq_of_rooted_delete`: if deleting `z ∈ U \ X` preserves all rooted topological minors
  `H ∈ InDeltaFolio δ (rootedGraphOfInduced F hF U X hU hXU)` (with `folioApexD0 X.card d ≤ δ`),
  then `folioOn F (U.erase z) X d = folioOn F U X d`.
-/

namespace MinorDecomp

/-! ## Helper: finite simple trees on `Finset ℕ` -/

private structure FinTree (V : Finset ℕ) where
  adj : SimpleGraph ℕ
  adj_verts : ∀ u v, adj.Adj u v → u ∈ V ∧ v ∈ V
  conn : (adj.induce (V : Set ℕ)).Connected
  acyc : (adj.induce (V : Set ℕ)).IsAcyclic

/-- Degree of `v` in a finite simple graph `(V, G)`. -/
private noncomputable def finDeg (V : Finset ℕ) (G : SimpleGraph ℕ) (v : ℕ) : ℕ := by
  classical
  exact (V.filter fun w => G.Adj v w).card

/-- Oriented edge pairs of `(V, G)`. -/
private noncomputable def finEdgePairs (V : Finset ℕ) (G : SimpleGraph ℕ) : Finset (ℕ × ℕ) := by
  classical
  exact (V ×ˢ V).filter fun p => p.1 < p.2 ∧ G.Adj p.1 p.2

/-- Existence of a spanning tree on any nonempty connected finite vertex set `V`. -/
private lemma exists_spanning_finTree (G : SimpleGraph ℕ) {V : Finset ℕ}
    (hconn : (G.induce (V : Set ℕ)).Connected) :
    ∃ T : FinTree V, T.adj ≤ G := by
  classical
  -- Induct on the number of edges in a connected spanning subgraph `E ⊆ edges(G[V])`.
  let allEdges : Finset (Sym2 ℕ) :=
    (V ×ˢ V).image (fun p => s(p.1, p.2)) |>.filter fun e =>
      ∃ u v, e = s(u, v) ∧ u ∈ V ∧ v ∈ V ∧ G.Adj u v
  let graphOf (E : Finset (Sym2 ℕ)) : SimpleGraph ℕ :=
    { Adj := fun u v => u ∈ V ∧ v ∈ V ∧ G.Adj u v ∧ s(u, v) ∈ E
      symm := ⟨fun _ _ ⟨hu, hv, hadj, he⟩ => ⟨hv, hu, hadj.symm, Sym2.eq_swap ▸ he⟩⟩
      loopless := ⟨fun _ ⟨_, _, hadj, _⟩ => G.loopless.irrefl _ hadj⟩ }
  have hall_conn : ((graphOf allEdges).induce (V : Set ℕ)).Connected := by
    have := hconn.nonempty
    refine ⟨fun a b => ?_⟩
    obtain ⟨w⟩ := hconn.preconnected a b
    induction w with
    | nil => exact SimpleGraph.Reachable.refl _
    | @cons x y _ hxy _ ih =>
      have he : s(x.1, y.1) ∈ allEdges := by
        simp only [allEdges, Finset.mem_filter, Finset.mem_image, Finset.mem_product]
        exact ⟨⟨(x.1, y.1), ⟨x.2, y.2⟩, rfl⟩, x.1, y.1, rfl, x.2, y.2, hxy⟩
      have hadj' : ((graphOf allEdges).induce (V : Set ℕ)).Adj x y := ⟨x.2, y.2, hxy, he⟩
      exact hadj'.reachable.trans ih
  have hmin : ∀ (n : ℕ) (E : Finset (Sym2 ℕ)), E.card ≤ n →
      ((graphOf E).induce (V : Set ℕ)).Connected →
      ∃ E' : Finset (Sym2 ℕ), ((graphOf E').induce (V : Set ℕ)).Connected ∧
        ((graphOf E').induce (V : Set ℕ)).IsAcyclic := by
    intro n
    induction n with
    | zero =>
      intro E hcard hEconn
      refine ⟨E, hEconn, ?_⟩
      intro v p hp
      have hlen := hp.three_le_length
      cases p with
      | nil => simp at hlen
      | cons h _ =>
        have hpos : 0 < E.card := Finset.card_pos.mpr ⟨_, h.2.2.2⟩
        wr_omega
    | succ n ih =>
      intro E hcard hEconn
      by_cases hacyc : ((graphOf E).induce (V : Set ℕ)).IsAcyclic
      · exact ⟨E, hEconn, hacyc⟩
      · unfold SimpleGraph.IsAcyclic at hacyc
        push Not at hacyc
        obtain ⟨v, p, hp⟩ := hacyc
        cases p with
        | nil => exact absurd hp.three_le_length (by simp)
        | @cons _ w _ hvw rest =>
          let e0 : Sym2 ℕ := s(v.1, w.1)
          have he0 : e0 ∈ E := hvw.2.2.2
          let E1 := E.erase e0
          have hcard1 : E1.card ≤ n := by
            have := Finset.card_erase_of_mem he0; dsimp only [E1]; wr_omega
          -- `rest` is a walk from `w` to `v` not using `s(v, w)` (since `p` is a cycle, edges are nodup).
          have hnot_rest : s(v, w) ∉ rest.edges := by
            have hnd := hp.edges_nodup
            rw [SimpleGraph.Walk.edges_cons, List.nodup_cons] at hnd
            exact hnd.1
          have hreach_wv : ((graphOf E1).induce (V : Set ℕ)).Reachable w v := by
            suffices ∀ {a b : (V : Set ℕ)} (q : ((graphOf E).induce (V : Set ℕ)).Walk a b),
                s(v, w) ∉ q.edges → ((graphOf E1).induce (V : Set ℕ)).Reachable a b from
              this rest hnot_rest
            intro a b q
            induction q with
            | nil => intro _; exact SimpleGraph.Reachable.refl _
            | @cons a₁ a₂ _ ha rest' ih' =>
              intro hnot
              rw [SimpleGraph.Walk.edges_cons, List.mem_cons] at hnot
              push Not at hnot
              have hne_e : s(a₁.1, a₂.1) ≠ e0 := by
                intro heq
                apply hnot.1
                dsimp only [e0] at heq
                rw [Sym2.eq_iff] at heq ⊢
                rcases heq with ⟨h1, h2⟩ | ⟨h1, h2⟩
                · exact Or.inl ⟨Subtype.ext h1.symm, Subtype.ext h2.symm⟩
                · exact Or.inr ⟨Subtype.ext h2.symm, Subtype.ext h1.symm⟩
              have hadj1 : ((graphOf E1).induce (V : Set ℕ)).Adj a₁ a₂ :=
                ⟨ha.1, ha.2.1, ha.2.2.1, Finset.mem_erase.mpr ⟨hne_e, ha.2.2.2⟩⟩
              exact hadj1.reachable.trans (ih' hnot.2)
          have hE1_conn : ((graphOf E1).induce (V : Set ℕ)).Connected := by
            have := hEconn.nonempty
            refine ⟨fun a b => ?_⟩
            obtain ⟨q⟩ := hEconn.preconnected a b
            induction q with
            | nil => exact SimpleGraph.Reachable.refl _
            | @cons a₁ a₂ _ ha _ ihq =>
              by_cases hsame : s(a₁.1, a₂.1) = e0
              · rw [Sym2.eq_iff] at hsame
                rcases hsame with ⟨h1, h2⟩ | ⟨h1, h2⟩
                · have ha1 : a₁ = v := Subtype.ext h1
                  have ha2 : a₂ = w := Subtype.ext h2
                  exact (ha1 ▸ ha2 ▸ hreach_wv.symm).trans ihq
                · have ha1 : a₁ = w := Subtype.ext h1
                  have ha2 : a₂ = v := Subtype.ext h2
                  exact (ha1 ▸ ha2 ▸ hreach_wv).trans ihq
              · have hadj1 : ((graphOf E1).induce (V : Set ℕ)).Adj a₁ a₂ :=
                  ⟨ha.1, ha.2.1, ha.2.2.1, Finset.mem_erase.mpr ⟨hsame, ha.2.2.2⟩⟩
                exact hadj1.reachable.trans ihq
          exact ih E1 hcard1 hE1_conn
  obtain ⟨E', hconn', hacyc'⟩ := hmin allEdges.card allEdges le_rfl hall_conn
  exact ⟨⟨graphOf E', fun _ _ h => ⟨h.1, h.2.1⟩, hconn', hacyc'⟩, fun _ _ h => h.2.2.1⟩

/-- Pruning a finite tree to remove all vertices outside `K` of degree `≤ 1`, yielding a subtree
on `V' ⊆ V` containing `K` in which every vertex of `V' \ K` has degree `≥ 2`. -/
private lemma exists_pruned_finTree {V K : Finset ℕ} (T : FinTree V) (hKV : K ⊆ V) (hKne : K.Nonempty) :
    ∃ (V' : Finset ℕ) (T' : FinTree V'),
      K ⊆ V' ∧ V' ⊆ V ∧ T'.adj ≤ T.adj ∧
      ∀ x ∈ V', x ∉ K → 2 ≤ finDeg V' T'.adj x := by
  classical
  suffices ∀ (n : ℕ) (V : Finset ℕ) (T : FinTree V), V.card ≤ n → K ⊆ V →
      ∃ (V' : Finset ℕ) (T' : FinTree V'),
        K ⊆ V' ∧ V' ⊆ V ∧ T'.adj ≤ T.adj ∧
        ∀ x ∈ V', x ∉ K → 2 ≤ finDeg V' T'.adj x from
    this V.card V T le_rfl hKV
  intro n
  induction n with
  | zero =>
    intro V _ hcard hK
    have : 0 < V.card := Finset.card_pos.mpr (hKne.mono hK)
    wr_omega
  | succ n ih =>
    intro V T hcard hK
    by_cases hleaf : ∃ x ∈ V, x ∉ K ∧ finDeg V T.adj x ≤ 1
    · obtain ⟨x, hxV, hxK, hdeg⟩ := hleaf
      let V1 := V.erase x
      let G1 : SimpleGraph ℕ :=
        { Adj := fun u v => T.adj.Adj u v ∧ u ≠ x ∧ v ≠ x
          symm := ⟨fun _ _ ⟨h, h1, h2⟩ => ⟨h.symm, h2, h1⟩⟩
          loopless := ⟨fun _ ⟨h, _⟩ => T.adj.loopless.irrefl _ h⟩ }
      have hKV1 : K ⊆ V1 := fun k hk => Finset.mem_erase.mpr ⟨fun h => hxK (h ▸ hk), hK hk⟩
      have hcard1 : V1.card ≤ n := by have := Finset.card_erase_of_mem hxV; dsimp only [V1]; wr_omega
      have hconn1 : (G1.induce (V1 : Set ℕ)).Connected := by
        obtain ⟨k₀, hk₀⟩ := hKne
        have : Nonempty (V1 : Set ℕ) := ⟨⟨k₀, hKV1 hk₀⟩⟩
        refine ⟨fun a b => ?_⟩
        obtain ⟨p⟩ := T.conn.preconnected ⟨a.1, Finset.mem_of_mem_erase a.2⟩
          ⟨b.1, Finset.mem_of_mem_erase b.2⟩
        let q := p.toPath
        -- The simple path `q` between `a ≠ x` and `b ≠ x` cannot pass through `x` because `deg(x) ≤ 1`!
        have hx_not_q : (⟨x, hxV⟩ : (V : Set ℕ)) ∉ q.1.support := by
          intro hmem
          have hne_a : (⟨x, hxV⟩ : (V : Set ℕ)) ≠ ⟨a.1, Finset.mem_of_mem_erase a.2⟩ :=
            fun h => Finset.ne_of_mem_erase a.2 (congrArg Subtype.val h).symm
          have hne_b : (⟨x, hxV⟩ : (V : Set ℕ)) ≠ ⟨b.1, Finset.mem_of_mem_erase b.2⟩ :=
            fun h => Finset.ne_of_mem_erase b.2 (congrArg Subtype.val h).symm
          -- Split `q.1` at `⟨x, hxV⟩`: both incoming and outgoing neighbors are distinct in `V`!
          have hsplit : ∀ {s t : (V : Set ℕ)} (w : (T.adj.induce (V : Set ℕ)).Walk s t),
              w.IsPath → (⟨x, hxV⟩ : (V : Set ℕ)) ∈ w.support →
              (⟨x, hxV⟩ : (V : Set ℕ)) ≠ s → (⟨x, hxV⟩ : (V : Set ℕ)) ≠ t →
              ∃ u₁ u₂ : (V : Set ℕ), u₁ ≠ u₂ ∧ T.adj.Adj x u₁.1 ∧ T.adj.Adj x u₂.1 := by
            intro s t w hw hxmem hxs hxt
            induction w with
            | nil =>
              simp only [SimpleGraph.Walk.support_nil, List.mem_singleton] at hxmem
              exact absurd hxmem hxs
            | @cons s₁ s₂ s₃ h12 rest ihr =>
              rw [SimpleGraph.Walk.support_cons, List.mem_cons] at hxmem
              rcases hxmem with heq | htail
              · exact absurd heq hxs
              · by_cases hx2 : (⟨x, hxV⟩ : (V : Set ℕ)) = s₂
                · cases rest with
                  | nil => exact absurd hx2 hxt
                  | @cons _ s₄ _ h24 rest' =>
                    have hnd := hw.support_nodup
                    simp only [SimpleGraph.Walk.support_cons, List.nodup_cons, List.mem_cons] at hnd
                    have hne14 : s₁ ≠ s₄ := fun h => hnd.1 (Or.inr (h ▸ SimpleGraph.Walk.start_mem_support rest'))
                    have h1 : T.adj.Adj x s₁.1 := by
                      have h' : T.adj.Adj s₂.1 s₁.1 := h12.symm
                      rw [← congrArg Subtype.val hx2] at h'; exact h'
                    have h2 : T.adj.Adj x s₄.1 := by
                      have h' : T.adj.Adj s₂.1 s₄.1 := h24
                      rw [← congrArg Subtype.val hx2] at h'; exact h'
                    exact ⟨s₁, s₄, hne14, h1, h2⟩
                · exact ihr hw.of_cons htail hx2 hxt
          obtain ⟨u₁, u₂, hne12, ha1, ha2⟩ := hsplit q.1 q.2 hmem hne_a hne_b
          have hsub : ({u₁.1, u₂.1} : Finset ℕ) ⊆ V.filter (fun w => T.adj.Adj x w) := by
            intro z hz
            simp only [Finset.mem_insert, Finset.mem_singleton] at hz
            rcases hz with rfl | rfl
            · exact Finset.mem_filter.mpr ⟨u₁.2, ha1⟩
            · exact Finset.mem_filter.mpr ⟨u₂.2, ha2⟩
          have hcard2 : 2 ≤ finDeg V T.adj x := by
            have hne' : u₁.1 ≠ u₂.1 := fun h => hne12 (Subtype.ext h)
            calc 2 = ({u₁.1, u₂.1} : Finset ℕ).card := (Finset.card_pair hne').symm
              _ ≤ finDeg V T.adj x := Finset.card_le_card hsub
          wr_omega
        suffices ∀ {s t : (V : Set ℕ)} (w : (T.adj.induce (V : Set ℕ)).Walk s t),
            (⟨x, hxV⟩ : (V : Set ℕ)) ∉ w.support →
            ∀ (hs : s.1 ∈ V1) (ht : t.1 ∈ V1),
            (G1.induce (V1 : Set ℕ)).Reachable ⟨s.1, hs⟩ ⟨t.1, ht⟩ from
          this q.1 hx_not_q a.2 b.2
        intro s t w
        induction w with
        | nil => intro _ hs ht; exact SimpleGraph.Reachable.refl _
        | @cons s₁ s₂ _ h12 rest ihw =>
          intro hnot hs₁ hs₃
          rw [SimpleGraph.Walk.support_cons, List.mem_cons] at hnot
          push Not at hnot
          have hs₁_ne : s₁.1 ≠ x := Finset.ne_of_mem_erase hs₁
          have hs₂_ne : s₂.1 ≠ x := fun h => hnot.2 (by
            have : (⟨x, hxV⟩ : (V : Set ℕ)) = s₂ := Subtype.ext h.symm
            rw [this]; exact SimpleGraph.Walk.start_mem_support rest)
          have hs₂ : s₂.1 ∈ V1 := Finset.mem_erase.mpr ⟨hs₂_ne, s₂.2⟩
          have hadj1 : (G1.induce (V1 : Set ℕ)).Adj ⟨s₁.1, hs₁⟩ ⟨s₂.1, hs₂⟩ := ⟨h12, hs₁_ne, hs₂_ne⟩
          exact hadj1.reachable.trans (ihw hnot.2 hs₂ hs₃)
      have hacyc1 : (G1.induce (V1 : Set ℕ)).IsAcyclic := by
        let emb : G1.induce (V1 : Set ℕ) →g T.adj.induce (V : Set ℕ) :=
          ⟨fun a => ⟨a.1, Finset.mem_of_mem_erase a.2⟩, fun h => h.1⟩
        intro v p hp
        have hp' : (p.map emb).IsCycle :=
          hp.map (f := emb) (fun _ _ h => Subtype.ext (congrArg (fun z : (V : Set ℕ) => z.1) h))
        exact T.acyc (p.map emb) hp'
      let T1 : FinTree V1 :=
        ⟨G1, fun u v h => ⟨Finset.mem_erase.mpr ⟨h.2.1, (T.adj_verts u v h.1).1⟩,
          Finset.mem_erase.mpr ⟨h.2.2, (T.adj_verts u v h.1).2⟩⟩, hconn1, hacyc1⟩
      obtain ⟨V', T', hKV', hV'V1, hle', hdeg'⟩ := ih V1 T1 hcard1 hKV1
      exact ⟨V', T', hKV', hV'V1.trans (Finset.erase_subset x V), hle'.trans (fun _ _ h => h.1), hdeg'⟩
    · push Not at hleaf
      exact ⟨V, T, hK, Finset.Subset.rfl, le_rfl, hleaf⟩

/-- Handshaking lemma for `(V, G)`: `∑ v ∈ V, finDeg V G v = 2 * (finEdgePairs V G).card`. -/
private lemma sum_finDeg_eq_two_mul_edges (V : Finset ℕ) (G : SimpleGraph ℕ) :
    ∑ v ∈ V, finDeg V G v = 2 * (finEdgePairs V G).card := by
  classical
  let dirEdges := (V ×ˢ V).filter fun p => G.Adj p.1 p.2
  have hsum : ∑ v ∈ V, finDeg V G v = dirEdges.card := by
    have h1 : dirEdges = V.biUnion (fun v => (V.filter fun w => G.Adj v w).map
        ⟨fun w => (v, w), fun _ _ h => (Prod.mk.inj h).2⟩) := by
      ext ⟨u, w⟩
      simp only [dirEdges, Finset.mem_filter, Finset.mem_product, Finset.mem_biUnion,
        Finset.mem_map]
      constructor
      · rintro ⟨⟨hu, hw⟩, hadj⟩
        exact ⟨u, hu, w, ⟨hw, hadj⟩, rfl⟩
      · rintro ⟨u', hu, w', ⟨hw, hadj⟩, hEq⟩
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj hEq
        exact ⟨⟨hu, hw⟩, hadj⟩
    rw [h1, Finset.card_biUnion]
    · refine Finset.sum_congr rfl fun v _ => ?_
      rw [Finset.card_map]; rfl
    · intro u _ v _ huv
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro p hp1 hp2
      simp only [Finset.mem_map] at hp1 hp2
      obtain ⟨_, _, rfl⟩ := hp1
      obtain ⟨_, _, hEq⟩ := hp2
      exact huv (Prod.mk.inj hEq).1.symm
  let upper := finEdgePairs V G
  let lower := (V ×ˢ V).filter fun p => p.2 < p.1 ∧ G.Adj p.1 p.2
  have hpart : dirEdges = upper ∪ lower := by
    ext ⟨u, w⟩
    simp only [dirEdges, upper, lower, finEdgePairs, Finset.mem_union, Finset.mem_filter,
      Finset.mem_product]
    constructor
    · rintro ⟨⟨hu, hw⟩, hadj⟩
      have hne : u ≠ w := G.ne_of_adj hadj
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact Or.inl ⟨⟨hu, hw⟩, hlt, hadj⟩
      · exact Or.inr ⟨⟨hu, hw⟩, hgt, hadj⟩
    · rintro (⟨h, _, hadj⟩ | ⟨h, _, hadj⟩) <;> exact ⟨h, hadj⟩
  have hdisj : Disjoint upper lower := by
    rw [Finset.disjoint_left]
    intro p hp1 hp2
    simp only [upper, lower, finEdgePairs, Finset.mem_filter] at hp1 hp2
    wr_omega
  have hcard_eq : lower.card = upper.card := by
    refine Finset.card_bij (fun p _ => (p.2, p.1)) ?_ ?_ ?_
    · intro p hp
      simp only [lower, upper, finEdgePairs, Finset.mem_filter, Finset.mem_product] at hp ⊢
      exact ⟨⟨hp.1.2, hp.1.1⟩, hp.2.1, hp.2.2.symm⟩
    · intro p₁ _ p₂ _ h; ext <;> [exact (Prod.mk.inj h).2; exact (Prod.mk.inj h).1]
    · intro p hp
      simp only [lower, upper, finEdgePairs, Finset.mem_filter, Finset.mem_product] at hp ⊢
      exact ⟨(p.2, p.1), ⟨⟨hp.1.2, hp.1.1⟩, hp.2.1, hp.2.2.symm⟩, rfl⟩
  rw [hsum, hpart, Finset.card_union_of_disjoint hdisj, hcard_eq, two_mul]

/-- A finite tree on `V` has `(finEdgePairs V T.adj).card + 1 = V.card`. -/
private lemma finTree_edge_card {V : Finset ℕ} (T : FinTree V) :
    (finEdgePairs V T.adj).card + 1 = V.card := by
  classical
  have hisTree : (T.adj.induce (V : Set ℕ)).IsTree := ⟨T.conn, T.acyc⟩
  have hcard : Nat.card (T.adj.induce (V : Set ℕ)).edgeSet + 1 = Nat.card (V : Set ℕ) :=
    (SimpleGraph.isTree_iff_connected_and_card.mp hisTree).2
  have hV : Nat.card (V : Set ℕ) = V.card := Nat.card_coe_set_eq _ ▸ Set.ncard_coe_finset V
  have hE : (finEdgePairs V T.adj).card = Nat.card (T.adj.induce (V : Set ℕ)).edgeSet := by
    rw [Nat.card_coe_set_eq, Set.ncard_eq_toFinset_card']
    refine Finset.card_bij (fun p hp =>
        let hp' := (Finset.mem_filter.mp hp)
        let hv := Finset.mem_product.mp hp'.1
        s(⟨p.1, hv.1⟩, ⟨p.2, hv.2⟩)) ?_ ?_ ?_
    · intro p hp
      have hp' := Finset.mem_filter.mp hp
      rw [Set.mem_toFinset]
      exact hp'.2.2
    · intro p₁ hp₁ p₂ hp₂ heq
      have h1 := (Finset.mem_filter.mp hp₁).2.1
      have h2 := (Finset.mem_filter.mp hp₂).2.1
      rw [Sym2.eq_iff] at heq
      rcases heq with ⟨ha, hb⟩ | ⟨ha, hb⟩
      · exact Prod.ext (congrArg Subtype.val ha) (congrArg Subtype.val hb)
      · have h1' : p₁.1 = p₂.2 := congrArg Subtype.val ha
        have h2' : p₁.2 = p₂.1 := congrArg Subtype.val hb
        wr_omega
    · intro e he
      rw [Set.mem_toFinset] at he
      induction e using Sym2.ind with
      | _ a b =>
        have hadj : T.adj.Adj a.1 b.1 := he
        have hne : a.1 ≠ b.1 := T.adj.ne_of_adj hadj
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · refine ⟨(a.1, b.1), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨a.2, b.2⟩, hlt, hadj⟩, rfl⟩
        · refine ⟨(b.1, a.1), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨b.2, a.2⟩, hgt, hadj.symm⟩, ?_⟩
          exact Sym2.eq_swap
  rw [hE, ← hV]
  exact hcard

/-- Degree-3+ fork count bound in a pruned tree: if every vertex in `V \ K` has degree `≥ 2`,
then `(V.filter (fun x => 3 ≤ finDeg V T.adj x)).card ≤ 2 * K.card`. -/
private lemma finTree_forks_le {V K : Finset ℕ} (T : FinTree V) (_hKV : K ⊆ V)
    (hpruned : ∀ x ∈ V, x ∉ K → 2 ≤ finDeg V T.adj x) :
    (V.filter fun x => 3 ≤ finDeg V T.adj x).card ≤ 2 * K.card := by
  classical
  let forks := V.filter fun x => 3 ≤ finDeg V T.adj x
  let small := V.filter fun x => finDeg V T.adj x < 2
  have hsmall_sub : small ⊆ K := by
    intro x hx
    simp only [small, Finset.mem_filter] at hx
    by_contra hxK
    have := hpruned x hx.1 hxK; wr_omega
  have hsum_deg : ∑ v ∈ V, finDeg V T.adj v + 2 = 2 * V.card := by
    rw [sum_finDeg_eq_two_mul_edges V T.adj]
    have := finTree_edge_card T; wr_omega
  have hlow : ∑ v ∈ V, (if v ∈ forks then 3 else if v ∈ small then 0 else 2) ≤
      ∑ v ∈ V, finDeg V T.adj v := by
    refine Finset.sum_le_sum fun v hv => ?_
    split_ifs with h1 h2
    · exact (Finset.mem_filter.mp h1).2
    · exact Nat.zero_le _
    · simp only [small, Finset.mem_filter, not_and, not_lt] at h2
      exact h2 hv
  have hdisj : Disjoint forks small := by
    rw [Finset.disjoint_left]
    intro v h1 h2
    simp only [forks, small, Finset.mem_filter] at h1 h2; wr_omega
  have heval : ∑ v ∈ V, (if v ∈ forks then 3 else if v ∈ small then 0 else 2) + 2 * small.card =
      2 * V.card + forks.card := by
    have hsplit : ∀ v ∈ V,
        (if v ∈ forks then 3 else if v ∈ small then 0 else 2) + (if v ∈ small then 2 else 0) =
        2 + (if v ∈ forks then 1 else 0) := by
      intro v _
      by_cases h1 : v ∈ forks
      · have h2 : v ∉ small := Finset.disjoint_left.mp hdisj h1
        simp [h1, h2]
      · by_cases h2 : v ∈ small <;> simp [h1, h2]
    have hsum_eq := Finset.sum_congr rfl hsplit
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib] at hsum_eq
    have hfs : ∑ v ∈ V, (if v ∈ forks then 1 else 0) = forks.card := by
      rw [← Finset.sum_filter, Finset.filter_mem_eq_inter,
        Finset.inter_eq_right.mpr (Finset.filter_subset _ _), Finset.sum_const, smul_eq_mul, mul_one]
    have hss : ∑ v ∈ V, (if v ∈ small then 2 else 0) = 2 * small.card := by
      rw [← Finset.sum_filter, Finset.filter_mem_eq_inter,
        Finset.inter_eq_right.mpr (Finset.filter_subset _ _), Finset.sum_const, smul_eq_mul, mul_comm]
    have h2v : ∑ _v ∈ V, 2 = 2 * V.card := by simp [mul_comm]
    rw [hfs, hss, h2v] at hsum_eq
    exact hsum_eq
  have hsmall_le : small.card ≤ K.card := Finset.card_le_card hsmall_sub
  change forks.card ≤ 2 * K.card
  wr_omega

/-- Unique simple path in a finite tree `T` between two vertices `a, b ∈ V`. -/
private lemma finTree_unique_path {V : Finset ℕ} (T : FinTree V) {a b : (V : Set ℕ)}
    {p q : (T.adj.induce (V : Set ℕ)).Walk a b} (hp : p.IsPath) (hq : q.IsPath) : p = q := by
  have hisTree : (T.adj.induce (V : Set ℕ)).IsTree := ⟨T.conn, T.acyc⟩
  have hex := hisTree.existsUnique_path a b
  exact hex.unique hp hq

/-- Suppressing degree-2 vertices of a pruned tree `T` on `V` relative to `S ⊆ V` (containing all
vertices of degree `≠ 2`): produces a simple graph `H_adj` on `S` and internally vertex-disjoint
paths in `T` between endpoints of every `H_adj`-edge such that `H_adj` is connected on `S` and
has `< S.card` edges. -/
private lemma finTree_suppress {V S : Finset ℕ} (T : FinTree V) (hSV : S ⊆ V) (hSne : S.Nonempty)
    (hdeg2 : ∀ x ∈ V, x ∉ S → finDeg V T.adj x = 2) :
    ∃ (H_adj : SimpleGraph ℕ),
      (∀ u v, H_adj.Adj u v → u ∈ S ∧ v ∈ S) ∧
      (H_adj.induce (S : Set ℕ)).Connected ∧
      (finEdgePairs S H_adj).card < S.card ∧
      ∃ (P : ∀ u v, u < v → H_adj.Adj u v → T.adj.Walk u v),
        (∀ u v hlt ha, (P u v hlt ha).IsPath) ∧
        (∀ u v hlt ha, ∀ x ∈ (P u v hlt ha).support, x ∈ V) ∧
        (∀ u v hlt ha, ∀ s ∈ S, s ∉ (P u v hlt ha).support.tail.dropLast) ∧
        (∀ u₁ v₁ h1 ha1 u₂ v₂ h2 ha2, (u₁, v₁) ≠ (u₂, v₂) → ∀ x,
          x ∈ (P u₁ v₁ h1 ha1).support.tail.dropLast →
          x ∉ (P u₂ v₂ h2 ha2).support.tail.dropLast) := by
  classical
  have hisTree : (T.adj.induce (V : Set ℕ)).IsTree := ⟨T.conn, T.acyc⟩
  -- For any `a, b ∈ V`, `tPath a b` is the unique path in `T[V]`.
  let tPath (a b : (V : Set ℕ)) : (T.adj.induce (V : Set ℕ)).Path a b :=
    ⟨(hisTree.existsUnique_path a b).choose, (hisTree.existsUnique_path a b).choose_spec.1⟩
  have htPath_eq : ∀ {a b : (V : Set ℕ)} (p : (T.adj.induce (V : Set ℕ)).Path a b),
      p = tPath a b := fun p =>
    Subtype.ext (finTree_unique_path T p.2 (tPath _ _).2)
  -- Define `H_adj u v` iff `u, v ∈ S`, `u ≠ v`, and the unique path from `u` to `v` in `T` has no
  -- internal vertex in `S`.
  let H_adj : SimpleGraph ℕ :=
    { Adj := fun u v => ∃ (hu : u ∈ S) (hv : v ∈ S), u ≠ v ∧
        ∀ x ∈ (tPath ⟨u, hSV hu⟩ ⟨v, hSV hv⟩).1.support.tail.dropLast, x.1 ∉ S
      symm := ⟨fun u v ⟨hu, hv, hne, hint⟩ => by
        refine ⟨hv, hu, hne.symm, fun x hx => ?_⟩
        have hrev : (tPath ⟨v, hSV hv⟩ ⟨u, hSV hu⟩).1 = (tPath ⟨u, hSV hu⟩ ⟨v, hSV hv⟩).1.reverse :=
          finTree_unique_path T (tPath _ _).2 (tPath _ _).2.reverse
        rw [hrev] at hx
        have hmem_rev : ∀ {a b : (V : Set ℕ)} (w : (T.adj.induce (V : Set ℕ)).Walk a b) (z : (V : Set ℕ)),
            z ∈ w.reverse.support.tail.dropLast → z ∈ w.support.tail.dropLast := by
          intro a b w z hz
          have hr := SimpleGraph.Walk.support_reverse w
          rw [hr] at hz
          cases hs : w.support with
          | nil => exact absurd hs (SimpleGraph.Walk.support_ne_nil w)
          | cons p ps =>
            rw [hs] at hz
            cases ps with
            | nil => simp at hz
            | cons q qs =>
              have hne_q : (q :: qs).reverse ≠ [] := by simp
              rw [List.reverse_cons, List.tail_append_of_ne_nil hne_q,
                List.dropLast_append_of_ne_nil (by simp), List.dropLast_singleton,
                List.append_nil] at hz
              have hrev_tail : ∀ l : List (V : Set ℕ), l.reverse.tail = l.dropLast.reverse := by
                intro l; induction l with
                | nil => rfl
                | cons c cs ih =>
                  cases cs with
                  | nil => rfl
                  | cons d ds =>
                    rw [List.dropLast_cons_of_ne_nil (by simp), List.reverse_cons,
                      List.tail_append_of_ne_nil (by simp), ih, List.reverse_cons]
              rw [hrev_tail, List.mem_reverse] at hz
              simpa using hz
        exact hint x (hmem_rev (tPath ⟨u, hSV hu⟩ ⟨v, hSV hv⟩).1 x hx)⟩
      loopless := ⟨fun _ ⟨_, _, hne, _⟩ => hne rfl⟩ }
  -- Helper: split any path in `T[V]` between `a, b ∈ S` into a walk in `H_adj[S]`.
  have hH_conn : (H_adj.induce (S : Set ℕ)).Connected := by
    obtain ⟨s₀, hs₀⟩ := hSne
    have : Nonempty (S : Set ℕ) := ⟨⟨s₀, hs₀⟩⟩
    refine ⟨fun a b => ?_⟩
    suffices ∀ (k : ℕ) (a b : (S : Set ℕ)),
        (tPath ⟨a.1, hSV a.2⟩ ⟨b.1, hSV b.2⟩).1.length ≤ k →
        (H_adj.induce (S : Set ℕ)).Reachable a b from
      this (tPath ⟨a.1, hSV a.2⟩ ⟨b.1, hSV b.2⟩).1.length a b le_rfl
    intro k
    induction k with
    | zero =>
      intro a b hlen
      have hnil := SimpleGraph.Walk.eq_of_length_eq_zero (p := (tPath ⟨a.1, hSV a.2⟩ ⟨b.1, hSV b.2⟩).1)
        (Nat.eq_zero_of_le_zero hlen)
      have hab : a = b := Subtype.ext (congrArg (fun z : (V : Set ℕ) => z.1) hnil)
      rw [hab]
    | succ k ih =>
      intro a b hlen
      by_cases hab : a = b
      · rw [hab]
      · by_cases hint : ∀ x ∈ (tPath ⟨a.1, hSV a.2⟩ ⟨b.1, hSV b.2⟩).1.support.tail.dropLast, x.1 ∉ S
        · have hadj : (H_adj.induce (S : Set ℕ)).Adj a b :=
            ⟨a.2, b.2, fun h => hab (Subtype.ext h), hint⟩
          exact hadj.reachable
        · push Not at hint
          obtain ⟨x, hxmem, hxS⟩ := hint
          let p := (tPath ⟨a.1, hSV a.2⟩ ⟨b.1, hSV b.2⟩).1
          have hx_supp : x ∈ p.support :=
            List.mem_of_mem_tail (List.mem_of_mem_dropLast hxmem)
          have hne_ax : x ≠ ⟨a.1, hSV a.2⟩ := by
            have hnd := (tPath ⟨a.1, hSV a.2⟩ ⟨b.1, hSV b.2⟩).2.support_nodup
            cases hp : p.support with
            | nil => exact absurd hp (SimpleGraph.Walk.support_ne_nil p)
            | cons h tl =>
              have hh : h = ⟨a.1, hSV a.2⟩ := by
                simpa [hp] using SimpleGraph.Walk.head_support p
              rw [hp, List.nodup_cons] at hnd
              rw [hp, List.tail_cons] at hxmem
              exact fun heq => hnd.1 (hh.symm ▸ heq ▸ List.mem_of_mem_dropLast hxmem)
          have hne_bx : x ≠ ⟨b.1, hSV b.2⟩ := by
            have hnd := (tPath ⟨a.1, hSV a.2⟩ ⟨b.1, hSV b.2⟩).2.support_nodup
            have hlast : p.support.getLast (SimpleGraph.Walk.support_ne_nil p) = ⟨b.1, hSV b.2⟩ :=
              SimpleGraph.Walk.getLast_support p
            intro heq
            have hx_dl : x ∈ p.support.dropLast := by
              cases hp : p.support with
              | nil => exact absurd hp (SimpleGraph.Walk.support_ne_nil p)
              | cons h tl =>
                rw [hp, List.tail_cons] at hxmem
                cases tl with
                | nil => simp at hxmem
                | cons q qs =>
                  rw [List.dropLast_cons_of_ne_nil (by simp)]
                  exact List.mem_cons_of_mem h hxmem
            have hsplit_dl : p.support = p.support.dropLast ++ [p.support.getLast (SimpleGraph.Walk.support_ne_nil p)] :=
              (List.dropLast_append_getLast (SimpleGraph.Walk.support_ne_nil p)).symm
            rw [hsplit_dl, List.nodup_append] at hnd
            exact hnd.2.2 x hx_dl _ (List.mem_singleton_self _) (heq.trans hlast.symm)
          let p1 := p.takeUntil x hx_supp
          let p2 := p.dropUntil x hx_supp
          have hp1_path : p1.IsPath := (tPath _ _).2.takeUntil hx_supp
          have hp2_path : p2.IsPath := (tPath _ _).2.dropUntil hx_supp
          have hp1_eq : p1 = (tPath ⟨a.1, hSV a.2⟩ x).1 := finTree_unique_path T hp1_path (tPath _ _).2
          have hp2_eq : p2 = (tPath x ⟨b.1, hSV b.2⟩).1 := finTree_unique_path T hp2_path (tPath _ _).2
          have hsum_len : p1.length + p2.length = p.length := by
            have hcat := p.take_spec hx_supp
            rw [← SimpleGraph.Walk.length_append, hcat]
          have hp1_pos : 0 < p1.length := by
            by_contra h0
            have h0' : p1.length = 0 := by wr_omega
            exact hne_ax (SimpleGraph.Walk.eq_of_length_eq_zero (p := p1) h0').symm
          have hp2_pos : 0 < p2.length := by
            by_contra h0
            have h0' : p2.length = 0 := by wr_omega
            exact hne_bx (SimpleGraph.Walk.eq_of_length_eq_zero (p := p2) h0')
          have hlen_p : p.length ≤ k + 1 := hlen
          have hr1 := ih a ⟨x.1, hxS⟩ (by rw [← hp1_eq]; wr_omega)
          have hr2 := ih ⟨x.1, hxS⟩ b (by rw [← hp2_eq]; wr_omega)
          exact hr1.trans hr2
  -- Key uniqueness of internal vertices: if `x ∈ V \ S` lies in the interior of `tPath u₁ v₁`
  -- and `tPath u₂ v₂` (for `H_adj`-edges `{u₁, v₁}`, `{u₂, v₂}`), then `{u₁, v₁} = {u₂, v₂}`!
  have hintern_uniq : ∀ {u₁ v₁ u₂ v₂ : (V : Set ℕ)}
      (ha1 : H_adj.Adj u₁.1 v₁.1) (ha2 : H_adj.Adj u₂.1 v₂.1)
      (x : (V : Set ℕ)),
      x ∈ (tPath u₁ v₁).1.support.tail.dropLast →
      x ∈ (tPath u₂ v₂).1.support.tail.dropLast →
      s(u₁, v₁) = s(u₂, v₂) := by
    intro u₁ v₁ u₂ v₂ ha1 ha2 x hx1 hx2
    -- Split `tPath u₁ v₁` and `tPath u₂ v₂` at `x`:
    let p1 := (tPath u₁ v₁).1
    let p2 := (tPath u₂ v₂).1
    have hx1_supp : x ∈ p1.support := List.mem_of_mem_tail (List.mem_of_mem_dropLast hx1)
    have hx2_supp : x ∈ p2.support := List.mem_of_mem_tail (List.mem_of_mem_dropLast hx2)
    have hx_notS : x.1 ∉ S := ha1.2.2.2 x hx1
    have hdegx : finDeg V T.adj x.1 = 2 := hdeg2 x.1 x.2 hx_notS
    -- Helper: given a path `q` from `x` to `s ∈ S` with all non-`s` vertices outside `S`,
    -- the first step neighbor `y` of `x` on `q` determines `s` uniquely!
    have hfirst_det : ∀ {s₁ s₂ : (V : Set ℕ)}
        (q₁ : (T.adj.induce (V : Set ℕ)).Walk x s₁) (q₂ : (T.adj.induce (V : Set ℕ)).Walk x s₂),
        q₁.IsPath → q₂.IsPath →
        s₁.1 ∈ S → s₂.1 ∈ S →
        (∀ z ∈ q₁.support.dropLast, z.1 ∉ S) →
        (∀ z ∈ q₂.support.dropLast, z.1 ∉ S) →
        ∀ (y : (V : Set ℕ)) (hxy : (T.adj.induce (V : Set ℕ)).Adj x y)
          (r₁ : (T.adj.induce (V : Set ℕ)).Walk y s₁) (r₂ : (T.adj.induce (V : Set ℕ)).Walk y s₂),
          q₁ = SimpleGraph.Walk.cons hxy r₁ → q₂ = SimpleGraph.Walk.cons hxy r₂ →
          s₁ = s₂ := by
      intro s₁ s₂ q₁ q₂ hq₁ hq₂ hs₁ hs₂ hno₁ hno₂ y hxy r₁ r₂ h1 h2
      have hstep_uniq : ∀ (prev cur n₁ n₂ : (V : Set ℕ)), cur.1 ∉ S →
          (T.adj.induce (V : Set ℕ)).Adj cur prev →
          (T.adj.induce (V : Set ℕ)).Adj cur n₁ →
          (T.adj.induce (V : Set ℕ)).Adj cur n₂ →
          n₁ ≠ prev → n₂ ≠ prev → n₁ = n₂ := by
        intro prev cur n₁ n₂ hcur hcp hcn1 hcn2 h1p h2p
        by_contra h12
        have h3 : ({prev.1, n₁.1, n₂.1} : Finset ℕ) ⊆ V.filter (fun w => T.adj.Adj cur.1 w) := by
          intro z hz
          simp only [Finset.mem_insert, Finset.mem_singleton] at hz
          rcases hz with rfl | rfl | rfl
          · exact Finset.mem_filter.mpr ⟨prev.2, hcp⟩
          · exact Finset.mem_filter.mpr ⟨n₁.2, hcn1⟩
          · exact Finset.mem_filter.mpr ⟨n₂.2, hcn2⟩
        have hne_pn1 : prev.1 ≠ n₁.1 := fun h => h1p (Subtype.ext h.symm)
        have hne_pn2 : prev.1 ≠ n₂.1 := fun h => h2p (Subtype.ext h.symm)
        have hne_12 : n₁.1 ≠ n₂.1 := fun h => h12 (Subtype.ext h)
        have hcard3 : 3 ≤ finDeg V T.adj cur.1 := by
          calc 3 = ({prev.1, n₁.1, n₂.1} : Finset ℕ).card := by
                rw [Finset.card_insert_of_notMem (by simp [hne_pn1, hne_pn2]),
                  Finset.card_pair hne_12]
            _ ≤ finDeg V T.adj cur.1 := Finset.card_le_card h3
        have := hdeg2 cur.1 cur.2 hcur; wr_omega
      have hwalk_eq : ∀ (n : ℕ) {prev cur : (V : Set ℕ)}
          (w₁ : (T.adj.induce (V : Set ℕ)).Walk cur s₁)
          (w₂ : (T.adj.induce (V : Set ℕ)).Walk cur s₂),
          w₁.length = n →
          w₁.IsPath → w₂.IsPath →
          (T.adj.induce (V : Set ℕ)).Adj cur prev →
          prev ∉ w₁.support → prev ∉ w₂.support →
          (∀ z ∈ w₁.support.dropLast, z.1 ∉ S) →
          (∀ z ∈ w₂.support.dropLast, z.1 ∉ S) → s₁ = s₂ := by
        intro n
        induction n with
        | zero =>
          intro prev cur w₁ w₂ hlen _ _ _ _ _ _ hno2
          cases w₁ with
          | nil =>
            cases w₂ with
            | nil => rfl
            | @cons _ b' _ hb' r₂' =>
              exfalso
              have hcur_dl : s₁ ∈ (SimpleGraph.Walk.cons hb' r₂').support.dropLast := by
                rw [SimpleGraph.Walk.support_cons, List.dropLast_cons_of_ne_nil (SimpleGraph.Walk.support_ne_nil _)]
                exact List.mem_cons_self ..
              exact hno2 s₁ hcur_dl hs₁
          | cons _ _ => simp at hlen
        | succ n ih₁ =>
          intro prev cur w₁ w₂ hlen hw₁ hw₂ hcp hp1 hp2 hno1 hno2
          cases w₁ with
          | nil => simp at hlen
          | @cons _ c₂ _ h12 rest₁ =>
            have hc₁_notS : cur.1 ∉ S := hno1 cur (by
              rw [SimpleGraph.Walk.support_cons, List.dropLast_cons_of_ne_nil (SimpleGraph.Walk.support_ne_nil _)]
              exact List.mem_cons_self ..)
            cases w₂ with
            | nil => exact absurd hs₂ hc₁_notS
            | @cons _ c₂' _ h12' rest₂ =>
              have hc2_ne : c₂ ≠ prev := fun h => hp1 (by
                rw [SimpleGraph.Walk.support_cons, List.mem_cons]
                right; rw [← h]; exact SimpleGraph.Walk.start_mem_support rest₁)
              have hc2'_ne : c₂' ≠ prev := fun h => hp2 (by
                rw [SimpleGraph.Walk.support_cons, List.mem_cons]
                right; rw [← h]; exact SimpleGraph.Walk.start_mem_support rest₂)
              have heq : c₂' = c₂ := (hstep_uniq prev cur c₂ c₂' hc₁_notS hcp h12 h12' hc2_ne hc2'_ne).symm
              subst heq
              have hnd1 := hw₁.support_nodup; rw [SimpleGraph.Walk.support_cons, List.nodup_cons] at hnd1
              have hnd2 := hw₂.support_nodup; rw [SimpleGraph.Walk.support_cons, List.nodup_cons] at hnd2
              exact ih₁ rest₁ rest₂ (by simpa using hlen) hw₁.of_cons hw₂.of_cons h12.symm hnd1.1 hnd2.1
                (fun z hz => hno1 z (by
                  rw [SimpleGraph.Walk.support_cons, List.dropLast_cons_of_ne_nil (SimpleGraph.Walk.support_ne_nil _)]
                  exact List.mem_cons_of_mem _ hz))
                (fun z hz => hno2 z (by
                  rw [SimpleGraph.Walk.support_cons, List.dropLast_cons_of_ne_nil (SimpleGraph.Walk.support_ne_nil _)]
                  exact List.mem_cons_of_mem _ hz))
      have hnd1 := hq₁.support_nodup; rw [h1, SimpleGraph.Walk.support_cons, List.nodup_cons] at hnd1
      have hnd2 := hq₂.support_nodup; rw [h2, SimpleGraph.Walk.support_cons, List.nodup_cons] at hnd2
      exact hwalk_eq r₁.length r₁ r₂ rfl (h1 ▸ hq₁).of_cons (h2 ▸ hq₂).of_cons hxy.symm hnd1.1 hnd2.1
        (fun z hz => hno₁ z (by
          rw [h1, SimpleGraph.Walk.support_cons, List.dropLast_cons_of_ne_nil (SimpleGraph.Walk.support_ne_nil _)]
          exact List.mem_cons_of_mem _ hz))
        (fun z hz => hno₂ z (by
          rw [h2, SimpleGraph.Walk.support_cons, List.dropLast_cons_of_ne_nil (SimpleGraph.Walk.support_ne_nil _)]
          exact List.mem_cons_of_mem _ hz))
    -- Extract the two outgoing paths from `x` for `p1` (to `u₁` and `v₁`) and for `p2` (to `u₂` and `v₂`).
    have hsplit_pair : ∀ {a b : (V : Set ℕ)} (ha : H_adj.Adj a.1 b.1)
        (hx : x ∈ (tPath a b).1.support.tail.dropLast),
        ∃ (y₁ y₂ : (V : Set ℕ)) (h1 : (T.adj.induce (V : Set ℕ)).Adj x y₁)
          (h2 : (T.adj.induce (V : Set ℕ)).Adj x y₂)
          (r₁ : (T.adj.induce (V : Set ℕ)).Walk y₁ a)
          (r₂ : (T.adj.induce (V : Set ℕ)).Walk y₂ b),
          y₁ ≠ y₂ ∧
          (SimpleGraph.Walk.cons h1 r₁).IsPath ∧ (SimpleGraph.Walk.cons h2 r₂).IsPath ∧
          (∀ z ∈ (SimpleGraph.Walk.cons h1 r₁).support.dropLast, z.1 ∉ S) ∧
          (∀ z ∈ (SimpleGraph.Walk.cons h2 r₂).support.dropLast, z.1 ∉ S) := by
      intro a b ha hx
      let p := (tPath a b).1
      have hp := (tPath a b).2
      have hxs : x ∈ p.support := List.mem_of_mem_tail (List.mem_of_mem_dropLast hx)
      let qa := (p.takeUntil x hxs).reverse
      let qb := p.dropUntil x hxs
      have hqa : qa.IsPath := (hp.takeUntil hxs).reverse
      have hqb : qb.IsPath := hp.dropUntil hxs
      have hne_xa : x ≠ a := fun h => hx_notS (h ▸ ha.1)
      have hne_xb : x ≠ b := fun h => hx_notS (h ▸ ha.2.1)
      cases hqa_eq : qa with
      | nil => exact absurd rfl hne_xa
      | @cons _ y₁ _ h1 r₁ =>
        cases hqb_eq : qb with
        | nil => exact absurd rfl hne_xb
        | @cons _ y₂ _ h2 r₂ =>
          have hcat : p = (SimpleGraph.Walk.cons h1 r₁).reverse.append (SimpleGraph.Walk.cons h2 r₂) := by
            have hspec := p.take_spec hxs
            rw [← hspec]
            have hrev : p.takeUntil x hxs = (SimpleGraph.Walk.cons h1 r₁).reverse := by
              rw [← SimpleGraph.Walk.reverse_reverse (p.takeUntil x hxs), ← hqa_eq]
            rw [hrev, ← hqb_eq]
          have hyne : y₁ ≠ y₂ := by
            intro heq; subst heq
            -- Both `y₁ ∈ qa.support.tail` and `y₁ ∈ qb.support.tail` contradict `p.IsPath`!
            have hnd := hp.support_nodup
            have hsp : p.support = (SimpleGraph.Walk.cons h1 r₁).reverse.support ++ r₂.support := by
              rw [hcat, SimpleGraph.Walk.support_append, SimpleGraph.Walk.support_cons, List.tail_cons]
            rw [hsp, List.nodup_append] at hnd
            have h1in : y₁ ∈ (SimpleGraph.Walk.cons h1 r₁).reverse.support := by
              rw [SimpleGraph.Walk.support_reverse, List.mem_reverse, SimpleGraph.Walk.support_cons]
              exact List.mem_cons_of_mem _ (SimpleGraph.Walk.start_mem_support r₁)
            exact hnd.2.2 y₁ h1in y₁ (SimpleGraph.Walk.start_mem_support r₂) rfl
          have hno_dl : ∀ z ∈ p.support.tail.dropLast, z.1 ∉ S := ha.2.2.2
          have hno_qa : ∀ z ∈ (SimpleGraph.Walk.cons h1 r₁).support.dropLast, z.1 ∉ S := by
            intro z hz
            by_cases hzx : z = x
            · exact hzx ▸ hx_notS
            · -- `z` lies in `p.support` and is neither `a` nor `b`!
              have hz_r1 : z ∈ r₁.support.dropLast := by
                rw [SimpleGraph.Walk.support_cons, List.dropLast_cons_of_ne_nil (SimpleGraph.Walk.support_ne_nil _),
                  List.mem_cons] at hz
                exact hz.resolve_left hzx
              have hz_qa : z ∈ (SimpleGraph.Walk.cons h1 r₁).support :=
                SimpleGraph.Walk.support_cons _ _ ▸ List.mem_cons_of_mem _ (List.mem_of_mem_dropLast hz_r1)
              have hz_ne_a : z ≠ a := by
                have hnd := (hqa_eq ▸ hqa).support_nodup
                have hlast : (SimpleGraph.Walk.cons h1 r₁).support.getLast (SimpleGraph.Walk.support_ne_nil _) = a :=
                  SimpleGraph.Walk.getLast_support _
                have hsp' := (List.dropLast_append_getLast (SimpleGraph.Walk.support_ne_nil (SimpleGraph.Walk.cons h1 r₁))).symm
                rw [hsp', List.nodup_append] at hnd
                exact fun heq => hnd.2.2 z hz _ (List.mem_singleton_self _) (heq.trans hlast.symm)
              have hz_p : z ∈ p.support := by
                rw [hcat, SimpleGraph.Walk.support_append, List.mem_append]
                left; rw [SimpleGraph.Walk.support_reverse, List.mem_reverse]; exact hz_qa
              have hz_ne_b : z ≠ b := by
                have hnd := hp.support_nodup
                have hsp : p.support = (SimpleGraph.Walk.cons h1 r₁).reverse.support ++ r₂.support := by
                  rw [hcat, SimpleGraph.Walk.support_append, SimpleGraph.Walk.support_cons, List.tail_cons]
                rw [hsp, List.nodup_append] at hnd
                have hz_rev : z ∈ (SimpleGraph.Walk.cons h1 r₁).reverse.support := by
                  rw [SimpleGraph.Walk.support_reverse, List.mem_reverse]; exact hz_qa
                exact fun heq => hnd.2.2 z hz_rev b (SimpleGraph.Walk.end_mem_support r₂) heq
              -- Since `z ∈ p.support`, `z ≠ a`, `z ≠ b`, `z ∈ p.support.tail.dropLast`!
              have hz_int : z ∈ p.support.tail.dropLast := by
                cases hps : p.support with
                | nil => exact absurd hps (SimpleGraph.Walk.support_ne_nil p)
                | cons h tl =>
                  have hh : h = a := by
                    simpa [hps] using SimpleGraph.Walk.head_support p
                  rw [hps, List.mem_cons] at hz_p
                  have hz_tl : z ∈ tl := hz_p.resolve_left (hh ▸ hz_ne_a)
                  cases tl with
                  | nil => cases hz_tl
                  | cons q' qs' =>
                    have hlast : (q' :: qs').getLast (by simp) = b := by
                      simpa [hps] using SimpleGraph.Walk.getLast_support p
                    have hsplit := (List.dropLast_append_getLast (l := q' :: qs') (by simp)).symm
                    rw [hsplit, List.mem_append, List.mem_singleton] at hz_tl
                    rw [List.tail_cons]
                    exact hz_tl.resolve_right (hlast ▸ hz_ne_b)
              exact hno_dl z hz_int
          have hno_qb : ∀ z ∈ (SimpleGraph.Walk.cons h2 r₂).support.dropLast, z.1 ∉ S := by
            intro z hz
            by_cases hzx : z = x
            · exact hzx ▸ hx_notS
            · have hz_r2 : z ∈ r₂.support.dropLast := by
                rw [SimpleGraph.Walk.support_cons, List.dropLast_cons_of_ne_nil (SimpleGraph.Walk.support_ne_nil _),
                  List.mem_cons] at hz
                exact hz.resolve_left hzx
              have hz_ne_b : z ≠ b := by
                have hnd := (hqb_eq ▸ hqb).support_nodup
                have hlast : (SimpleGraph.Walk.cons h2 r₂).support.getLast (SimpleGraph.Walk.support_ne_nil _) = b :=
                  SimpleGraph.Walk.getLast_support _
                have hsp' := (List.dropLast_append_getLast (SimpleGraph.Walk.support_ne_nil (SimpleGraph.Walk.cons h2 r₂))).symm
                rw [hsp', List.nodup_append] at hnd
                exact fun heq => hnd.2.2 z hz _ (List.mem_singleton_self _) (heq.trans hlast.symm)
              have hz_p : z ∈ p.support := by
                rw [hcat, SimpleGraph.Walk.support_append, SimpleGraph.Walk.support_cons,
                  List.tail_cons, List.mem_append]
                exact Or.inr (List.mem_of_mem_dropLast hz_r2)
              have hz_ne_a : z ≠ a := by
                have hnd := hp.support_nodup
                have hsp : p.support = (SimpleGraph.Walk.cons h1 r₁).reverse.support ++ r₂.support := by
                  rw [hcat, SimpleGraph.Walk.support_append, SimpleGraph.Walk.support_cons, List.tail_cons]
                rw [hsp, List.nodup_append] at hnd
                have ha_rev : a ∈ (SimpleGraph.Walk.cons h1 r₁).reverse.support := by
                  rw [SimpleGraph.Walk.support_reverse, List.mem_reverse]
                  exact SimpleGraph.Walk.end_mem_support _
                exact fun heq => hnd.2.2 a ha_rev z (List.mem_of_mem_dropLast hz_r2) heq.symm
              have hz_int : z ∈ p.support.tail.dropLast := by
                cases hps : p.support with
                | nil => exact absurd hps (SimpleGraph.Walk.support_ne_nil p)
                | cons h tl =>
                  have hh : h = a := by
                    simpa [hps] using SimpleGraph.Walk.head_support p
                  rw [hps, List.mem_cons] at hz_p
                  have hz_tl : z ∈ tl := hz_p.resolve_left (hh ▸ hz_ne_a)
                  cases tl with
                  | nil => cases hz_tl
                  | cons q' qs' =>
                    have hlast : (q' :: qs').getLast (by simp) = b := by
                      simpa [hps] using SimpleGraph.Walk.getLast_support p
                    have hsplit := (List.dropLast_append_getLast (l := q' :: qs') (by simp)).symm
                    rw [hsplit, List.mem_append, List.mem_singleton] at hz_tl
                    rw [List.tail_cons]
                    exact hz_tl.resolve_right (hlast ▸ hz_ne_b)
              exact hno_dl z hz_int
          exact ⟨y₁, y₂, h1, h2, r₁, r₂, hyne, hqa_eq ▸ hqa, hqb_eq ▸ hqb, hno_qa, hno_qb⟩
    obtain ⟨y₁, y₂, hy1, hy2, r₁, r₂, hyne12, hp1a, hp1b, hno1a, hno1b⟩ := hsplit_pair ha1 hx1
    obtain ⟨z₁, z₂, hz1, hz2, s₁, s₂, hzne12, hp2a, hp2b, hno2a, hno2b⟩ := hsplit_pair ha2 hx2
    -- Since `finDeg V T.adj x.1 = 2`, `{y₁, y₂}` are ALL neighbors of `x`, so `{z₁, z₂} = {y₁, y₂}`!
    have hmem_pair : ∀ (z : (V : Set ℕ)), (T.adj.induce (V : Set ℕ)).Adj x z → z = y₁ ∨ z = y₂ := by
      intro z hz
      by_contra hneither
      push Not at hneither
      have hsub : ({y₁.1, y₂.1, z.1} : Finset ℕ) ⊆ V.filter (fun w => T.adj.Adj x.1 w) := by
        intro w hw
        simp only [Finset.mem_insert, Finset.mem_singleton] at hw
        rcases hw with rfl | rfl | rfl
        · exact Finset.mem_filter.mpr ⟨y₁.2, hy1⟩
        · exact Finset.mem_filter.mpr ⟨y₂.2, hy2⟩
        · exact Finset.mem_filter.mpr ⟨z.2, hz⟩
      have hne1 : y₁.1 ≠ y₂.1 := fun h => hyne12 (Subtype.ext h)
      have hne2 : y₁.1 ≠ z.1 := fun h => hneither.1 (Subtype.ext h.symm)
      have hne3 : y₂.1 ≠ z.1 := fun h => hneither.2 (Subtype.ext h.symm)
      have h3 : 3 ≤ finDeg V T.adj x.1 := by
        calc 3 = ({y₁.1, y₂.1, z.1} : Finset ℕ).card := by
              rw [Finset.card_insert_of_notMem (by simp [hne1, hne2]), Finset.card_pair hne3]
          _ ≤ finDeg V T.adj x.1 := Finset.card_le_card hsub
      wr_omega
    rcases hmem_pair z₁ hz1 with rfl | rfl
    · have hz2_eq : z₂ = y₂ := (hmem_pair z₂ hz2).resolve_left hzne12.symm
      subst hz2_eq
      have hu : u₁ = u₂ := hfirst_det _ _ hp1a hp2a ha1.1 ha2.1 hno1a hno2a z₁ hy1 r₁ s₁ rfl rfl
      have hv : v₁ = v₂ := hfirst_det _ _ hp1b hp2b ha1.2.1 ha2.2.1 hno1b hno2b z₂ hy2 r₂ s₂ rfl rfl
      rw [hu, hv]
    · have hz2_eq : z₂ = y₁ := (hmem_pair z₂ hz2).resolve_right hzne12.symm
      subst hz2_eq
      have hu : u₁ = v₂ := hfirst_det _ _ hp1a hp2b ha1.1 ha2.2.1 hno1a hno2b z₂ hy1 r₁ s₂ rfl rfl
      have hv : v₁ = u₂ := hfirst_det _ _ hp1b hp2a ha1.2.1 ha2.1 hno1b hno2a z₁ hy2 r₂ s₁ rfl rfl
      rw [hu, hv, Sym2.eq_swap]
  have hH_acyc : (H_adj.induce (S : Set ℕ)).IsAcyclic := by
    intro v0 cyc hcyc
    cases cyc with
    | nil => exact absurd hcyc.three_le_length (by simp)
    | @cons _ w0 _ hvw rest =>
      have hnot_rest : s(v0, w0) ∉ rest.edges := by
        have hnd := hcyc.edges_nodup
        rw [SimpleGraph.Walk.edges_cons, List.nodup_cons] at hnd
        exact hnd.1
      -- Build a walk `W` in `T[V]` from `⟨w0.1, hSV w0.2⟩` to `⟨v0.1, hSV v0.2⟩` concatenating
      -- `tPath a b` along all edges of `rest`.
      have hlift : ∀ {a b : (S : Set ℕ)} (q : (H_adj.induce (S : Set ℕ)).Walk a b),
          s(v0, w0) ∉ q.edges →
          ∃ W : (T.adj.induce (V : Set ℕ)).Walk ⟨a.1, hSV a.2⟩ ⟨b.1, hSV b.2⟩,
            ∀ e ∈ W.edges, ∃ (x y : (S : Set ℕ)), H_adj.Adj x.1 y.1 ∧ s(x, y) ≠ s(v0, w0) ∧
              e ∈ (tPath ⟨x.1, hSV x.2⟩ ⟨y.1, hSV y.2⟩).1.edges := by
        intro a b q
        induction q with
        | nil => intro _; exact ⟨SimpleGraph.Walk.nil, fun _ h => by simp at h⟩
        | @cons a₁ a₂ _ ha rest' ihr =>
          intro hnot
          rw [SimpleGraph.Walk.edges_cons, List.mem_cons] at hnot
          push Not at hnot
          obtain ⟨W', hW'⟩ := ihr hnot.2
          refine ⟨(tPath ⟨a₁.1, hSV a₁.2⟩ ⟨a₂.1, hSV a₂.2⟩).1.append W', fun e he => ?_⟩
          rw [SimpleGraph.Walk.edges_append, List.mem_append] at he
          rcases he with h1 | h2
          · exact ⟨a₁, a₂, ha, hnot.1.symm, h1⟩
          · exact hW' e h2
      obtain ⟨W, hW⟩ := hlift rest hnot_rest
      have hpath_eq : W.toPath.1 = (tPath ⟨v0.1, hSV v0.2⟩ ⟨w0.1, hSV w0.2⟩).1.reverse :=
        finTree_unique_path T W.toPath.2 (tPath _ _).2.reverse
      -- `tPath v0 w0` has length ≥ 1 (since `v0 ≠ w0`), so it has some edge `e0`.
      have hne_vw : (⟨v0.1, hSV v0.2⟩ : (V : Set ℕ)) ≠ ⟨w0.1, hSV w0.2⟩ :=
        fun h => hvw.2.2.1 (congrArg (fun z : (V : Set ℕ) => z.1) h)
      have hcons_of_ne : ∀ {a b : (V : Set ℕ)} (q : (T.adj.induce (V : Set ℕ)).Walk a b), a ≠ b →
          ∃ u1, ∃ hstep : (T.adj.induce (V : Set ℕ)).Adj a u1,
            ∃ r0 : (T.adj.induce (V : Set ℕ)).Walk u1 b, q = SimpleGraph.Walk.cons hstep r0 := by
        intro a b q hne
        cases q with
        | nil => exact absurd rfl hne
        | cons hstep r0 => exact ⟨_, hstep, r0, rfl⟩
      obtain ⟨u1, hv0u1, r0, hp0⟩ := hcons_of_ne (tPath ⟨v0.1, hSV v0.2⟩ ⟨w0.1, hSV w0.2⟩).1 hne_vw
      · have he0_mem : s(⟨v0.1, hSV v0.2⟩, u1) ∈ W.toPath.1.edges := by
          rw [hpath_eq, hp0, SimpleGraph.Walk.edges_reverse, List.mem_reverse,
            SimpleGraph.Walk.edges_cons]
          exact List.mem_cons_self ..
        have he0_W : s(⟨v0.1, hSV v0.2⟩, u1) ∈ W.edges :=
          SimpleGraph.Walk.edges_toPath_subset_edges W he0_mem
        obtain ⟨x, y, hxy, hne_xy, he0_xy⟩ := hW _ he0_W
        -- Two cases: `u1.1 ∈ S` (so `r0 = nil` and `u1 = w0`) or `u1.1 ∉ S` (so `u1` is an internal
        -- vertex of BOTH `tPath v0 w0` and `tPath x y`!).
        by_cases hu1S : u1.1 ∈ S
        · -- `u1` must be `w0` (otherwise `u1 ∈ (tPath v0 w0).support.tail.dropLast`, contradicting `hvw`).
          have hu1_eq : u1 = ⟨w0.1, hSV w0.2⟩ := by
            cases r0 with
            | nil => rfl
            | cons _ r0' =>
              exfalso
              have hmem_int : u1 ∈ (tPath ⟨v0.1, hSV v0.2⟩ ⟨w0.1, hSV w0.2⟩).1.support.tail.dropLast := by
                rw [hp0, SimpleGraph.Walk.support_cons, List.tail_cons, SimpleGraph.Walk.support_cons,
                  List.dropLast_cons_of_ne_nil (SimpleGraph.Walk.support_ne_nil _)]
                exact List.mem_cons_self ..
              exact hvw.2.2.2 u1 hmem_int hu1S
          subst hu1_eq
          -- Now `s(v0, w0)` is an edge of `tPath x y`, so both `v0` and `w0` lie in `(tPath x y).support`!
          -- Since both lie in `S` and `(tPath x y)` has NO internal vertices in `S`, `{v0, w0} = {x, y}`!
          have hv0_in := (tPath ⟨x.1, hSV x.2⟩ ⟨y.1, hSV y.2⟩).1.fst_mem_support_of_mem_edges he0_xy
          have hw0_in := (tPath ⟨x.1, hSV x.2⟩ ⟨y.1, hSV y.2⟩).1.snd_mem_support_of_mem_edges he0_xy
          have hmem_end : ∀ z : (S : Set ℕ),
              (⟨z.1, hSV z.2⟩ : (V : Set ℕ)) ∈ (tPath ⟨x.1, hSV x.2⟩ ⟨y.1, hSV y.2⟩).1.support →
              z = x ∨ z = y := by
            intro z hz
            by_contra hne
            push Not at hne
            have hz_int : (⟨z.1, hSV z.2⟩ : (V : Set ℕ)) ∈
                (tPath ⟨x.1, hSV x.2⟩ ⟨y.1, hSV y.2⟩).1.support.tail.dropLast := by
              let pxy := (tPath ⟨x.1, hSV x.2⟩ ⟨y.1, hSV y.2⟩).1
              cases hps : pxy.support with
              | nil => exact absurd hps (SimpleGraph.Walk.support_ne_nil pxy)
              | cons h tl =>
                have hh : h = ⟨x.1, hSV x.2⟩ := by
                  simpa [hps] using SimpleGraph.Walk.head_support pxy
                rw [hps, List.mem_cons] at hz
                have hz_tl : (⟨z.1, hSV z.2⟩ : (V : Set ℕ)) ∈ tl :=
                  hz.resolve_left (fun h => hne.1 (Subtype.ext (congrArg (fun q : (V : Set ℕ) => q.1) (h.trans hh))))
                cases tl with
                | nil => cases hz_tl
                | cons q' qs' =>
                  have hlast : (q' :: qs').getLast (by simp) = ⟨y.1, hSV y.2⟩ := by
                    simpa [hps] using SimpleGraph.Walk.getLast_support pxy
                  have hsplit := (List.dropLast_append_getLast (l := q' :: qs') (by simp)).symm
                  rw [hsplit, List.mem_append, List.mem_singleton] at hz_tl
                  rw [List.tail_cons]
                  exact hz_tl.resolve_right (fun h => hne.2 (Subtype.ext (congrArg (fun q : (V : Set ℕ) => q.1) (h.trans hlast))))
            exact hxy.2.2.2 _ hz_int z.2
          rcases hmem_end v0 hv0_in with rfl | rfl <;> rcases hmem_end w0 hw0_in with rfl | rfl
          · exact hvw.2.2.1 rfl
          · exact hne_xy rfl
          · exact hne_xy Sym2.eq_swap
          · exact hvw.2.2.1 rfl
        · -- `u1.1 ∉ S`: `u1` is an internal vertex of BOTH `tPath v0 w0` and `tPath x y`!
          have hu1_int1 : u1 ∈ (tPath ⟨v0.1, hSV v0.2⟩ ⟨w0.1, hSV w0.2⟩).1.support.tail.dropLast := by
            cases r0 with
            | nil => exact absurd w0.2 hu1S
            | cons _ _ =>
              rw [hp0, SimpleGraph.Walk.support_cons, List.tail_cons, SimpleGraph.Walk.support_cons,
                List.dropLast_cons_of_ne_nil (SimpleGraph.Walk.support_ne_nil _)]
              exact List.mem_cons_self ..
          have hu1_in2 : u1 ∈ (tPath ⟨x.1, hSV x.2⟩ ⟨y.1, hSV y.2⟩).1.support :=
            (tPath ⟨x.1, hSV x.2⟩ ⟨y.1, hSV y.2⟩).1.snd_mem_support_of_mem_edges he0_xy
          have hu1_int2 : u1 ∈ (tPath ⟨x.1, hSV x.2⟩ ⟨y.1, hSV y.2⟩).1.support.tail.dropLast := by
            let pxy := (tPath ⟨x.1, hSV x.2⟩ ⟨y.1, hSV y.2⟩).1
            cases hps : pxy.support with
            | nil => exact absurd hps (SimpleGraph.Walk.support_ne_nil pxy)
            | cons h tl =>
              have hh : h = ⟨x.1, hSV x.2⟩ := by
                simpa [hps] using SimpleGraph.Walk.head_support pxy
              rw [hps, List.mem_cons] at hu1_in2
              have hz_tl : u1 ∈ tl :=
                hu1_in2.resolve_left (fun h => hu1S (by rw [h, hh]; exact x.2))
              cases tl with
              | nil => cases hz_tl
              | cons q' qs' =>
                have hlast : (q' :: qs').getLast (by simp) = ⟨y.1, hSV y.2⟩ := by
                  simpa [hps] using SimpleGraph.Walk.getLast_support pxy
                have hsplit := (List.dropLast_append_getLast (l := q' :: qs') (by simp)).symm
                rw [hsplit, List.mem_append, List.mem_singleton] at hz_tl
                rw [List.tail_cons]
                exact hz_tl.resolve_right (fun h => hu1S (by rw [h, hlast]; exact y.2))
          have hsame := hintern_uniq (u₁ := ⟨v0.1, hSV v0.2⟩) (v₁ := ⟨w0.1, hSV w0.2⟩)
            (u₂ := ⟨x.1, hSV x.2⟩) (v₂ := ⟨y.1, hSV y.2⟩) hvw hxy u1 hu1_int1 hu1_int2
          apply hne_xy
          rw [Sym2.eq_iff] at hsame ⊢
          rcases hsame with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · exact Or.inl ⟨Subtype.ext (congrArg Subtype.val h1).symm, Subtype.ext (congrArg Subtype.val h2).symm⟩
          · exact Or.inr ⟨Subtype.ext (congrArg Subtype.val h2).symm, Subtype.ext (congrArg Subtype.val h1).symm⟩
  -- Build `FinTree S` to get `(finEdgePairs S H_adj).card < S.card`!
  let HT : FinTree S := ⟨H_adj, fun _ _ h => ⟨h.1, h.2.1⟩, hH_conn, hH_acyc⟩
  have hedge_lt : (finEdgePairs S H_adj).card < S.card := by
    have := finTree_edge_card HT; dsimp only [HT] at this; wr_omega
  -- Lift `tPath` from `T.adj.induce V` to `T.adj` via `Subtype.val`.
  let embV : T.adj.induce (V : Set ℕ) →g T.adj := ⟨Subtype.val, fun h => h⟩
  let P : ∀ u v, u < v → H_adj.Adj u v → T.adj.Walk u v := fun u v _ ha =>
    (tPath ⟨u, hSV ha.1⟩ ⟨v, hSV ha.2.1⟩).1.map embV
  refine ⟨H_adj, fun _ _ h => ⟨h.1, h.2.1⟩, hH_conn, hedge_lt, P, ?_, ?_, ?_, ?_⟩
  · intro u v _ ha
    exact (tPath ⟨u, hSV ha.1⟩ ⟨v, hSV ha.2.1⟩).2.map Subtype.val_injective
  · intro u v _ ha x hx
    simp only [P, SimpleGraph.Walk.support_map, List.mem_map] at hx
    obtain ⟨y, _, rfl⟩ := hx; exact y.2
  · intro u v hlt ha s hs hmem
    have hmap_int : (P u v hlt ha).support.tail.dropLast =
        ((tPath ⟨u, hSV ha.1⟩ ⟨v, hSV ha.2.1⟩).1.support.tail.dropLast).map Subtype.val := by
      simp only [P, embV, SimpleGraph.Walk.support_map, List.map_tail, List.map_dropLast]; rfl
    rw [hmap_int, List.mem_map] at hmem
    obtain ⟨y, hy, rfl⟩ := hmem
    exact ha.2.2.2 y hy hs
  · intro u₁ v₁ h1 ha1 u₂ v₂ h2 ha2 hne x hx1 hx2
    have hmap_int : ∀ u v hlt (ha : H_adj.Adj u v), (P u v hlt ha).support.tail.dropLast =
        ((tPath ⟨u, hSV ha.1⟩ ⟨v, hSV ha.2.1⟩).1.support.tail.dropLast).map Subtype.val := by
      intro u v hlt ha
      simp only [P, embV, SimpleGraph.Walk.support_map, List.map_tail, List.map_dropLast]; rfl
    rw [hmap_int u₁ v₁ h1 ha1, List.mem_map] at hx1
    rw [hmap_int u₂ v₂ h2 ha2, List.mem_map] at hx2
    obtain ⟨y₁, hy₁, rfl⟩ := hx1
    obtain ⟨y₂, hy₂, heq⟩ := hx2
    have hy12 : y₁ = y₂ := Subtype.ext heq.symm
    subst hy12
    have hsame := hintern_uniq ha1 ha2 y₁ hy₁ hy₂
    rw [Sym2.eq_iff] at hsame
    rcases hsame with ⟨ha, hb⟩ | ⟨ha, hb⟩
    · exact hne (Prod.ext (congrArg Subtype.val ha) (congrArg Subtype.val hb))
    · have h1' : u₁ = v₂ := congrArg Subtype.val ha
      have h2' : v₁ = u₂ := congrArg Subtype.val hb
      wr_omega

/-! ## Rooted graph of an induced subgraph and the Row ↔ RootedTopoMinor bridge -/

@[expose] public section

/-- The `RootedGraph` of the induced subgraph `F[U]` with roots `X ⊆ U` and identity labels. -/
def rootedGraphOfInduced (F : Graph) (hF : F.IsValid) (U X : Finset ℕ)
    (hU : U ⊆ Finset.range F.n) (hXU : X ⊆ U) : RootedGraph where
  graph := (FinSimpleGraph.ofGraph F hF).induce U
  roots := X
  roots_sub _ hv := Finset.mem_inter.mpr ⟨hU (hXU hv), hXU hv⟩
  label := id
  label_inj _ _ _ _ h := h

end

/-- **Minor-row to rooted-topological-minor conversion (the apex-or-folio step of Lemma 14.1):**
Given a row `R : Row X` of detail `≤ d` with a model `M : RowModel F R` inside `U ⊆ V(F)` (`X ⊆ U`),
there exists a rooted graph `H` (`H.roots = X`, `H.label = id`) satisfying
`H.graph.edgePairs.card + H.graph.isolatedVerts.card ≤ folioApexD0 X.card d` such that:
1. `H` admits a witness `M_tm : RootedTopoMinor H (rootedGraphOfInduced F hF U X hU hXU)`, and
2. ANY `M' : RootedTopoMinor H G'` into ANY rooted graph `G'` with `G'.roots = X`, `G'.label = id`,
   `G'.graph.verts ⊆ U'` (`U' ⊆ Finset.range F.n`), and `G'.graph.adj ≤ F.adj` yields a
   `RowModel F R` whose branches stay inside `U'`. -/
public theorem rowModel_to_rootedTopoMinor {F : Graph} (hF : F.IsValid)
    {U X : Finset ℕ} (hU : U ⊆ Finset.range F.n) (hXU : X ⊆ U)
    {d : ℕ} {R : Row X} (hd : R.detail ≤ d)
    (M : RowModel F R) (hMU : ∀ u, M.branch u ⊆ U) :
    ∃ H : RootedGraph,
      H.roots = X ∧
      H.label = id ∧
      H.graph.edgePairs.card + H.graph.isolatedVerts.card ≤ folioApexD0 X.card d ∧
      Nonempty (RootedTopoMinor H (rootedGraphOfInduced F hF U X hU hXU)) ∧
      ∀ (G' : RootedGraph) (U' : Finset ℕ),
        U' ⊆ Finset.range F.n →
        G'.roots = X →
        G'.label = id →
        G'.graph.verts ⊆ U' →
        G'.graph.adj ≤ F.adj →
        Nonempty (RootedTopoMinor H G') →
        R.HasModelOn F U' := by
  classical
  -- Step 1: For each oriented edge `u < w` of `R.graph`, choose one joining edge `(a, b)` in `F`.
  have hpick_join : ∀ (u w : Fin R.n), u.1 < w.1 → R.graph.Adj u w →
      ∃ p : ℕ × ℕ, p.1 ∈ M.branch u ∧ p.2 ∈ M.branch w ∧ F.adj.Adj p.1 p.2 := by
    intro u w _ hadj
    obtain ⟨a, ha, b, hb, hab⟩ := M.exists_adj_join hadj
    exact ⟨(a, b), ha, hb, hab⟩
  let joinEnd (u w : Fin R.n) (hlt : u.1 < w.1) (hadj : R.graph.Adj u w) : ℕ × ℕ :=
    Classical.choose (hpick_join u w hlt hadj)
  have hjoinEnd : ∀ u w hlt hadj,
      (joinEnd u w hlt hadj).1 ∈ M.branch u ∧
      (joinEnd u w hlt hadj).2 ∈ M.branch w ∧
      F.adj.Adj (joinEnd u w hlt hadj).1 (joinEnd u w hlt hadj).2 :=
    fun u w hlt hadj => Classical.choose_spec (hpick_join u w hlt hadj)
  -- Oriented edge set of `R`:
  let REdges : Finset (Fin R.n × Fin R.n) :=
    Finset.univ.filter fun p => p.1.1 < p.2.1 ∧ R.graph.Adj p.1 p.2
  -- For each `u : Fin R.n`, anchor vertices `K u ⊆ M.branch u`:
  -- `R.label u` plus endpoints of `joinEnd` incident to `u`, plus one fallback vertex if empty.
  let joinVertsOf (u : Fin R.n) : Finset ℕ :=
    (REdges.filter fun p => p.1 = u).biUnion (fun p =>
      if h : p.1.1 < p.2.1 ∧ R.graph.Adj p.1 p.2 then {(joinEnd p.1 p.2 h.1 h.2).1} else ∅) ∪
    (REdges.filter fun p => p.2 = u).biUnion (fun p =>
      if h : p.1.1 < p.2.1 ∧ R.graph.Adj p.1 p.2 then {(joinEnd p.1 p.2 h.1 h.2).2} else ∅)
  let baseK (u : Fin R.n) : Finset ℕ := R.label u ∪ joinVertsOf u
  let K (u : Fin R.n) : Finset ℕ :=
    if (baseK u).Nonempty then baseK u else {(M.branch_nonempty u).choose}
  have hK_ne : ∀ u, (K u).Nonempty := by
    intro u; dsimp only [K]; split_ifs with h
    · exact h
    · exact Finset.singleton_nonempty _
  have hK_sub : ∀ u, K u ⊆ M.branch u := by
    intro u x hx
    dsimp only [K] at hx
    split_ifs at hx with hne
    · rcases Finset.mem_union.mp hx with hxL | hxJ
      · have : x ∈ M.branch u ∩ X := by rw [M.branch_inter_names u]; exact hxL
        exact (Finset.mem_inter.mp this).1
      · rcases Finset.mem_union.mp hxJ with hx1 | hx2
        · rcases Finset.mem_biUnion.mp hx1 with ⟨p, hp, hxp⟩
          simp only [Finset.mem_filter, REdges, Finset.mem_univ, true_and] at hp
          rw [dite_eq_left_of_eq_true (eq_true hp.1), Finset.mem_singleton] at hxp
          subst hxp; exact hp.2 ▸ (hjoinEnd p.1 p.2 hp.1.1 hp.1.2).1
        · rcases Finset.mem_biUnion.mp hx2 with ⟨p, hp, hxp⟩
          simp only [Finset.mem_filter, REdges, Finset.mem_univ, true_and] at hp
          rw [dite_eq_left_of_eq_true (eq_true hp.1), Finset.mem_singleton] at hxp
          subst hxp; exact hp.2 ▸ (hjoinEnd p.1 p.2 hp.1.1 hp.1.2).2.1
    · rw [Finset.mem_singleton] at hx; subst hx; exact (M.branch_nonempty u).choose_spec
  have hlabel_sub_K : ∀ u, R.label u ⊆ K u := by
    intro u x hx
    have hne : (baseK u).Nonempty := ⟨x, Finset.mem_union_left _ hx⟩
    simp only [K, hne, ↓reduceIte, baseK]
    exact Finset.mem_union_left _ hx
  have hjoin1_mem_K : ∀ u w hlt hadj, (joinEnd u w hlt hadj).1 ∈ K u := by
    intro u w hlt hadj
    have hmem : (joinEnd u w hlt hadj).1 ∈ joinVertsOf u := by
      refine Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨(u, w), ?_, ?_⟩)
      · simp [REdges, hadj]; exact hlt
      · simp [hlt, hadj]
    have hne : (baseK u).Nonempty := ⟨_, Finset.mem_union_right _ hmem⟩
    simp only [K, hne, ↓reduceIte, baseK]
    exact Finset.mem_union_right _ hmem
  have hjoin2_mem_K : ∀ u w hlt hadj, (joinEnd u w hlt hadj).2 ∈ K w := by
    intro u w hlt hadj
    have hmem : (joinEnd u w hlt hadj).2 ∈ joinVertsOf w := by
      refine Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨(u, w), ?_, ?_⟩)
      · simp [REdges, hadj]; exact hlt
      · simp [hlt, hadj]
    have hne : (baseK w).Nonempty := ⟨_, Finset.mem_union_right _ hmem⟩
    simp only [K, hne, ↓reduceIte, baseK]
    exact Finset.mem_union_right _ hmem
  -- Cardinality bound on `K u`:
  have hK_card : ∀ u, (K u).card ≤ (R.label u).card + R.n + 1 := by
    intro u
    have hJV : (joinVertsOf u).card ≤ R.n := by
      have hsub : joinVertsOf u ⊆
          (Finset.univ.filter fun w : Fin R.n => u.1 < w.1 ∧ R.graph.Adj u w).image
            (fun w => if h : u.1 < w.1 ∧ R.graph.Adj u w then (joinEnd u w h.1 h.2).1 else 0) ∪
          (Finset.univ.filter fun w : Fin R.n => w.1 < u.1 ∧ R.graph.Adj w u).image
            (fun w => if h : w.1 < u.1 ∧ R.graph.Adj w u then (joinEnd w u h.1 h.2).2 else 0) := by
        intro x hx
        rcases Finset.mem_union.mp hx with hx1 | hx2
        · rcases Finset.mem_biUnion.mp hx1 with ⟨p, hp, hxp⟩
          simp only [Finset.mem_filter, REdges, Finset.mem_univ, true_and] at hp
          rw [dite_eq_left_of_eq_true (eq_true hp.1), Finset.mem_singleton] at hxp
          subst hxp; rcases hp with ⟨hp1, rfl⟩
          refine Finset.mem_union_left _ (Finset.mem_image.mpr ⟨p.2, ?_, ?_⟩)
          · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp1⟩
          · rw [dite_eq_left_of_eq_true (eq_true hp1)]
        · rcases Finset.mem_biUnion.mp hx2 with ⟨p, hp, hxp⟩
          simp only [Finset.mem_filter, REdges, Finset.mem_univ, true_and] at hp
          rw [dite_eq_left_of_eq_true (eq_true hp.1), Finset.mem_singleton] at hxp
          subst hxp; rcases hp with ⟨hp1, rfl⟩
          refine Finset.mem_union_right _ (Finset.mem_image.mpr ⟨p.1, ?_, ?_⟩)
          · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp1⟩
          · rw [dite_eq_left_of_eq_true (eq_true hp1)]
      have hdisj : Disjoint (Finset.univ.filter fun w : Fin R.n => u.1 < w.1 ∧ R.graph.Adj u w)
          (Finset.univ.filter fun w : Fin R.n => w.1 < u.1 ∧ R.graph.Adj w u) := by
        rw [Finset.disjoint_left]; intro w h1 h2
        simp only [Finset.mem_filter] at h1 h2; wr_omega
      calc (joinVertsOf u).card
          ≤ ((Finset.univ.filter fun w : Fin R.n => u.1 < w.1 ∧ R.graph.Adj u w).image _ ∪
             (Finset.univ.filter fun w : Fin R.n => w.1 < u.1 ∧ R.graph.Adj w u).image _).card :=
            Finset.card_le_card hsub
        _ ≤ ((Finset.univ.filter fun w : Fin R.n => u.1 < w.1 ∧ R.graph.Adj u w).image _).card +
            ((Finset.univ.filter fun w : Fin R.n => w.1 < u.1 ∧ R.graph.Adj w u).image _).card :=
            Finset.card_union_le _ _
        _ ≤ (Finset.univ.filter fun w : Fin R.n => u.1 < w.1 ∧ R.graph.Adj u w).card +
            (Finset.univ.filter fun w : Fin R.n => w.1 < u.1 ∧ R.graph.Adj w u).card :=
            Nat.add_le_add Finset.card_image_le Finset.card_image_le
        _ = ((Finset.univ.filter fun w : Fin R.n => u.1 < w.1 ∧ R.graph.Adj u w) ∪
             (Finset.univ.filter fun w : Fin R.n => w.1 < u.1 ∧ R.graph.Adj w u)).card :=
            (Finset.card_union_of_disjoint hdisj).symm
        _ ≤ (Finset.univ : Finset (Fin R.n)).card := Finset.card_le_card (Finset.subset_univ _)
        _ = R.n := by simp
    dsimp only [K]; split_ifs
    · calc (baseK u).card ≤ (R.label u).card + (joinVertsOf u).card := Finset.card_union_le _ _
        _ ≤ (R.label u).card + R.n + 1 := by wr_omega
    · simp
  -- Step 2: For each `u : Fin R.n`, extract a pruned tree `T u` on `V u ⊆ M.branch u` spanning `K u`,
  -- set `S u = K u ∪ {forks of T u}`, and suppress degree-2 vertices to get `(Hu u, Pu u)`.
  have htree_u : ∀ u : Fin R.n,
      ∃ (Vu Su : Finset ℕ) (Tu : FinTree Vu) (Hu : SimpleGraph ℕ),
        K u ⊆ Su ∧ Su ⊆ Vu ∧ Vu ⊆ M.branch u ∧
        Tu.adj ≤ F.adj ∧
        Su.card ≤ 3 * (K u).card ∧
        (∀ x y, Hu.Adj x y → x ∈ Su ∧ y ∈ Su) ∧
        (Hu.induce (Su : Set ℕ)).Connected ∧
        (finEdgePairs Su Hu).card < Su.card ∧
        ∃ (Pu : ∀ x y, x < y → Hu.Adj x y → Tu.adj.Walk x y),
          (∀ x y hlt ha, (Pu x y hlt ha).IsPath) ∧
          (∀ x y hlt ha, ∀ z ∈ (Pu x y hlt ha).support, z ∈ Vu) ∧
          (∀ x y hlt ha, ∀ s ∈ Su, s ∉ (Pu x y hlt ha).support.tail.dropLast) ∧
          (∀ x₁ y₁ h1 ha1 x₂ y₂ h2 ha2, (x₁, y₁) ≠ (x₂, y₂) → ∀ z,
            z ∈ (Pu x₁ y₁ h1 ha1).support.tail.dropLast →
            z ∉ (Pu x₂ y₂ h2 ha2).support.tail.dropLast) := by
    intro u
    obtain ⟨T0, hT0_le⟩ := exists_spanning_finTree F.adj (M.branch_connected u)
    obtain ⟨Vu, Tu, hKVu, hVuB, hTu_le, hpruned⟩ :=
      exists_pruned_finTree T0 (hK_sub u) (hK_ne u)
    let Su := K u ∪ Vu.filter (fun x => 3 ≤ finDeg Vu Tu.adj x)
    have hKSu : K u ⊆ Su := Finset.subset_union_left
    have hSuVu : Su ⊆ Vu := Finset.union_subset hKVu (Finset.filter_subset _ _)
    have hSu_card : Su.card ≤ 3 * (K u).card := by
      have hfork := finTree_forks_le Tu hKVu hpruned
      have hcu := Finset.card_union_le (K u) (Vu.filter fun x => 3 ≤ finDeg Vu Tu.adj x)
      change (K u ∪ Vu.filter fun x => 3 ≤ finDeg Vu Tu.adj x).card ≤ 3 * (K u).card
      wr_omega
    have hdeg2 : ∀ x ∈ Vu, x ∉ Su → finDeg Vu Tu.adj x = 2 := by
      intro x hxV hxS
      have hxK : x ∉ K u := fun h => hxS (Finset.mem_union_left _ h)
      have hge2 := hpruned x hxV hxK
      have hlt3 : ¬ (3 ≤ finDeg Vu Tu.adj x) := fun h =>
        hxS (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hxV, h⟩))
      wr_omega
    obtain ⟨Hu, hHu_sub, hHu_conn, hHu_ecard, Pu, hPu_path, hPu_verts, hPu_int, hPu_disj⟩ :=
      finTree_suppress Tu hSuVu ((hK_ne u).mono hKSu) hdeg2
    exact ⟨Vu, Su, Tu, Hu, hKSu, hSuVu, hVuB, hTu_le.trans hT0_le, hSu_card,
      hHu_sub, hHu_conn, hHu_ecard, Pu, hPu_path, hPu_verts, hPu_int, hPu_disj⟩
  choose Vu Su Tu Hu hKSu hSuVu hVuB hTu_le hSu_card hHu_sub hHu_conn hHu_ecard
    Pu hPu_path hPu_verts hPu_int hPu_disj using htree_u
  -- Pairwise disjointness of `Su u` across `u` (and `Vu u`):
  have hSu_sub_B : ∀ u, Su u ⊆ M.branch u := fun u => (hSuVu u).trans (hVuB u)
  have hSu_disj : ∀ u w, u ≠ w → Disjoint (Su u) (Su w) := fun u w huw =>
    (M.branch_disjoint u w huw).mono (hSu_sub_B u) (hSu_sub_B w)
  have hVu_disj : ∀ u w, u ≠ w → Disjoint (Vu u) (Vu w) := fun u w huw =>
    (M.branch_disjoint u w huw).mono (hVuB u) (hVuB w)
  have hSu_inter_X : ∀ u, Su u ∩ X = R.label u := by
    intro u; ext x; simp only [Finset.mem_inter]
    constructor
    · rintro ⟨hxS, hxX⟩
      rw [← M.branch_inter_names u]; exact Finset.mem_inter.mpr ⟨hSu_sub_B u hxS, hxX⟩
    · intro hxL
      exact ⟨hKSu u (hlabel_sub_K u hxL), R.label_subset u hxL⟩
  -- Step 3: Build global rooted graph `H` on `(⋃_u Su u) ∪ X`!
  let Hverts : Finset ℕ := Finset.univ.biUnion Su ∪ X
  let isJoinPair (a b : ℕ) : Prop :=
    ∃ (u w : Fin R.n) (hlt : u.1 < w.1) (hadj : R.graph.Adj u w),
      (a = (joinEnd u w hlt hadj).1 ∧ b = (joinEnd u w hlt hadj).2) ∨
      (a = (joinEnd u w hlt hadj).2 ∧ b = (joinEnd u w hlt hadj).1)
  have hisJoinPair_ne : ∀ a b, isJoinPair a b → a ≠ b := by
    rintro a b ⟨u, w, hlt, hadj, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
    · exact (hjoinEnd u w hlt hadj).2.2.ne
    · exact (hjoinEnd u w hlt hadj).2.2.ne.symm
  have hisJoinPair_mem : ∀ a b, isJoinPair a b → a ∈ Finset.univ.biUnion Su ∧ b ∈ Finset.univ.biUnion Su := by
    rintro a b ⟨u, w, hlt, hadj, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
    · exact ⟨Finset.mem_biUnion.mpr ⟨u, Finset.mem_univ _, hKSu u (hjoin1_mem_K u w hlt hadj)⟩,
        Finset.mem_biUnion.mpr ⟨w, Finset.mem_univ _, hKSu w (hjoin2_mem_K u w hlt hadj)⟩⟩
    · exact ⟨Finset.mem_biUnion.mpr ⟨w, Finset.mem_univ _, hKSu w (hjoin2_mem_K u w hlt hadj)⟩,
        Finset.mem_biUnion.mpr ⟨u, Finset.mem_univ _, hKSu u (hjoin1_mem_K u w hlt hadj)⟩⟩
  let Hadj : SimpleGraph ℕ :=
    { Adj := fun a b => (∃ u : Fin R.n, (Hu u).Adj a b) ∨ isJoinPair a b
      symm := ⟨fun a b h => by
        rcases h with ⟨u, hu⟩ | ⟨u, w, hlt, hadj, h1 | h2⟩
        · exact Or.inl ⟨u, hu.symm⟩
        · exact Or.inr ⟨u, w, hlt, hadj, Or.inr ⟨h1.2, h1.1⟩⟩
        · exact Or.inr ⟨u, w, hlt, hadj, Or.inl ⟨h2.2, h2.1⟩⟩⟩
      loopless := ⟨fun a h => by
        rcases h with ⟨u, hu⟩ | hj
        · exact (Hu u).loopless.irrefl a hu
        · exact hisJoinPair_ne a a hj rfl⟩ }
  let H : RootedGraph :=
    { graph :=
        { verts := Hverts
          adj := Hadj
          adj_verts := fun a b h => by
            rcases h with ⟨u, hu⟩ | hj
            · exact ⟨Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨u, Finset.mem_univ _, (hHu_sub u a b hu).1⟩),
                Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨u, Finset.mem_univ _, (hHu_sub u a b hu).2⟩)⟩
            · exact ⟨Finset.mem_union_left _ (hisJoinPair_mem a b hj).1,
                Finset.mem_union_left _ (hisJoinPair_mem a b hj).2⟩ }
      roots := X
      roots_sub := Finset.subset_union_right
      label := id
      label_inj := fun _ _ _ _ h => h }
  -- Step 4: Verify the size bound `|E(H)| + |isolated(H)| ≤ folioApexD0 X.card d`!
  have hsum_K : ∑ u : Fin R.n, (K u).card ≤ X.card + R.n * R.n + R.n := by
    have h1 : ∑ u : Fin R.n, (K u).card ≤ ∑ u : Fin R.n, ((R.label u).card + R.n + 1) :=
      Finset.sum_le_sum fun u _ => hK_card u
    have h2 : ∑ u : Fin R.n, (R.label u).card ≤ X.card := by
      have hbi : ∑ u : Fin R.n, (R.label u).card = (Finset.univ.biUnion R.label).card :=
        (Finset.card_biUnion fun u _ w _ huw => R.label_disjoint u w huw).symm
      rw [hbi]
      exact Finset.card_le_card fun x hx => by
        rcases Finset.mem_biUnion.mp hx with ⟨u, _, hxu⟩; exact R.label_subset u hxu
    simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      smul_eq_mul, mul_one] at h1
    wr_omega
  have hsum_S : ∑ u : Fin R.n, (Su u).card ≤ 3 * (X.card + R.n * R.n + R.n) := by
    calc ∑ u : Fin R.n, (Su u).card
        ≤ ∑ u : Fin R.n, (3 * (K u).card) := Finset.sum_le_sum fun u _ => hSu_card u
      _ = 3 * ∑ u : Fin R.n, (K u).card := (Finset.mul_sum _ _ _).symm
      _ ≤ 3 * (X.card + R.n * R.n + R.n) := Nat.mul_le_mul_left 3 hsum_K
  have hE_bound : H.graph.edgePairs.card ≤ (∑ u : Fin R.n, (Su u).card) + R.n * R.n := by
    let treePairs := Finset.univ.biUnion fun u : Fin R.n => finEdgePairs (Su u) (Hu u)
    let joinPairs := REdges.image fun p =>
      if h : p.1.1 < p.2.1 ∧ R.graph.Adj p.1 p.2 then
        let e := joinEnd p.1 p.2 h.1 h.2
        if e.1 < e.2 then (e.1, e.2) else (e.2, e.1)
      else (0, 0)
    have hsub : H.graph.edgePairs ⊆ treePairs ∪ joinPairs := by
      intro p hp
      simp only [FinSimpleGraph.edgePairs, Finset.mem_filter, Finset.mem_product] at hp
      rcases hp.2.2 with ⟨u, hu⟩ | ⟨u, w, hlt, hadj, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩
      · refine Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨u, Finset.mem_univ _, ?_⟩)
        exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr (hHu_sub u p.1 p.2 hu), hp.2.1, hu⟩
      · refine Finset.mem_union_right _ (Finset.mem_image.mpr ⟨(u, w), ?_, ?_⟩)
        · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt, hadj⟩
        · rw [dite_eq_left_of_eq_true (eq_true ⟨hlt, hadj⟩)]
          have hlt' : (joinEnd u w hlt hadj).1 < (joinEnd u w hlt hadj).2 := by
            rw [← h1, ← h2]; exact hp.2.1
          rw [ite_eq_left_iff.mpr fun h => absurd hlt' h]; exact Prod.ext h1.symm h2.symm
      · refine Finset.mem_union_right _ (Finset.mem_image.mpr ⟨(u, w), ?_, ?_⟩)
        · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt, hadj⟩
        · rw [dite_eq_left_of_eq_true (eq_true ⟨hlt, hadj⟩)]
          have hgt' : ¬ (joinEnd u w hlt hadj).1 < (joinEnd u w hlt hadj).2 := by
            have := hp.2.1; wr_omega
          rw [ite_eq_right_iff.mpr fun h => absurd h hgt']; exact Prod.ext h1.symm h2.symm
    have htree_le : treePairs.card ≤ ∑ u : Fin R.n, (Su u).card := by
      calc treePairs.card ≤ ∑ u : Fin R.n, (finEdgePairs (Su u) (Hu u)).card := Finset.card_biUnion_le
        _ ≤ ∑ u : Fin R.n, (Su u).card := Finset.sum_le_sum fun u _ => le_of_lt (hHu_ecard u)
    have hjoin_le : joinPairs.card ≤ R.n * R.n := by
      calc joinPairs.card ≤ REdges.card := Finset.card_image_le
        _ ≤ (Finset.univ : Finset (Fin R.n × Fin R.n)).card := Finset.card_le_card (Finset.filter_subset _ _)
        _ = R.n * R.n := by simp
    calc H.graph.edgePairs.card
        ≤ (treePairs ∪ joinPairs).card := Finset.card_le_card hsub
      _ ≤ treePairs.card + joinPairs.card := Finset.card_union_le _ _
      _ ≤ (∑ u : Fin R.n, (Su u).card) + R.n * R.n := Nat.add_le_add htree_le hjoin_le
  have hiso_bound : H.graph.isolatedVerts.card ≤ (∑ u : Fin R.n, (Su u).card) + X.card := by
    have hiso_sub : H.graph.isolatedVerts ⊆ Hverts := fun x hx => by
      simp only [FinSimpleGraph.isolatedVerts, Finset.mem_filter] at hx; exact hx.1
    calc H.graph.isolatedVerts.card
        ≤ Hverts.card := Finset.card_le_card hiso_sub
      _ ≤ (Finset.univ.biUnion Su).card + X.card := Finset.card_union_le _ _
      _ ≤ (∑ u : Fin R.n, (Su u).card) + X.card := Nat.add_le_add_right Finset.card_biUnion_le _
  have hRn_le : R.n ≤ X.card + d := R.card_le_of_detail_le hd
  have hsize_bound : H.graph.edgePairs.card + H.graph.isolatedVerts.card ≤ folioApexD0 X.card d := by
    unfold folioApexD0
    have h1 : H.graph.edgePairs.card + H.graph.isolatedVerts.card ≤
        7 * (R.n * R.n) + 6 * R.n + 7 * X.card := by wr_omega
    have h2 : R.n * R.n ≤ (X.card + d) * (X.card + d) := Nat.mul_le_mul hRn_le hRn_le
    wr_nlinarith
  -- Step 5: Construct `M_tm : RootedTopoMinor H (rootedGraphOfInduced F hF U X hU hXU)`!
  let FU := rootedGraphOfInduced F hF U X hU hXU
  have hHverts_sub_U : ∀ x ∈ Hverts, x ∈ FU.graph.verts := by
    intro x hx
    rcases Finset.mem_union.mp hx with hxS | hxX
    · rcases Finset.mem_biUnion.mp hxS with ⟨u, _, hxu⟩
      have hxU := hMU u (hSu_sub_B u hxu)
      exact Finset.mem_inter.mpr ⟨hU hxU, hxU⟩
    · exact Finset.mem_inter.mpr ⟨hU (hXU hxX), hXU hxX⟩
  -- Helper: lift a walk in `Tu u` to `FU.graph.adj`.
  have hlift_Tu : ∀ (u : Fin R.n) {a b : ℕ} (w : (Tu u).adj.Walk a b),
      (∀ z ∈ w.support, z ∈ Vu u) →
      ∃ w' : FU.graph.adj.Walk a b, w'.support = w.support := by
    intro u a b w
    induction w with
    | nil => intro _; exact ⟨SimpleGraph.Walk.nil, rfl⟩
    | @cons x y _ hxy rest ih =>
      intro hsupp
      have hxV : x ∈ Vu u := hsupp x (by simp)
      have hyV : y ∈ Vu u := hsupp y (by simp [SimpleGraph.Walk.start_mem_support rest])
      have hxU : x ∈ U := hMU u (hVuB u hxV)
      have hyU : y ∈ U := hMU u (hVuB u hyV)
      have hadjFU : FU.graph.adj.Adj x y := ⟨hTu_le u hxy, hxU, hyU⟩
      obtain ⟨w', hw'⟩ := ih fun z hz => hsupp z (by simp [hz])
      exact ⟨SimpleGraph.Walk.cons hadjFU w', by simp [hw']⟩
  -- For each edge `a < b` of `H`, pick its realization path in `FU`:
  have hbuild_path : ∀ (a b : ℕ) (hlt : a < b), Hadj.Adj a b →
      ∃ w : FU.graph.adj.Walk a b,
        w.IsPath ∧
        (∀ h ∈ Hverts, h ∉ w.support.tail.dropLast) ∧
        (∀ (u : Fin R.n) (hu : (Hu u).Adj a b), w.support = (Pu u a b hlt hu).support) ∧
        (isJoinPair a b → w.support.tail.dropLast = []) := by
    intro a b hlt ha
    by_cases htree : ∃ u : Fin R.n, (Hu u).Adj a b
    · obtain ⟨u, hu⟩ := htree
      obtain ⟨w, hw_supp⟩ := hlift_Tu u (Pu u a b hlt hu) (hPu_verts u a b hlt hu)
      refine ⟨w, ?_, ?_, ?_, ?_⟩
      · exact SimpleGraph.Walk.IsPath.mk' (hw_supp ▸ (hPu_path u a b hlt hu).support_nodup)
      · intro h hh hmem
        rw [hw_supp] at hmem
        have hV : h ∈ Vu u := hPu_verts u a b hlt hu h (List.mem_of_mem_tail (List.mem_of_mem_dropLast hmem))
        rcases Finset.mem_union.mp hh with hhS | hhX
        · rcases Finset.mem_biUnion.mp hhS with ⟨u', _, hhu'⟩
          by_cases huu : u' = u
          · subst huu; exact hPu_int u' a b hlt hu h hhu' hmem
          · exact Finset.disjoint_left.mp (M.branch_disjoint u u' (Ne.symm huu))
              (hVuB u hV) (hSu_sub_B u' hhu')
        · have hhL : h ∈ R.label u := by
            rw [← M.branch_inter_names u]; exact Finset.mem_inter.mpr ⟨hVuB u hV, hhX⟩
          exact hPu_int u a b hlt hu h (hKSu u (hlabel_sub_K u hhL)) hmem
      · intro u' hu'
        have huu : u' = u := by
          by_contra hne
          exact Finset.disjoint_left.mp (hSu_disj u u' (Ne.symm hne))
            (hHu_sub u a b hu).1 (hHu_sub u' a b hu').1
        subst huu; exact hw_supp
      · intro hj
        -- Impossible: `isJoinPair a b` joins vertices in distinct branches, whereas `(Hu u).Adj a b` stays in `Su u`.
        exfalso
        rcases hj with ⟨u1, w1, hlt1, hadj1, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
        · have h1 := (hHu_sub u _ _ hu).1; have h2 := (hHu_sub u _ _ hu).2
          have hu1 : u = u1 := by
            by_contra hne
            exact Finset.disjoint_left.mp (M.branch_disjoint u u1 hne) (hSu_sub_B u h1) (hjoinEnd u1 w1 hlt1 hadj1).1
          have hw1 : u = w1 := by
            by_contra hne
            exact Finset.disjoint_left.mp (M.branch_disjoint u w1 hne) (hSu_sub_B u h2) (hjoinEnd u1 w1 hlt1 hadj1).2.1
          wr_omega
        · have h1 := (hHu_sub u _ _ hu).1; have h2 := (hHu_sub u _ _ hu).2
          have hw1 : u = w1 := by
            by_contra hne
            exact Finset.disjoint_left.mp (M.branch_disjoint u w1 hne) (hSu_sub_B u h1) (hjoinEnd u1 w1 hlt1 hadj1).2.1
          have hu1 : u = u1 := by
            by_contra hne
            exact Finset.disjoint_left.mp (M.branch_disjoint u u1 hne) (hSu_sub_B u h2) (hjoinEnd u1 w1 hlt1 hadj1).1
          wr_omega
    · have hj : isJoinPair a b := ha.resolve_left htree
      rcases hj with ⟨u1, w1, hlt1, hadj1, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
      · have habF := (hjoinEnd u1 w1 hlt1 hadj1).2.2
        have haU := hMU u1 (hjoinEnd u1 w1 hlt1 hadj1).1
        have hbU := hMU w1 (hjoinEnd u1 w1 hlt1 hadj1).2.1
        let w : FU.graph.adj.Walk _ _ := SimpleGraph.Walk.cons ⟨habF, haU, hbU⟩ SimpleGraph.Walk.nil
        refine ⟨w, SimpleGraph.Walk.IsPath.cons SimpleGraph.Walk.IsPath.nil (by simp [habF.ne]),
          fun _ _ h => List.not_mem_nil h, fun u hu => absurd ⟨u, hu⟩ htree, fun _ => rfl⟩
      · have habF := (hjoinEnd u1 w1 hlt1 hadj1).2.2.symm
        have haU := hMU w1 (hjoinEnd u1 w1 hlt1 hadj1).2.1
        have hbU := hMU u1 (hjoinEnd u1 w1 hlt1 hadj1).1
        let w : FU.graph.adj.Walk _ _ := SimpleGraph.Walk.cons ⟨habF, haU, hbU⟩ SimpleGraph.Walk.nil
        refine ⟨w, SimpleGraph.Walk.IsPath.cons SimpleGraph.Walk.IsPath.nil (by simp [habF.ne]),
          fun _ _ h => List.not_mem_nil h, fun u hu => absurd ⟨u, hu⟩ htree, fun _ => rfl⟩
  let M_tm : RootedTopoMinor H FU :=
    { phi := id
      phi_maps := hHverts_sub_U
      phi_inj := fun _ _ _ _ h => h
      phi_roots := fun _ hr => ⟨hr, rfl⟩
      varphi := fun a b hlt ha => (hbuild_path a b hlt ha).choose
      varphi_isPath := fun a b hlt ha => (hbuild_path a b hlt ha).choose_spec.1
      intern_avoid_branch := fun a b hlt ha h hh => (hbuild_path a b hlt ha).choose_spec.2.1 h hh
      intern_disjoint := fun a₁ b₁ h1 ha1 a₂ b₂ h2 ha2 hne x hx1 hx2 => by
        have hspec1 := (hbuild_path a₁ b₁ h1 ha1).choose_spec
        have hspec2 := (hbuild_path a₂ b₂ h2 ha2).choose_spec
        rcases ha1 with ⟨u₁, hu₁⟩ | hj₁
        · rcases ha2 with ⟨u₂, hu₂⟩ | hj₂
          · rw [hspec1.2.2.1 u₁ hu₁] at hx1
            rw [hspec2.2.2.1 u₂ hu₂] at hx2
            by_cases huu : u₁ = u₂
            · subst huu
              exact hPu_disj u₁ a₁ b₁ h1 hu₁ a₂ b₂ h2 hu₂ hne x hx1 hx2
            · exact Finset.disjoint_left.mp (hVu_disj u₁ u₂ huu)
                (hPu_verts u₁ a₁ b₁ h1 hu₁ x (List.mem_of_mem_tail (List.mem_of_mem_dropLast hx1)))
                (hPu_verts u₂ a₂ b₂ h2 hu₂ x (List.mem_of_mem_tail (List.mem_of_mem_dropLast hx2)))
          · rw [hspec2.2.2.2 hj₂] at hx2; cases hx2
        · rw [hspec1.2.2.2 hj₁] at hx1; cases hx1 }
  -- Step 6: Prove the converse (any `M' : RootedTopoMinor H G'` recovers `R.HasModelOn F U'`)!
  refine ⟨H, rfl, rfl, hsize_bound, ⟨M_tm⟩, ?_⟩
  intro G' U' hU'_sub hG'_roots hG'_label hG'_verts hG'_adj ⟨M'⟩
  -- Since `H.roots = X = G'.roots` and labels are `id`, `M'.phi` fixes every vertex of `X`!
  have hphi_X : ∀ x ∈ X, M'.phi x = x := by
    intro x hx
    have h := (M'.phi_roots x hx).2
    simpa [H, hG'_label] using h.symm
  -- Helper: vertices of `M'.varphi a b` lie in `G'.graph.verts`.
  have hwalk_in_G' : ∀ {a b : ℕ} (w : G'.graph.adj.Walk a b), a ∈ G'.graph.verts →
      ∀ z ∈ w.support, z ∈ G'.graph.verts := by
    intro a b w ha z hz
    induction w with
    | nil => simp only [SimpleGraph.Walk.support_nil, List.mem_singleton] at hz; exact hz ▸ ha
    | @cons p q _ hpq _ ih =>
      rw [SimpleGraph.Walk.support_cons, List.mem_cons] at hz
      rcases hz with rfl | hz
      · exact ha
      · exact ih (G'.graph.adj_verts p q hpq).2 hz
  -- For each `u : Fin R.n`, build the new branch `B' u`:
  -- (a) `M'.phi '' Su u`,
  -- (b) internal vertices of all `Hu u`-edge paths `M'.varphi a b` (`a < b`),
  -- (c) internal vertices of joining edge paths `M'.varphi a b` (`a < b`, `isJoinPair a b`) whose
  --     SMALLER endpoint `a` lies in `Su u`.
  let treeIntern (u : Fin R.n) : Finset ℕ :=
    (finEdgePairs (Su u) (Hu u)).biUnion fun p =>
      if h : p.1 < p.2 ∧ Hadj.Adj p.1 p.2 then
        (M'.varphi p.1 p.2 h.1 h.2).support.tail.dropLast.toFinset
      else ∅
  let joinIntern (u : Fin R.n) : Finset ℕ :=
    (H.graph.edgePairs.filter fun p => p.1 ∈ Su u ∧ isJoinPair p.1 p.2).biUnion fun p =>
      if h : p.1 < p.2 ∧ Hadj.Adj p.1 p.2 then
        (M'.varphi p.1 p.2 h.1 h.2).support.tail.dropLast.toFinset
      else ∅
  let B' (u : Fin R.n) : Finset ℕ :=
    (Su u).image M'.phi ∪ treeIntern u ∪ joinIntern u
  have hB'_sub_G' : ∀ u, B' u ⊆ G'.graph.verts := by
    intro u z hz
    rcases Finset.mem_union.mp hz with hz1 | hz3
    · rcases Finset.mem_union.mp hz1 with hzPhi | hzTree
      · rcases Finset.mem_image.mp hzPhi with ⟨s, hs, rfl⟩
        exact M'.phi_maps s (Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨u, Finset.mem_univ _, hs⟩))
      · rcases Finset.mem_biUnion.mp hzTree with ⟨p, hp, hzp⟩
        have hp' := Finset.mem_filter.mp hp
        have hadjH : Hadj.Adj p.1 p.2 := Or.inl ⟨u, hp'.2.2⟩
        rw [dite_eq_left_of_eq_true (eq_true ⟨hp'.2.1, hadjH⟩), List.mem_toFinset] at hzp
        have hp1 : p.1 ∈ Hverts :=
          Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨u, Finset.mem_univ _, (Finset.mem_product.mp hp'.1).1⟩)
        exact hwalk_in_G' _ (M'.phi_maps p.1 hp1) z (List.mem_of_mem_tail (List.mem_of_mem_dropLast hzp))
    · rcases Finset.mem_biUnion.mp hz3 with ⟨p, hp, hzp⟩
      have hp' := (Finset.mem_filter.mp hp).1
      simp only [FinSimpleGraph.edgePairs, Finset.mem_filter, Finset.mem_product] at hp'
      rw [dite_eq_left_of_eq_true (eq_true hp'.2), List.mem_toFinset] at hzp
      exact hwalk_in_G' _ (M'.phi_maps p.1 hp'.1.1) z
        (List.mem_of_mem_tail (List.mem_of_mem_dropLast hzp))
  have hB'_sub_U' : ∀ u, B' u ⊆ U' := fun u => (hB'_sub_G' u).trans hG'_verts
  -- Helper: classify any `z ∈ B' u` into branch image or internal vertex of a uniquely-owned edge.
  have hB'_mem_cases : ∀ u z, z ∈ B' u →
      (∃ s ∈ Su u, M'.phi s = z) ∨
      (∃ a b : ℕ, ∃ (hlt : a < b) (ha : Hadj.Adj a b),
        a ∈ Su u ∧ z ∈ (M'.varphi a b hlt ha).support.tail.dropLast) := by
    intro u z hz
    rcases Finset.mem_union.mp hz with hz1 | hz3
    · rcases Finset.mem_union.mp hz1 with hzPhi | hzTree
      · left; exact Finset.mem_image.mp hzPhi
      · right
        rcases Finset.mem_biUnion.mp hzTree with ⟨p, hp, hzp⟩
        have hp' := Finset.mem_filter.mp hp
        have ha : Hadj.Adj p.1 p.2 := Or.inl ⟨u, hp'.2.2⟩
        rw [dite_eq_left_of_eq_true (eq_true ⟨hp'.2.1, ha⟩), List.mem_toFinset] at hzp
        exact ⟨p.1, p.2, hp'.2.1, ha, (Finset.mem_product.mp hp'.1).1, hzp⟩
    · right
      rcases Finset.mem_biUnion.mp hz3 with ⟨p, hp, hzp⟩
      have hpf := Finset.mem_filter.mp hp
      have hp' := hpf.1
      simp only [FinSimpleGraph.edgePairs, Finset.mem_filter, Finset.mem_product] at hp'
      rw [dite_eq_left_of_eq_true (eq_true hp'.2), List.mem_toFinset] at hzp
      exact ⟨p.1, p.2, hp'.2.1, hp'.2.2, hpf.2.1, hzp⟩
  -- Disjointness of `B' u` and `B' w` for `u ≠ w`:
  have hB'_disj : ∀ u w, u ≠ w → Disjoint (B' u) (B' w) := by
    intro u w huw
    rw [Finset.disjoint_left]
    intro z hzu hzw
    rcases hB'_mem_cases u z hzu with ⟨s₁, hs₁, rfl⟩ | ⟨a₁, b₁, h1, ha1, ha1u, hz1⟩
    · rcases hB'_mem_cases w (M'.phi s₁) hzw with ⟨s₂, hs₂, hsEq⟩ | ⟨a₂, b₂, h2, ha2, _, hz2⟩
      · have hs12 : s₁ = s₂ := M'.phi_inj s₁
          (Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨u, Finset.mem_univ _, hs₁⟩))
          s₂ (Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨w, Finset.mem_univ _, hs₂⟩)) hsEq.symm
        subst hs12
        exact Finset.disjoint_left.mp (hSu_disj u w huw) hs₁ hs₂
      · exact M'.intern_avoid_branch a₂ b₂ h2 ha2 s₁
          (Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨u, Finset.mem_univ _, hs₁⟩)) hz2
    · rcases hB'_mem_cases w z hzw with ⟨s₂, hs₂, rfl⟩ | ⟨a₂, b₂, h2, ha2, ha2w, hz2⟩
      · exact M'.intern_avoid_branch a₁ b₁ h1 ha1 s₂
          (Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨w, Finset.mem_univ _, hs₂⟩)) hz1
      · have hne_ab : (a₁, b₁) ≠ (a₂, b₂) := fun h =>
          Finset.disjoint_left.mp (hSu_disj u w huw) ha1u ((Prod.mk.inj h).1 ▸ ha2w)
        exact M'.intern_disjoint a₁ b₁ h1 ha1 a₂ b₂ h2 ha2 hne_ab z hz1 hz2
  -- Intersection with `X`:
  have hB'_inter_X : ∀ u, B' u ∩ X = R.label u := by
    intro u; ext x; simp only [Finset.mem_inter]
    constructor
    · rintro ⟨hxB, hxX⟩
      rcases hB'_mem_cases u x hxB with ⟨s, hs, hEq⟩ | ⟨a, b, hlt, ha, _, hmem⟩
      · have hsx : s = x := M'.phi_inj s
          (Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨u, Finset.mem_univ _, hs⟩))
          x (Finset.mem_union_right _ hxX) (hEq.trans (hphi_X x hxX).symm)
        subst hsx
        rw [← hSu_inter_X u]; exact Finset.mem_inter.mpr ⟨hs, hxX⟩
      · exfalso
        rw [← hphi_X x hxX] at hmem
        exact M'.intern_avoid_branch a b hlt ha x (Finset.mem_union_right _ hxX) hmem
    · intro hxL
      have hxX := R.label_subset u hxL
      have hxS : x ∈ Su u := hKSu u (hlabel_sub_K u hxL)
      refine ⟨Finset.mem_union_left _ (Finset.mem_union_left _ ?_), hxX⟩
      exact Finset.mem_image.mpr ⟨x, hxS, hphi_X x hxX⟩
  -- Helper: walk prefix in `F[B' u]` along a `M'.varphi` path whose start and internal vertices are in `B' u`.
  have hwalk_reach_B' : ∀ (u : Fin R.n) {s t : ℕ} (w : G'.graph.adj.Walk s t),
      (∀ z ∈ w.support, z ∈ B' u) →
      ∀ (hs : s ∈ B' u) (ht : t ∈ B' u),
      (F.adj.induce (B' u : Set ℕ)).Reachable ⟨s, hs⟩ ⟨t, ht⟩ := by
    intro u s t w
    induction w with
    | nil => intro _ hs ht; exact SimpleGraph.Reachable.refl _
    | @cons x y _ hxy rest ih =>
      intro hsupp hx ht
      have hy : y ∈ B' u := hsupp y (by simp [SimpleGraph.Walk.start_mem_support rest])
      have hstep : (F.adj.induce (B' u : Set ℕ)).Adj ⟨x, hx⟩ ⟨y, hy⟩ := hG'_adj hxy
      exact hstep.reachable.trans (ih (fun z hz => hsupp z (by simp [hz])) hy ht)
  -- Helper: any vertex in `w.support.dropLast` reaches `w.start` inside `B' u` when `w.start ∈ B' u`
  -- and `w.support.tail.dropLast ⊆ B' u`.
  have hwalk_dl_reach : ∀ (u : Fin R.n) {s t : ℕ} (w : G'.graph.adj.Walk s t),
      (hs : s ∈ B' u) →
      (∀ z ∈ w.support.tail.dropLast, z ∈ B' u) →
      ∀ z (hz : z ∈ w.support.dropLast) (hzB : z ∈ B' u),
      (F.adj.induce (B' u : Set ℕ)).Reachable ⟨s, hs⟩ ⟨z, hzB⟩ := by
    intro u s t w
    induction w with
    | nil => intro _ _ z hz _; simp at hz
    | @cons x y _ hxy rest ih =>
      intro hx hint z hz hzB
      rw [SimpleGraph.Walk.support_cons, List.dropLast_cons_of_ne_nil (SimpleGraph.Walk.support_ne_nil _),
        List.mem_cons] at hz
      rcases hz with rfl | hz_rest
      · exact SimpleGraph.Reachable.refl _
      · have hy_dl : y ∈ rest.support.dropLast := by
          cases rest with
          | nil => simp at hz_rest
          | cons _ r' =>
            rw [SimpleGraph.Walk.support_cons, List.dropLast_cons_of_ne_nil (SimpleGraph.Walk.support_ne_nil _)]
            exact List.mem_cons_self ..
        have hyB : y ∈ B' u := hint y (by rw [SimpleGraph.Walk.support_cons, List.tail_cons]; exact hy_dl)
        have hstep : (F.adj.induce (B' u : Set ℕ)).Adj ⟨x, hx⟩ ⟨y, hyB⟩ := hG'_adj hxy
        have hint' : ∀ z' ∈ rest.support.tail.dropLast, z' ∈ B' u := fun z' hz' =>
          hint z' (by
            rw [SimpleGraph.Walk.support_cons, List.tail_cons]
            cases rest with
            | nil => simp at hz'
            | cons _ r' =>
              rw [SimpleGraph.Walk.support_cons, List.dropLast_cons_of_ne_nil (SimpleGraph.Walk.support_ne_nil _)]
              exact List.mem_cons_of_mem _ hz')
        exact hstep.reachable.trans (ih hyB hint' z hz_rest hzB)
  -- Connectivity of `B' u`:
  have hB'_conn : ∀ u, F.IsConnectedSet (B' u) := by
    intro u
    obtain ⟨s₀, hs₀⟩ := (hK_ne u).mono (hKSu u)
    have hs₀B : M'.phi s₀ ∈ B' u :=
      Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_image_of_mem _ hs₀))
    have : Nonempty (B' u : Set ℕ) := ⟨⟨M'.phi s₀, hs₀B⟩⟩
    -- First show every `M'.phi s` (`s ∈ Su u`) reaches `M'.phi s₀` in `F[B' u]`.
    have hphi_reach : ∀ s (hs : s ∈ Su u),
        (F.adj.induce (B' u : Set ℕ)).Reachable
          ⟨M'.phi s, Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_image_of_mem _ hs))⟩
          ⟨M'.phi s₀, hs₀B⟩ := by
      intro s hs
      obtain ⟨w⟩ := (hHu_conn u).preconnected ⟨s, hs⟩ ⟨s₀, hs₀⟩
      suffices ∀ {p q : (Su u : Set ℕ)} (_ : ((Hu u).induce (Su u : Set ℕ)).Walk p q),
          (F.adj.induce (B' u : Set ℕ)).Reachable
            ⟨M'.phi p.1, Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_image_of_mem _ p.2))⟩
            ⟨M'.phi q.1, Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_image_of_mem _ q.2))⟩ from
        this w
      intro p q w
      induction w with
      | nil => exact SimpleGraph.Reachable.refl _
      | @cons a b _ hab _ ih =>
        have hreach_ab : (F.adj.induce (B' u : Set ℕ)).Reachable
            ⟨M'.phi a.1, Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_image_of_mem _ a.2))⟩
            ⟨M'.phi b.1, Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_image_of_mem _ b.2))⟩ := by
          have hne_ab : a.1 ≠ b.1 := (Hu u).ne_of_adj hab
          have hseg : ∀ (x y : (Su u : Set ℕ)), x.1 < y.1 → (Hu u).Adj x.1 y.1 →
              (F.adj.induce (B' u : Set ℕ)).Reachable
                ⟨M'.phi x.1, Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_image_of_mem _ x.2))⟩
                ⟨M'.phi y.1, Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_image_of_mem _ y.2))⟩ := by
            intro x y hlt hxy
            have haH : Hadj.Adj x.1 y.1 := Or.inl ⟨u, hxy⟩
            let pw := M'.varphi x.1 y.1 hlt haH
            refine hwalk_reach_B' u pw (fun z hz => ?_) _ _
            by_cases hzx : z = M'.phi x.1
            · exact hzx ▸ Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_image_of_mem _ x.2))
            · by_cases hzy : z = M'.phi y.1
              · exact hzy ▸ Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_image_of_mem _ y.2))
              · -- `z` is internal in `pw`, hence in `treeIntern u ⊆ B' u`!
                have hz_int : z ∈ pw.support.tail.dropLast := by
                  cases hps : pw.support with
                  | nil => exact absurd hps (SimpleGraph.Walk.support_ne_nil pw)
                  | cons h tl =>
                    have hh : h = M'.phi x.1 := by
                      simpa [hps] using SimpleGraph.Walk.head_support pw
                    rw [hps, List.mem_cons] at hz
                    have hz_tl := hz.resolve_left (hh ▸ hzx)
                    cases tl with
                    | nil => cases hz_tl
                    | cons q' qs' =>
                      have hlast : (q' :: qs').getLast (by simp) = M'.phi y.1 := by
                        simpa [hps] using SimpleGraph.Walk.getLast_support pw
                      have hsplit := (List.dropLast_append_getLast (l := q' :: qs') (by simp)).symm
                      rw [hsplit, List.mem_append, List.mem_singleton] at hz_tl
                      rw [List.tail_cons]; exact hz_tl.resolve_right (hlast ▸ hzy)
                refine Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨(x.1, y.1), ?_, ?_⟩))
                · exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨x.2, y.2⟩, hlt, hxy⟩
                · rw [dite_eq_left_of_eq_true (eq_true ⟨hlt, haH⟩), List.mem_toFinset]; exact hz_int
          rcases lt_or_gt_of_ne hne_ab with hlt | hgt
          · exact hseg a b hlt hab
          · exact (hseg b a hgt hab.symm).symm
        exact hreach_ab.trans ih
    -- Now every `z ∈ B' u` reaches `M'.phi s₀`!
    have hall : ∀ z : (B' u : Set ℕ),
        (F.adj.induce (B' u : Set ℕ)).Reachable z ⟨M'.phi s₀, hs₀B⟩ := by
      intro z
      rcases Finset.mem_union.mp z.2 with hz1 | hz3
      · rcases Finset.mem_union.mp hz1 with hzPhi | hzTree
        · rcases Finset.mem_image.mp hzPhi with ⟨s, hs, hEq⟩
          have : z = ⟨M'.phi s, Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_image_of_mem _ hs))⟩ :=
            Subtype.ext hEq.symm
          rw [this]; exact hphi_reach s hs
        · rcases Finset.mem_biUnion.mp hzTree with ⟨p, hp, hzp⟩
          have hp' := Finset.mem_filter.mp hp
          have haH : Hadj.Adj p.1 p.2 := Or.inl ⟨u, hp'.2.2⟩
          rw [dite_eq_left_of_eq_true (eq_true ⟨hp'.2.1, haH⟩), List.mem_toFinset] at hzp
          have hp1S : p.1 ∈ Su u := (Finset.mem_product.mp hp'.1).1
          have hp1B : M'.phi p.1 ∈ B' u :=
            Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_image_of_mem _ hp1S))
          have hint_B : ∀ w ∈ (M'.varphi p.1 p.2 hp'.2.1 haH).support.tail.dropLast, w ∈ B' u := by
            intro w hw
            refine Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨p, hp, ?_⟩))
            rw [dite_eq_left_of_eq_true (eq_true ⟨hp'.2.1, haH⟩), List.mem_toFinset]; exact hw
          have hz_dl : z.1 ∈ (M'.varphi p.1 p.2 hp'.2.1 haH).support.dropLast := by
            cases hps : (M'.varphi p.1 p.2 hp'.2.1 haH).support with
            | nil => exact absurd hps (SimpleGraph.Walk.support_ne_nil _)
            | cons h tl =>
              rw [hps, List.tail_cons] at hzp
              cases tl with
              | nil => simp at hzp
              | cons q' qs' =>
                rw [List.dropLast_cons_of_ne_nil (by simp)]
                exact List.mem_cons_of_mem h hzp
          exact (hwalk_dl_reach u (M'.varphi p.1 p.2 hp'.2.1 haH) hp1B hint_B z.1 hz_dl z.2).symm.trans
            (hphi_reach p.1 hp1S)
      · rcases Finset.mem_biUnion.mp hz3 with ⟨p, hp, hzp⟩
        have hpf := Finset.mem_filter.mp hp
        have hp' := hpf.1
        simp only [FinSimpleGraph.edgePairs, Finset.mem_filter, Finset.mem_product] at hp'
        rw [dite_eq_left_of_eq_true (eq_true hp'.2), List.mem_toFinset] at hzp
        have hp1S : p.1 ∈ Su u := hpf.2.1
        have hp1B : M'.phi p.1 ∈ B' u :=
          Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_image_of_mem _ hp1S))
        have hint_B : ∀ w ∈ (M'.varphi p.1 p.2 hp'.2.1 hp'.2.2).support.tail.dropLast, w ∈ B' u := by
          intro w hw
          refine Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨p, hp, ?_⟩)
          rw [dite_eq_left_of_eq_true (eq_true hp'.2), List.mem_toFinset]; exact hw
        have hz_dl : z.1 ∈ (M'.varphi p.1 p.2 hp'.2.1 hp'.2.2).support.dropLast := by
          cases hps : (M'.varphi p.1 p.2 hp'.2.1 hp'.2.2).support with
          | nil => exact absurd hps (SimpleGraph.Walk.support_ne_nil _)
          | cons h tl =>
            rw [hps, List.tail_cons] at hzp
            cases tl with
            | nil => simp at hzp
            | cons q' qs' =>
              rw [List.dropLast_cons_of_ne_nil (by simp)]
              exact List.mem_cons_of_mem h hzp
        exact (hwalk_dl_reach u (M'.varphi p.1 p.2 hp'.2.1 hp'.2.2) hp1B hint_B z.1 hz_dl z.2).symm.trans
          (hphi_reach p.1 hp1S)
    exact ⟨fun a b => (hall a).trans (hall b).symm⟩
  -- Joining edges:
  have hB'_join : ∀ u w : Fin R.n, R.graph.Adj u w → ∃ x ∈ B' u, ∃ y ∈ B' w, F.adj.Adj x y := by
    have hdir : ∀ (u w : Fin R.n) (a b : ℕ), a < b → a ∈ Su u → b ∈ Su w → isJoinPair a b →
        ∃ x ∈ B' u, ∃ y ∈ B' w, F.adj.Adj x y := by
      intro u w a b hlt haS hbS hj
      have haH : Hadj.Adj a b := Or.inr hj
      let pw := M'.varphi a b hlt haH
      have hp_mem : (a, b) ∈ H.graph.edgePairs.filter (fun p => p.1 ∈ Su u ∧ isJoinPair p.1 p.2) := by
        simp only [FinSimpleGraph.edgePairs, Finset.mem_filter, Finset.mem_product]
        refine ⟨⟨⟨Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨u, Finset.mem_univ _, haS⟩),
          Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨w, Finset.mem_univ _, hbS⟩)⟩, hlt, haH⟩, haS, hj⟩
      -- Look at the last edge of `pw`: it goes from some `x ∈ pw.support.dropLast` to `M'.phi b ∈ B' w`!
      have hne_ab : M'.phi a ≠ M'.phi b := fun h =>
        Nat.ne_of_lt hlt (M'.phi_inj a
          (Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨u, Finset.mem_univ _, haS⟩))
          b (Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨w, Finset.mem_univ _, hbS⟩)) h)
      have hlast_step : ∀ {s t : ℕ} (q : G'.graph.adj.Walk s t), s ≠ t →
          ∃ prev : ℕ, (prev = s ∨ prev ∈ q.support.tail.dropLast) ∧ G'.graph.adj.Adj prev t := by
        intro s t q
        induction q with
        | nil => intro hne; exact absurd rfl hne
        | @cons x y z hxy rest ih =>
          intro _
          cases rest with
          | nil => exact ⟨x, Or.inl rfl, hxy⟩
          | @cons _ y' _ hyy' rest' =>
            by_cases hyz : y = z
            · subst hyz; exact ⟨x, Or.inl rfl, hxy⟩
            · obtain ⟨prev, hprev, hadj⟩ := ih hyz
              refine ⟨prev, Or.inr ?_, hadj⟩
              rw [SimpleGraph.Walk.support_cons, List.tail_cons, SimpleGraph.Walk.support_cons,
                List.dropLast_cons_of_ne_nil (SimpleGraph.Walk.support_ne_nil _), List.mem_cons]
              exact hprev
      obtain ⟨prev, hprev, hadj_pt⟩ := hlast_step pw hne_ab
      have hprev_B : prev ∈ B' u := by
        rcases hprev with rfl | hint
        · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_image_of_mem _ haS))
        · refine Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨(a, b), hp_mem, ?_⟩)
          rw [dite_eq_left_of_eq_true (eq_true ⟨hlt, haH⟩), List.mem_toFinset]; exact hint
      have hb_B : M'.phi b ∈ B' w :=
        Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_image_of_mem _ hbS))
      exact ⟨prev, hprev_B, M'.phi b, hb_B, hG'_adj hadj_pt⟩
    intro u w huw
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne huw.ne) with hlt | hgt
    · let a := (joinEnd u w hlt huw).1
      let b := (joinEnd u w hlt huw).2
      have haS : a ∈ Su u := hKSu u (hjoin1_mem_K u w hlt huw)
      have hbS : b ∈ Su w := hKSu w (hjoin2_mem_K u w hlt huw)
      have hj : isJoinPair a b := ⟨u, w, hlt, huw, Or.inl ⟨rfl, rfl⟩⟩
      rcases lt_or_gt_of_ne (hisJoinPair_ne a b hj) with hab | hba
      · exact hdir u w a b hab haS hbS hj
      · obtain ⟨y, hy, x, hx, hyx⟩ := hdir w u b a hba hbS haS ⟨u, w, hlt, huw, Or.inr ⟨rfl, rfl⟩⟩
        exact ⟨x, hx, y, hy, hyx.symm⟩
    · let a := (joinEnd w u hgt huw.symm).1
      let b := (joinEnd w u hgt huw.symm).2
      have haS : a ∈ Su w := hKSu w (hjoin1_mem_K w u hgt huw.symm)
      have hbS : b ∈ Su u := hKSu u (hjoin2_mem_K w u hgt huw.symm)
      have hj : isJoinPair a b := ⟨w, u, hgt, huw.symm, Or.inl ⟨rfl, rfl⟩⟩
      rcases lt_or_gt_of_ne (hisJoinPair_ne a b hj) with hab | hba
      · obtain ⟨y, hy, x, hx, hyx⟩ := hdir w u a b hab haS hbS hj
        exact ⟨x, hx, y, hy, hyx.symm⟩
      · exact hdir u w b a hba hbS haS ⟨w, u, hgt, huw.symm, Or.inr ⟨rfl, rfl⟩⟩
  refine ⟨{
    branch := B'
    branch_subset := fun u v hv => Finset.mem_range.mp (hU'_sub (hB'_sub_U' u hv))
    branch_connected := hB'_conn
    branch_disjoint := hB'_disj
    branch_inter_names := hB'_inter_X
    has_join := fun u w huw => by
      obtain ⟨x, hx, y, hy, _, e, he, hj⟩ := hB'_join u w huw
      obtain ⟨idx, hidx, rfl⟩ := List.mem_iff_getElem.mp he
      exact ⟨⟨idx, hidx⟩, x, hx, y, hy, hj⟩ }, hB'_sub_U'⟩

/-- **Deleting a rooted-folio-preserving vertex preserves the minor-row folio:**
If `z ∈ U \ X` is such that every rooted graph `H` in the `δ`-folio of `F[U]` (with `H.roots = X`,
`H.label = id`, and `folioApexD0 X.card d ≤ δ`) survives in `F[U \ {z}]`, then
`folioOn F (U.erase z) X d = folioOn F U X d`. -/
public theorem folioOn_eq_of_rooted_delete {F : Graph} (hF : F.IsValid)
    {U X : Finset ℕ} (hU : U ⊆ Finset.range F.n) (hXU : X ⊆ U)
    {z d δ : ℕ} (hzX : z ∉ X) (hδ : folioApexD0 X.card d ≤ δ)
    (hpres : ∀ H : RootedGraph,
      H.roots = X → H.label = id →
      InDeltaFolio δ (rootedGraphOfInduced F hF U X hU hXU) H →
      Nonempty (RootedTopoMinor H ((rootedGraphOfInduced F hF U X hU hXU).deleteVerts {z}))) :
    folioOn F (U.erase z) X d = folioOn F U X d := by
  rw [folioOn_eq_iff]
  intro R hd
  constructor
  · exact Row.HasModelOn.mono (Finset.erase_subset z U)
  · rintro ⟨M, hMU⟩
    obtain ⟨H, hHr, hHl, hHsz, hHtm, hrec⟩ :=
      rowModel_to_rootedTopoMinor hF hU hXU hd M hMU
    have hIn : InDeltaFolio δ (rootedGraphOfInduced F hF U X hU hXU) H :=
      ⟨le_trans hHsz hδ, hHtm⟩
    have hsurv := hpres H hHr hHl hIn
    let G' := (rootedGraphOfInduced F hF U X hU hXU).deleteVerts {z}
    have hG'_roots : G'.roots = X := by
      simp only [G', RootedGraph.deleteVerts, rootedGraphOfInduced]
      ext x; simp only [Finset.mem_sdiff, Finset.mem_singleton, and_iff_left_iff_imp]
      intro hx hxz; exact hzX (hxz ▸ hx)
    have hG'_verts : G'.graph.verts ⊆ U.erase z := by
      intro v hv
      simp only [G', RootedGraph.deleteVerts, rootedGraphOfInduced,
        FinSimpleGraph.mem_deleteVerts_verts, FinSimpleGraph.induce, Finset.mem_inter,
        Finset.mem_singleton] at hv
      exact Finset.mem_erase.mpr ⟨hv.2, hv.1.2⟩
    have hG'_adj : G'.graph.adj ≤ F.adj := fun u v h => h.1.1
    exact hrec G' (U.erase z) ((Finset.erase_subset z U).trans hU) hG'_roots rfl
      hG'_verts hG'_adj hsurv

end MinorDecomp
