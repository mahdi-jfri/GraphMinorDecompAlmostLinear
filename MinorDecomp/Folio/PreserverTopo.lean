module

public import MinorDecomp.Folio.PreserverShrink
public import MinorDecomp.Flpsz.Section9Folio
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Data.Finset.Card
import Mathlib.Data.List.GetD
import MinorDecomp.Wram.FastArithHook

/-!
# Bridging `RowModel` and `RootedTopoMinor` (Part C of `[KPS, Lemma 6.13]`)

This file proves the rooted-minor ↔ rooted-topological-minor bridge used in our proof of
`[KPS, Lemma 6.13]`:

* `topoDetailBound k δ`: explicit computable bound `5 * k + 5 * (k + δ) ^ 2 + 4 * (k + δ) + 1`
  satisfying `1 ≤ topoDetailBound k δ` and `k ≤ topoDetailBound k δ`.
* `rootedGraphOfRange H hH k hk`: views a valid graph `H` (`k ≤ H.n`) as a `RootedGraph` with root
  set `Finset.range k` and identity labeling.
* `rowModel_deleteVert_of_deltaFolio_eq`: if deleting a vertex `v` (`k ≤ v < H.n`) preserves the
  `(topoDetailBound k δ)`-topological-minor folio of `rootedGraphOfRange H hH k hk`, then
  `deleteVertReindex H v` preserves `folio H (Finset.range k) δ` and all named adjacencies on
  `Finset.range k` (contradicting vertex-minimality of `H`).
-/

namespace MinorDecomp

@[expose] public section

/-- Explicit computable topological-minor detail bound `δ⋆(k, δ)` for Part C of `[KPS, Lemma 6.13]`. -/
def topoDetailBound (k δ : ℕ) : ℕ :=
  5 * k + 5 * (k + δ) ^ 2 + 4 * (k + δ) + 1

theorem primrec_topoDetailBound : Primrec₂ topoDetailBound := by
  have hK : Primrec₂ (fun k δ : ℕ => k + δ) := Primrec.nat_add.comp Primrec.fst Primrec.snd
  have hK2 : Primrec₂ (fun k δ : ℕ => (k + δ) ^ 2) :=
    (Primrec.nat_mul.comp hK hK).of_eq fun ⟨k, δ⟩ => by simp [sq]
  exact Primrec.nat_add.comp
    (Primrec.nat_add.comp
      (Primrec.nat_add.comp
        (Primrec.nat_mul.comp (Primrec.const 5) Primrec.fst)
        (Primrec.nat_mul.comp (Primrec.const 5) hK2))
      (Primrec.nat_mul.comp (Primrec.const 4) hK))
    (Primrec.const 1)

lemma one_le_topoDetailBound (k δ : ℕ) : 1 ≤ topoDetailBound k δ := by
  unfold topoDetailBound; omega

lemma le_topoDetailBound (k δ : ℕ) : k ≤ topoDetailBound k δ := by
  unfold topoDetailBound; omega

/-- View a valid graph `H` (`k ≤ H.n`) as a `RootedGraph` with roots `Finset.range k` and
identity labeling `id`. -/
def rootedGraphOfRange (H : Graph) (hH : H.IsValid) (k : ℕ) (hk : k ≤ H.n) : RootedGraph where
  graph := FinSimpleGraph.ofGraph H hH
  roots := Finset.range k
  roots_sub := Finset.range_mono hk
  label := id
  label_inj _ _ _ _ h := h

private lemma finSimpleGraph_isolatedVerts_card_le (G : FinSimpleGraph) :
    G.isolatedVerts.card ≤ G.verts.card := by
  classical
  unfold FinSimpleGraph.isolatedVerts
  exact Finset.card_le_card (Finset.filter_subset _ _)

end

/-! ## Section 1: Minimal spanning tree of a key set `K` inside a connected set `B` and degree-2 suppression -/

section TreeSuppress

open Classical

private lemma walk_support_head_eq {G : SimpleGraph ℕ} {a b x : ℕ} {xs : List ℕ}
    (p : G.Walk a b) (hs : p.support = x :: xs) : x = a := by
  have h := SimpleGraph.Walk.head_support p
  have h' : (x :: xs).head (List.cons_ne_nil x xs) = a := by simpa [hs] using h
  exact h'

private lemma walk_support_last_eq {G : SimpleGraph ℕ} {a b x y : ℕ} {ys : List ℕ}
    (p : G.Walk a b) (hs : p.support = x :: y :: ys) :
    (y :: ys).getLast (List.cons_ne_nil y ys) = b := by
  have h := SimpleGraph.Walk.getLast_support p
  have h' : (x :: y :: ys).getLast (List.cons_ne_nil x _) = b := by simpa [hs] using h
  simpa using h'

private lemma list_tail_getLast {α : Type*} {l : List α} (hne : l ≠ []) (htne : l.tail ≠ []) :
    l.tail.getLast htne = l.getLast hne := by
  cases l with
  | nil => exact absurd rfl hne
  | cons _ tl =>
    cases tl with
    | nil => exact absurd rfl htne
    | cons _ _ => rfl

private lemma walk_support_tail_last_eq {G : SimpleGraph ℕ} {a b : ℕ}
    (p : G.Walk a b) (hne : p.support.tail ≠ []) :
    p.support.tail.getLast hne = b :=
  (list_tail_getLast (SimpleGraph.Walk.support_ne_nil p) hne).trans (SimpleGraph.Walk.getLast_support p)

private lemma walk_end_mem_support_tail {G : SimpleGraph ℕ} {a b : ℕ}
    (p : G.Walk a b) (hne : p.support.tail ≠ []) : b ∈ p.support.tail := by
  have hmem : p.support.tail.getLast hne ∈ p.support.tail := List.getLast_mem hne
  rwa [walk_support_tail_last_eq p hne] at hmem

private lemma walk_takeUntil_mem_dropLast {G : SimpleGraph ℕ} {a b x z : ℕ}
    (w : G.Walk a b) (hw : w.IsPath) (hx_dl : x ∈ w.support.dropLast)
    (hz : z ∈ (w.takeUntil x (List.mem_of_mem_dropLast hx_dl)).support) :
    z ∈ w.support.dropLast := by
  have hx_s : x ∈ w.support := List.mem_of_mem_dropLast hx_dl
  have hnd : w.support.Nodup := hw.support_nodup
  have hgl : w.support.getLast (SimpleGraph.Walk.support_ne_nil w) = b :=
    SimpleGraph.Walk.getLast_support w
  have hx_ne : x ≠ b := by
    have hnd' := hnd
    rw [← List.dropLast_append_getLast (SimpleGraph.Walk.support_ne_nil w), List.nodup_append] at hnd'
    intro h; exact hnd'.2.2 x hx_dl _ (List.mem_singleton_self _) (h.trans hgl.symm)
  have hdrop_ne : (w.dropUntil x hx_s).support.tail ≠ [] := by
    intro hnil
    have hls : (w.dropUntil x hx_s).support.length = (w.dropUntil x hx_s).length + 1 :=
      SimpleGraph.Walk.length_support _
    have hltail : (w.dropUntil x hx_s).support.tail.length = (w.dropUntil x hx_s).support.length - 1 :=
      List.length_tail
    rw [hnil] at hltail; simp at hltail
    have hlen0 : (w.dropUntil x hx_s).length = 0 := by omega
    exact hx_ne (SimpleGraph.Walk.eq_of_length_eq_zero hlen0)
  have hb_tail : b ∈ (w.dropUntil x hx_s).support.tail :=
    walk_end_mem_support_tail (w.dropUntil x hx_s) hdrop_ne
  have hsupp_app : (w.takeUntil x hx_s).support ++ (w.dropUntil x hx_s).support.tail = w.support := by
    rw [← SimpleGraph.Walk.support_append, SimpleGraph.Walk.take_spec w hx_s]
  rw [← hsupp_app] at hnd
  have hnd_app := List.nodup_append.mp hnd
  have hne_end : z ≠ b := fun h => hnd_app.2.2 z hz b hb_tail h
  have hz_w : z ∈ w.support := SimpleGraph.Walk.support_takeUntil_subset_support w hx_s hz
  rw [← List.dropLast_append_getLast (SimpleGraph.Walk.support_ne_nil w), List.mem_append, List.mem_singleton] at hz_w
  exact hz_w.resolve_right (fun h => hne_end (h.trans hgl))

/-- A connected subgraph `T` of `G.adj` on a subset `V ⊆ B` spanning `K ⊆ B` (`K.Nonempty`)
of minimum `V.card` and minimum edge count is a tree on `V` whose every leaf lies in `K`. -/
private lemma exists_min_steiner_tree {G : Graph} {B K : Finset ℕ}
    (hB_conn : G.IsConnectedSet B) (hKB : K ⊆ B) (hKne : K.Nonempty) :
    ∃ (V : Finset ℕ) (T : SimpleGraph ℕ),
      K ⊆ V ∧ V ⊆ B ∧
      (∀ u v, T.Adj u v → G.adj.Adj u v ∧ u ∈ V ∧ v ∈ V) ∧
      (T.induce (V : Set ℕ)).IsTree ∧
      (∀ x ∈ V, x ∉ K → 2 ≤ (V.filter fun y => T.Adj x y).card) := by
  -- Step 1: minimize `V.card` over subsets `K ⊆ V ⊆ B` such that `G.adj.induce V` is connected.
  have hexV : ∃ m : ℕ, ∃ V : Finset ℕ, K ⊆ V ∧ V ⊆ B ∧ G.IsConnectedSet V ∧ V.card = m :=
    ⟨B.card, B, hKB, Finset.Subset.rfl, hB_conn, rfl⟩
  let m₀ := Nat.find hexV
  obtain ⟨V, hKV, hVB, hVconn, hVcard⟩ := Nat.find_spec hexV
  have hVmin : ∀ V' : Finset ℕ, K ⊆ V' → V' ⊆ B → G.IsConnectedSet V' → V.card ≤ V'.card :=
    fun V' h1 h2 h3 => by rw [hVcard]; exact Nat.find_min' hexV ⟨V', h1, h2, h3, rfl⟩
  -- Step 2: take a spanning tree `T_ind` of `G.adj.induce V` (via `SimpleGraph.Connected.exists_isTree_le`!).
  obtain ⟨T_ind, hT_le, hT_tree⟩ := hVconn.exists_isTree_le
  -- Lift `T_ind` to a `SimpleGraph ℕ` supported on `V`.
  let T : SimpleGraph ℕ :=
    { Adj := fun u v => ∃ hu : u ∈ V, ∃ hv : v ∈ V, T_ind.Adj ⟨u, hu⟩ ⟨v, hv⟩
      symm := ⟨fun u v ⟨hu, hv, h⟩ => ⟨hv, hu, h.symm⟩⟩
      loopless := ⟨fun u ⟨hu, _, h⟩ => T_ind.loopless.irrefl ⟨u, hu⟩ h⟩ }
  have hT_sub : ∀ u v, T.Adj u v → G.adj.Adj u v ∧ u ∈ V ∧ v ∈ V := fun u v ⟨hu, hv, h⟩ =>
    ⟨hT_le h, hu, hv⟩
  have hT_ind_eq : T.induce (V : Set ℕ) = T_ind := by
    ext ⟨u, hu⟩ ⟨v, hv⟩
    simp only [SimpleGraph.induce_adj, T]
    exact ⟨fun ⟨_, _, h⟩ => h, fun h => ⟨hu, hv, h⟩⟩
  refine ⟨V, T, hKV, hVB, hT_sub, hT_ind_eq ▸ hT_tree, fun x hxV hxK => ?_⟩
  -- Suppose for contradiction that `x ∈ V \ K` has degree `≤ 1` in `T`.
  -- Deleting `x` from `T` keeps `V.erase x` connected in `T` (hence in `G`), contradicting `hVmin`!
  by_contra hlt2
  have hdeg_le : (V.filter fun y => T.Adj x y).card ≤ 1 := by
    have hlt' : (V.filter fun y => T.Adj x y).card < 2 := by
      convert Nat.lt_of_not_ge hlt2
    omega
  have hKV' : K ⊆ V.erase x := fun z hz => Finset.mem_erase.mpr ⟨fun h => hxK (h ▸ hz), hKV hz⟩
  have hV'_conn : G.IsConnectedSet (V.erase x) := by
    rcases hKne with ⟨k₀, hk₀⟩
    have : Nonempty ((V.erase x : Finset ℕ) : Set ℕ) := ⟨⟨k₀, hKV' hk₀⟩⟩
    refine ⟨fun a b => ?_⟩
    have haV : a.1 ∈ V := Finset.mem_of_mem_erase a.2
    have hbV : b.1 ∈ V := Finset.mem_of_mem_erase b.2
    obtain ⟨p⟩ := hT_tree.connected.preconnected ⟨a.1, haV⟩ ⟨b.1, hbV⟩
    let q := p.toPath
    -- `x` cannot be an internal vertex of the simple path `q` (that would give 2 distinct neighbors of `x` in `T`)!
    have hx_not_supp : (⟨x, hxV⟩ : (V : Set ℕ)) ∉ q.1.support := by
      intro hx_mem
      have hne_a : (⟨x, hxV⟩ : (V : Set ℕ)) ≠ ⟨a.1, haV⟩ := fun h => (Finset.mem_erase.mp a.2).1 (congrArg Subtype.val h).symm
      have hne_b : (⟨x, hxV⟩ : (V : Set ℕ)) ≠ ⟨b.1, hbV⟩ := fun h => (Finset.mem_erase.mp b.2).1 (congrArg Subtype.val h).symm
      obtain ⟨idx, hidx, hget⟩ := List.getElem_of_mem hx_mem
      have hidx_pos : 0 < idx := by
        by_contra h0; have h0' : idx = 0 := by omega
        subst h0'
        have hhead : q.1.support[0]'hidx = ⟨a.1, haV⟩ := by simp
        exact hne_a (hget.symm.trans hhead)
      have hidx_lt : idx + 1 < q.1.support.length := by
        by_contra hge
        have hlast : idx = q.1.support.length - 1 := by omega
        have hend : q.1.support[q.1.support.length - 1]'(by omega) = ⟨b.1, hbV⟩ := by
          rw [← List.getLast_eq_getElem q.1.support_ne_nil, SimpleGraph.Walk.getLast_support]
        exact hne_b (hget.symm.trans (hlast ▸ hend))
      let prev := q.1.support[idx - 1]'(by omega)
      let next := q.1.support[idx + 1]'hidx_lt
      have hchain := SimpleGraph.Walk.isChain_adj_support q.1
      have hadj1 : T_ind.Adj prev ⟨x, hxV⟩ := by
        have h1 := (List.isChain_iff_getElem.mp hchain) (idx - 1) (by omega)
        have hsub : idx - 1 + 1 = idx := by omega
        simpa [prev, hsub, hget] using h1
      have hadj2 : T_ind.Adj ⟨x, hxV⟩ next := by
        have h2 := (List.isChain_iff_getElem.mp hchain) idx hidx_lt
        simpa [next, hget] using h2
      have hne_pn : prev.1 ≠ next.1 := fun heq => by
        have hsub := Subtype.ext heq
        have hnd := q.2.support_nodup
        have := (List.Nodup.getElem_inj_iff hnd).mp hsub
        omega
      have hpair_sub : ({prev.1, next.1} : Finset ℕ) ⊆ V.filter fun y => T.Adj x y := by
        intro y hy
        simp only [Finset.mem_insert, Finset.mem_singleton] at hy
        rcases hy with rfl | rfl
        · exact Finset.mem_filter.mpr ⟨prev.2, hxV, prev.2, hadj1.symm⟩
        · exact Finset.mem_filter.mpr ⟨next.2, hxV, next.2, hadj2⟩
      have h2 := Finset.card_le_card hpair_sub
      rw [Finset.card_pair hne_pn] at h2; omega
    -- Now lift `q.1` into `G.adj.induce (V.erase x)`!
    suffices ∀ {u w : (V : Set ℕ)} (r : T_ind.Walk u w)
        (hnot : (⟨x, hxV⟩ : (V : Set ℕ)) ∉ r.support),
        (G.adj.induce (V.erase x : Set ℕ)).Reachable
          ⟨u.1, Finset.mem_erase.mpr ⟨fun h => hnot (by
            have hu : u = ⟨x, hxV⟩ := Subtype.ext h; exact hu ▸ r.start_mem_support), u.2⟩⟩
          ⟨w.1, Finset.mem_erase.mpr ⟨fun h => hnot (by
            have hw : w = ⟨x, hxV⟩ := Subtype.ext h; exact hw ▸ r.end_mem_support), w.2⟩⟩ by
      exact this q.1 hx_not_supp
    intro u w r
    induction r with
    | nil => intro _; exact SimpleGraph.Reachable.refl _
    | @cons u₁ u₂ u₃ hadj rest ih =>
      intro hnot
      have hu1_ne : u₁.1 ≠ x := fun h => hnot (by
        have : u₁ = ⟨x, hxV⟩ := Subtype.ext h
        rw [SimpleGraph.Walk.support_cons]; exact List.mem_cons.mpr (Or.inl this.symm))
      have hnot_rest : (⟨x, hxV⟩ : (V : Set ℕ)) ∉ rest.support :=
        fun hm => hnot (List.mem_cons_of_mem u₁ hm)
      have hu2_ne : u₂.1 ≠ x := fun h => hnot_rest (by
        have : u₂ = ⟨x, hxV⟩ := Subtype.ext h; exact this ▸ rest.start_mem_support)
      have hstep : (G.adj.induce (V.erase x : Set ℕ)).Adj
          ⟨u₁.1, Finset.mem_erase.mpr ⟨hu1_ne, u₁.2⟩⟩
          ⟨u₂.1, Finset.mem_erase.mpr ⟨hu2_ne, u₂.2⟩⟩ := hT_le hadj
      exact hstep.reachable.trans (ih hnot_rest)
  have hle := hVmin (V.erase x) hKV' (Finset.erase_subset x V |>.trans hVB) hV'_conn
  rw [Finset.card_erase_of_mem hxV] at hle
  have hpos : 0 < V.card := Finset.card_pos.mpr ⟨x, hxV⟩
  omega

/-- Suppressing all degree-2 vertices outside `K` in a tree `T` on `V ⊇ K` (whose every leaf lies
in `K`): yields the branch vertex set `S ⊆ V` (`K ⊆ S`, `|S| ≤ 2 * |K|`), a tree `TS` on `S`
(so `|E(TS)| = |S| - 1`), and for every edge `x ~ y` of `TS` a simple path in `T` between `x` and
`y` whose internal vertices lie in `V \ S`, with pairwise internally disjoint paths! -/
private lemma suppress_tree_deg2 {V K : Finset ℕ} {T : SimpleGraph ℕ}
    (hKV : K ⊆ V) (hKne : K.Nonempty)
    (hT_verts : ∀ u v, T.Adj u v → u ∈ V ∧ v ∈ V)
    (hT_tree : (T.induce (V : Set ℕ)).IsTree)
    (hleaves : ∀ x ∈ V, x ∉ K → 2 ≤ (V.filter fun y => T.Adj x y).card) :
    ∃ (S : Finset ℕ) (TS : SimpleGraph ℕ),
      K ⊆ S ∧ S ⊆ V ∧ S.card ≤ 2 * K.card ∧
      (∀ u v, TS.Adj u v → u ∈ S ∧ v ∈ S) ∧
      (TS.induce (S : Set ℕ)).IsTree ∧
      (∀ u v, TS.Adj u v →
        ∃ p : T.Walk u v, p.IsPath ∧
          (∀ z ∈ p.support, z ∈ V) ∧
          (∀ z ∈ p.support.tail.dropLast, z ∉ S) ∧
          (∀ a b, TS.Adj a b → s(a, b) ≠ s(u, v) →
            ∀ q : T.Walk a b, q.IsPath → (∀ z ∈ q.support.tail.dropLast, z ∉ S) →
              ∀ z ∈ p.support.tail.dropLast, z ∉ q.support.tail.dropLast)) := by
  let deg (x : ℕ) : ℕ := (V.filter fun y => T.Adj x y).card
  let S : Finset ℕ := V.filter fun x => x ∈ K ∨ 3 ≤ deg x
  have hKS : K ⊆ S := fun x hx => Finset.mem_filter.mpr ⟨hKV hx, Or.inl hx⟩
  have hSV : S ⊆ V := Finset.filter_subset _ _
  -- Bound `S.card ≤ 2 * K.card` via the tree handshaking lemma `∑_{x ∈ V} deg(x) = 2 * (|V| - 1)`!
  have hS_card : S.card ≤ 2 * K.card := by
    have hcard_Vcoe : Fintype.card (V : Set ℕ) = V.card :=
      Fintype.card_ofFinset V fun _ => Iff.rfl
    have hhandshake : ∑ x ∈ V, deg x = 2 * (V.card - 1) := by
      have hh := SimpleGraph.sum_degrees_eq_twice_card_edges (T.induce (V : Set ℕ))
      have hdeg_eq : ∀ x : (V : Set ℕ), (T.induce (V : Set ℕ)).degree x = deg x.1 := fun x => by
        rw [SimpleGraph.degree, SimpleGraph.neighborFinset]
        refine Finset.card_bij (fun y _ => y.1) ?_ ?_ ?_
        · intro y hy
          rw [Set.mem_toFinset, SimpleGraph.mem_neighborSet] at hy
          exact Finset.mem_filter.mpr ⟨y.2, hy⟩
        · intro a _ b _ h; exact Subtype.ext h
        · intro y hy
          rcases Finset.mem_filter.mp hy with ⟨hyV, hadj⟩
          exact ⟨⟨y, hyV⟩, Set.mem_toFinset.mpr hadj, rfl⟩
      have hsum_eq : ∑ x : (V : Set ℕ), (T.induce (V : Set ℕ)).degree x = ∑ x ∈ V, deg x := by
        calc ∑ x : (V : Set ℕ), (T.induce (V : Set ℕ)).degree x
            = ∑ x : (V : Set ℕ), deg x.1 := Finset.sum_congr rfl fun x _ => hdeg_eq x
          _ = ∑ x ∈ V, deg x := by convert Finset.sum_coe_sort V deg
      rw [← hsum_eq, hh]
      have h1 : (T.induce (V : Set ℕ)).edgeFinset.card = V.card - 1 := by
        have := SimpleGraph.IsTree.card_edgeFinset hT_tree; rw [hcard_Vcoe] at this; omega
      rw [h1]
    -- Partition `V` into `K`, `S \ K` (deg ≥ 3), and `V \ S` (deg ≥ 2)!
    have hdeg_SK : ∀ x ∈ S \ K, 3 ≤ deg x := fun x hx => by
      obtain ⟨hxS, hxK⟩ := Finset.mem_sdiff.mp hx
      exact (Finset.mem_filter.mp hxS).2.resolve_left hxK
    have hdeg_VS : ∀ x ∈ V \ S, 2 ≤ deg x := fun x hx => by
      obtain ⟨hxV, hxS⟩ := Finset.mem_sdiff.mp hx
      have hxK : x ∉ K := fun h => hxS (hKS h)
      exact hleaves x hxV hxK
    have hdeg_K : ∀ x ∈ K, 1 ≤ deg x ∨ V.card = 1 := fun x hx => by
      by_cases h1 : V.card = 1
      · exact Or.inr h1
      · left
        have hex : ∃ y ∈ V, y ≠ x := by
          have : 1 < V.card := by
            have := Finset.card_pos.mpr ⟨x, hKV hx⟩; omega
          obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp this
          by_cases hax : a = x
          · exact ⟨b, hb, hax ▸ hab.symm⟩
          · exact ⟨a, ha, hax⟩
        rcases hex with ⟨y, hy, hyx⟩
        obtain ⟨p⟩ := hT_tree.connected.preconnected ⟨x, hKV hx⟩ ⟨y, hy⟩
        cases p with
        | nil => exact absurd rfl hyx
        | @cons _ z _ hxz _ => exact Finset.card_pos.mpr ⟨z.1, Finset.mem_filter.mpr ⟨z.2, hxz⟩⟩
    by_cases hV1 : V.card ≤ 1
    · have h1 := Finset.card_le_card hSV
      have h2 := Finset.card_pos.mpr hKne; omega
    · have hdeg_K1 : ∀ x ∈ K, 1 ≤ deg x := fun x hx => (hdeg_K x hx).resolve_right (by omega)
      have hdisj1 : Disjoint K (S \ K) := disjoint_sdiff_self_right
      have hdisj2 : Disjoint S (V \ S) := disjoint_sdiff_self_right
      have hu1 : K ∪ (S \ K) = S := Finset.union_sdiff_of_subset hKS
      have hu2 : S ∪ (V \ S) = V := Finset.union_sdiff_of_subset hSV
      have hsum_split : ∑ x ∈ V, deg x = (∑ x ∈ K, deg x) + (∑ x ∈ S \ K, deg x) + (∑ x ∈ V \ S, deg x) := by
        calc ∑ x ∈ V, deg x = ∑ x ∈ S ∪ (V \ S), deg x := by rw [hu2]
          _ = (∑ x ∈ S, deg x) + (∑ x ∈ V \ S, deg x) := Finset.sum_union hdisj2
          _ = (∑ x ∈ K ∪ (S \ K), deg x) + (∑ x ∈ V \ S, deg x) := by rw [hu1]
          _ = (∑ x ∈ K, deg x) + (∑ x ∈ S \ K, deg x) + (∑ x ∈ V \ S, deg x) := by rw [Finset.sum_union hdisj1]
      have h1 : K.card ≤ ∑ x ∈ K, deg x := by
        calc K.card = ∑ _ ∈ K, 1 := by simp
          _ ≤ ∑ x ∈ K, deg x := Finset.sum_le_sum hdeg_K1
      have h2 : 3 * (S \ K).card ≤ ∑ x ∈ S \ K, deg x := by
        calc 3 * (S \ K).card = ∑ _ ∈ S \ K, 3 := by simp [Nat.mul_comm]
          _ ≤ ∑ x ∈ S \ K, deg x := Finset.sum_le_sum hdeg_SK
      have h3 : 2 * (V \ S).card ≤ ∑ x ∈ V \ S, deg x := by
        calc 2 * (V \ S).card = ∑ _ ∈ V \ S, 2 := by simp [Nat.mul_comm]
          _ ≤ ∑ x ∈ V \ S, deg x := Finset.sum_le_sum hdeg_VS
      have hcard_S : S.card = K.card + (S \ K).card := by
        calc S.card = (K ∪ (S \ K)).card := by rw [hu1]
          _ = K.card + (S \ K).card := Finset.card_union_of_disjoint hdisj1
      have hcard_V : V.card = K.card + (S \ K).card + (V \ S).card := by
        calc V.card = (S ∪ (V \ S)).card := by rw [hu2]
          _ = S.card + (V \ S).card := Finset.card_union_of_disjoint hdisj2
          _ = K.card + (S \ K).card + (V \ S).card := by rw [hcard_S]
      omega
  -- Define `TS`: two distinct vertices `u, v ∈ S` are adjacent in `TS` iff the unique path between
  -- `u` and `v` in `T` has no internal vertices in `S`!
  let TS : SimpleGraph ℕ :=
    { Adj := fun u v =>
        u ≠ v ∧ u ∈ S ∧ v ∈ S ∧
        ∃ p : T.Walk u v, p.IsPath ∧ ∀ z ∈ p.support.tail.dropLast, z ∉ S
      symm := ⟨fun u v ⟨hne, hu, hv, p, hp, hint⟩ => by
        refine ⟨hne.symm, hv, hu, p.reverse, hp.reverse, fun z hz => ?_⟩
        -- `p.reverse.support.tail.dropLast = p.support.tail.dropLast.reverse`
        have hsub : z ∈ p.support.tail.dropLast := by
          have hz_supp : z ∈ p.support := by
            rw [← List.mem_reverse, ← SimpleGraph.Walk.support_reverse]
            exact List.mem_of_mem_tail (List.mem_of_mem_dropLast hz)
          have hne_end : z ≠ u ∧ z ≠ v := by
            have hnd := hp.reverse.support_nodup
            have hne_s : p.reverse.support ≠ [] := SimpleGraph.Walk.support_ne_nil _
            cases hs : p.reverse.support with
            | nil => exact absurd hs hne_s
            | cons a as =>
              rw [hs] at hz hnd
              have ha : a = v := walk_support_head_eq p.reverse hs
              have hnot_a : z ≠ a := by
                rw [List.nodup_cons] at hnd
                intro h; subst h; exact hnd.1 (List.mem_of_mem_dropLast hz)
              have hnot_last : z ≠ u := by
                cases has : as with
                | nil => rw [has] at hz; simp at hz
                | cons b bs =>
                  rw [has] at hz hnd
                  have hlast : (b :: bs).getLast (List.cons_ne_nil _ _) = u :=
                    walk_support_last_eq p.reverse (hs.trans (congrArg (a :: ·) has))
                  have hsplit := (List.dropLast_append_getLast (List.cons_ne_nil b bs)).symm
                  rw [List.nodup_cons] at hnd
                  have hnd2 := hnd.2
                  rw [hsplit, List.nodup_append] at hnd2
                  intro h; exact hnd2.2.2 z hz _ (List.mem_singleton_self _) (h.trans hlast.symm)
              exact ⟨hnot_last, ha ▸ hnot_a⟩
          cases hs : p.support with
          | nil => exact absurd hs (SimpleGraph.Walk.support_ne_nil p)
          | cons a as =>
            rw [hs] at hz_supp
            have ha : a = u := walk_support_head_eq p hs
            rcases List.mem_cons.mp hz_supp with rfl | hzas
            · exact absurd ha hne_end.1
            · cases has : as with
              | nil => rw [has] at hzas; simp at hzas
              | cons b bs =>
                rw [has] at hzas
                have hsplit := (List.dropLast_append_getLast (List.cons_ne_nil b bs)).symm
                have hlast : (b :: bs).getLast (List.cons_ne_nil _ _) = v :=
                  walk_support_last_eq p (hs.trans (congrArg (a :: ·) has))
                rw [hsplit, List.mem_append, List.mem_singleton] at hzas
                exact hzas.resolve_right (hlast ▸ hne_end.2)
        exact hint z hsub⟩
      loopless := ⟨fun _ ⟨h, _⟩ => h rfl⟩ }
  -- Uniqueness of simple paths in `T` (from `hT_tree.existsUnique_path`)!
  have hT_unique_path : ∀ {u v : ℕ} (hu : u ∈ V) (hv : v ∈ V)
      (p q : T.Walk u v), p.IsPath → q.IsPath → p = q := by
    intro u v hu hv p q hp hq
    -- Lift `p, q` to `(T.induce V).Walk ⟨u, hu⟩ ⟨v, hv⟩`.
    let liftW : ∀ {a b : ℕ} (w : T.Walk a b) (ha : a ∈ V) (hb : b ∈ V),
        (T.induce (V : Set ℕ)).Walk ⟨a, ha⟩ ⟨b, hb⟩ := fun w => by
      induction w with
      | nil => intro ha hb; exact SimpleGraph.Walk.nil
      | @cons a c b hac rest ih =>
        intro ha hb
        have hc : c ∈ V := (hT_verts a c hac).2
        exact SimpleGraph.Walk.cons (show (T.induce (V : Set ℕ)).Adj ⟨a, ha⟩ ⟨c, hc⟩ from hac) (ih hc hb)
    have hlift_supp : ∀ {a b : ℕ} (w : T.Walk a b) (ha : a ∈ V) (hb : b ∈ V),
        (liftW w ha hb).support.map Subtype.val = w.support := by
      intro a b w; induction w with
      | nil => intro _ _; rfl
      | @cons a c b hac rest ih =>
        intro ha hb; simp [liftW, ih (hT_verts a c hac).2 hb]
    have hlift_path : ∀ {a b : ℕ} (w : T.Walk a b) (ha : a ∈ V) (hb : b ∈ V),
        w.IsPath → (liftW w ha hb).IsPath := fun w ha hb hw => by
      rw [SimpleGraph.Walk.isPath_def] at hw ⊢
      exact List.Nodup.of_map Subtype.val (by rw [hlift_supp]; exact hw)
    have heq := (hT_tree.existsUnique_path ⟨u, hu⟩ ⟨v, hv⟩).unique
      (hlift_path p hu hv hp) (hlift_path q hu hv hq)
    have hsupp_eq : p.support = q.support := by
      rw [← hlift_supp p hu hv, ← hlift_supp q hu hv, heq]
    exact SimpleGraph.Walk.ext_support hsupp_eq
  -- Every vertex `z ∈ V \ S` has degree EXACTLY 2 in `T`!
  have hdeg2 : ∀ z ∈ V, z ∉ S → deg z = 2 := fun z hzV hzS => by
    have hzK : z ∉ K := fun h => hzS (hKS h)
    have hge : 2 ≤ deg z := hleaves z hzV hzK
    have hlt : ¬ 3 ≤ deg z := fun h => hzS (Finset.mem_filter.mpr ⟨hzV, Or.inr h⟩)
    omega
  -- Helper: any walk in `T` between two vertices of `S` decomposes into a walk in `TS.induce S`!
  have hTS_conn : (TS.induce (S : Set ℕ)).Connected := by
    rcases hKne with ⟨k₀, hk₀⟩
    have : Nonempty (S : Set ℕ) := ⟨⟨k₀, hKS hk₀⟩⟩
    refine ⟨fun a b => ?_⟩
    obtain ⟨p_ind⟩ := hT_tree.connected.preconnected ⟨a.1, hSV a.2⟩ ⟨b.1, hSV b.2⟩
    let p := p_ind.toPath.1.map (SimpleGraph.Embedding.induce (V : Set ℕ) (G := T)).toHom
    have hp_path : p.IsPath := p_ind.toPath.2.map (Subtype.val_injective)
    -- Strong induction on `p.length`!
    suffices ∀ (n : ℕ) {u v : (S : Set ℕ)} (r : T.Walk u.1 v.1),
        r.IsPath → r.length ≤ n → (TS.induce (S : Set ℕ)).Reachable u v from
      this p.length p hp_path le_rfl
    intro n
    induction n with
    | zero =>
      intro u v r _ hlen
      have hlen0 : r.length = 0 := by omega
      have huv : u = v := Subtype.ext (SimpleGraph.Walk.eq_of_length_eq_zero hlen0)
      subst huv; exact SimpleGraph.Reachable.refl u
    | succ n ih =>
      intro u v r hr hlen
      by_cases huv : u = v
      · subst huv; exact SimpleGraph.Reachable.refl u
      · by_cases hint : ∀ z ∈ r.support.tail.dropLast, z ∉ S
        · have hadj : (TS.induce (S : Set ℕ)).Adj u v :=
            ⟨fun h => huv (Subtype.ext h), u.2, v.2, r, hr, hint⟩
          exact hadj.reachable
        · push Not at hint
          rcases hint with ⟨z, hz_int, hzS⟩
          have hz_supp : z ∈ r.support := List.mem_of_mem_tail (List.mem_of_mem_dropLast hz_int)
          let r₁ := r.takeUntil z hz_supp
          let r₂ := r.dropUntil z hz_supp
          have hr_app : r₁.append r₂ = r := SimpleGraph.Walk.take_spec r hz_supp
          have hr₁_path : r₁.IsPath := hr.takeUntil hz_supp
          have hr₂_path : r₂.IsPath := hr.dropUntil hz_supp
          have hne_u : z ≠ u.1 := by
            have hnd := hr.support_nodup
            cases hs : r.support with
            | nil => exact absurd hs (SimpleGraph.Walk.support_ne_nil r)
            | cons a as =>
              rw [hs] at hz_int hnd
              have ha : a = u.1 := walk_support_head_eq r hs
              rw [List.nodup_cons] at hnd
              intro h; exact hnd.1 (ha ▸ h ▸ List.mem_of_mem_dropLast hz_int)
          have hne_v : z ≠ v.1 := by
            have hnd := hr.support_nodup
            cases hs : r.support with
            | nil => exact absurd hs (SimpleGraph.Walk.support_ne_nil r)
            | cons a as =>
              cases has : as with
              | nil => rw [hs, has] at hz_int; simp at hz_int
              | cons b bs =>
                rw [hs, has] at hz_int hnd
                have hlast : (b :: bs).getLast (List.cons_ne_nil _ _) = v.1 :=
                  walk_support_last_eq r (hs.trans (congrArg (a :: ·) has))
                have hsplit := (List.dropLast_append_getLast (List.cons_ne_nil b bs)).symm
                rw [List.nodup_cons] at hnd
                have hnd2 := hnd.2
                rw [hsplit, List.nodup_append] at hnd2
                intro h; exact hnd2.2.2 z hz_int _ (List.mem_singleton_self _) (h.trans hlast.symm)
          have hl1_pos : 0 < r₁.length := by
            by_contra h0
            have h0' : r₁.length = 0 := by omega
            exact hne_u (SimpleGraph.Walk.eq_of_length_eq_zero h0').symm
          have hl2_pos : 0 < r₂.length := by
            by_contra h0
            have h0' : r₂.length = 0 := by omega
            exact hne_v (SimpleGraph.Walk.eq_of_length_eq_zero h0')
          have hl_sum : r₁.length + r₂.length = r.length := by
            rw [← SimpleGraph.Walk.length_append, hr_app]
          exact (ih (u := u) (v := ⟨z, hzS⟩) r₁ hr₁_path (by omega)).trans
            (ih (u := ⟨z, hzS⟩) (v := v) r₂ hr₂_path (by omega))
  -- Internally disjointness of `TS`-edge paths in `T` (because every internal vertex has degree 2 in `T`!)
  have hTS_intern_disj : ∀ (u v a b : ℕ) (huv : TS.Adj u v) (hab : TS.Adj a b),
      s(a, b) ≠ s(u, v) →
      ∀ (p : T.Walk u v) (hp : p.IsPath) (hp_int : ∀ z ∈ p.support.tail.dropLast, z ∉ S)
        (q : T.Walk a b) (hq : q.IsPath) (hq_int : ∀ z ∈ q.support.tail.dropLast, z ∉ S),
        ∀ z ∈ p.support.tail.dropLast, z ∉ q.support.tail.dropLast := by
    intro u v a b huv hab hne_e p hp hp_int q hq hq_int z hzp hzq
    -- Since every vertex in `V \ S` has degree 2 in `T`, any simple path starting in `S` and
    -- entering `z ∈ V \ S` is uniquely forced along the maximal degree-2 chain containing `z`!
    -- Even simpler: in the tree `T`, the unique simple path from `u` to `v` passes through `z`,
    -- and the unique simple path from `a` to `b` passes through `z`. Since `deg_T(z) = 2`, the
    -- two edges incident to `z` on `p` are the EXACT SAME two edges incident to `z` on `q`!
    -- Therefore walking from `z` in both directions along `p` and along `q` until hitting `S`
    -- MUST trace the exact same vertices and reach the same two endpoints `{u, v} = {a, b}`!
    have hwalk_det : ∀ {x y₁ y₂ : ℕ} (w₁ : T.Walk x y₁) (w₂ : T.Walk x y₂),
        w₁.IsPath → w₂.IsPath → y₁ ∈ S → y₂ ∈ S →
        (∀ t ∈ w₁.support.dropLast, t ∉ S) →
        (∀ t ∈ w₂.support.dropLast, t ∉ S) →
        -- First step agrees:
        (∃ (c : ℕ) (h1 : T.Adj x c) (r1 : T.Walk c y₁) (r2 : T.Walk c y₂),
          w₁ = SimpleGraph.Walk.cons h1 r1 ∧ w₂ = SimpleGraph.Walk.cons h1 r2) →
        y₁ = y₂ := by
      -- Strong induction on `w₁.length`!
      intro x y₁ y₂ w₁ w₂
      suffices ∀ (m : ℕ) {x y₁ y₂ : ℕ} (w₁ : T.Walk x y₁) (w₂ : T.Walk x y₂),
          w₁.length ≤ m → w₁.IsPath → w₂.IsPath → y₁ ∈ S → y₂ ∈ S →
          (∀ t ∈ w₁.support.dropLast, t ∉ S) → (∀ t ∈ w₂.support.dropLast, t ∉ S) →
          (∃ (c : ℕ) (h1 : T.Adj x c) (r1 : T.Walk c y₁) (r2 : T.Walk c y₂),
            w₁ = SimpleGraph.Walk.cons h1 r1 ∧ w₂ = SimpleGraph.Walk.cons h1 r2) →
          y₁ = y₂ from this w₁.length w₁ w₂ le_rfl
      intro m
      induction m with
      | zero =>
        intro x y₁ y₂ w₁ _ hlen _ _ _ _ _ _ ⟨_, _, _, _, hw1, _⟩
        rw [hw1] at hlen; simp at hlen
      | succ m ih =>
        intro x y₁ y₂ w₁ w₂ hlen hw1 hw2 hy1 hy2 hint1 hint2 ⟨c, hxc, r1, r2, h1eq, h2eq⟩
        subst h1eq; subst h2eq
        by_cases hcS : c ∈ S
        · -- Then `r1` and `r2` must both be `nil`, else `c ∈ dropLast`, contradicting `hint1` / `hint2`!
          have hr1_nil : c = y₁ := by
            cases r1 with
            | nil => rfl
            | @cons _ d _ hcd r1' =>
              exfalso
              refine hint1 c ?_ hcS
              rw [SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_cons,
                List.dropLast_cons_of_ne_nil (List.cons_ne_nil _ _),
                List.dropLast_cons_of_ne_nil (SimpleGraph.Walk.support_ne_nil _)]
              exact List.mem_cons_of_mem _ List.mem_cons_self
          have hr2_nil : c = y₂ := by
            cases r2 with
            | nil => rfl
            | @cons _ d _ hcd r2' =>
              exfalso
              refine hint2 c ?_ hcS
              rw [SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_cons,
                List.dropLast_cons_of_ne_nil (List.cons_ne_nil _ _),
                List.dropLast_cons_of_ne_nil (SimpleGraph.Walk.support_ne_nil _)]
              exact List.mem_cons_of_mem _ List.mem_cons_self
          exact hr1_nil.symm.trans hr2_nil
        · -- `c ∉ S` and `c ∈ V`, so `deg c = 2`! Its two neighbors in `T` are `x` and one unique other vertex `d`!
          have hcV : c ∈ V := (hT_verts x c hxc).2
          have hxV : x ∈ V := (hT_verts x c hxc).1
          cases hr1 : r1 with
          | nil => exact absurd hy1 hcS
          | @cons _ d₁ _ hcd1 r1' =>
            cases hr2 : r2 with
            | nil => exact absurd hy2 hcS
            | @cons _ d₂ _ hcd2 r2' =>
              have hd1_ne_x : d₁ ≠ x := by
                have hnd := hw1.support_nodup; rw [hr1] at hnd
                simp only [SimpleGraph.Walk.support_cons, List.nodup_cons, List.mem_cons] at hnd
                intro h; exact hnd.1 (Or.inr (h ▸ r1'.start_mem_support))
              have hd2_ne_x : d₂ ≠ x := by
                have hnd := hw2.support_nodup; rw [hr2] at hnd
                simp only [SimpleGraph.Walk.support_cons, List.nodup_cons, List.mem_cons] at hnd
                intro h; exact hnd.1 (Or.inr (h ▸ r2'.start_mem_support))
              have hd12 : d₁ = d₂ := by
                by_contra hne
                have h3 : ({x, d₁, d₂} : Finset ℕ) ⊆ V.filter fun y => T.Adj c y := by
                  intro t ht; simp only [Finset.mem_insert, Finset.mem_singleton] at ht
                  rcases ht with ht | ht | ht
                  · rw [ht]; exact Finset.mem_filter.mpr ⟨hxV, hxc.symm⟩
                  · rw [ht]; exact Finset.mem_filter.mpr ⟨(hT_verts c d₁ hcd1).2, hcd1⟩
                  · rw [ht]; exact Finset.mem_filter.mpr ⟨(hT_verts c d₂ hcd2).2, hcd2⟩
                have hc3 := Finset.card_le_card h3
                rw [Finset.card_insert_of_notMem (by simp [hd1_ne_x.symm, hd2_ne_x.symm]),
                    Finset.card_pair hne] at hc3
                have hdegc : (V.filter fun y => T.Adj c y).card = 2 := hdeg2 c hcV hcS
                omega
              rcases hd12 with rfl
              have hw1' : (SimpleGraph.Walk.cons hcd1 r1').IsPath := by
                rw [← hr1]; exact hw1.of_cons
              have hw2' : (SimpleGraph.Walk.cons hcd2 r2').IsPath := by
                rw [← hr2]; exact hw2.of_cons
              have hlen' : (SimpleGraph.Walk.cons hcd1 r1').length ≤ m := by
                rw [hr1] at hlen; simp only [SimpleGraph.Walk.length_cons] at hlen ⊢; omega
              refine ih (SimpleGraph.Walk.cons hcd1 r1') (SimpleGraph.Walk.cons hcd2 r2')
                hlen' hw1' hw2' hy1 hy2
                (fun t ht => hint1 t (by
                  rw [hr1, SimpleGraph.Walk.support_cons,
                    List.dropLast_cons_of_ne_nil (SimpleGraph.Walk.support_ne_nil _)]
                  exact List.mem_cons_of_mem x ht))
                (fun t ht => hint2 t (by
                  rw [hr2, SimpleGraph.Walk.support_cons,
                    List.dropLast_cons_of_ne_nil (SimpleGraph.Walk.support_ne_nil _)]
                  exact List.mem_cons_of_mem x ht))
                ⟨d₁, hcd1, r1', r2', rfl, rfl⟩
    -- Split `p` and `q` at `z` into two halves each: `p1 : z -> u`, `p2 : z -> v`, `q1 : z -> a`, `q2 : z -> b`.
    have hz_p : z ∈ p.support := List.mem_of_mem_tail (List.mem_of_mem_dropLast hzp)
    have hz_q : z ∈ q.support := List.mem_of_mem_tail (List.mem_of_mem_dropLast hzq)
    have hz_notS : z ∉ S := hp_int z hzp
    let pL := (p.takeUntil z hz_p).reverse
    let pR := p.dropUntil z hz_p
    let qL := (q.takeUntil z hz_q).reverse
    let qR := q.dropUntil z hz_q
    have hpL_path : pL.IsPath := (hp.takeUntil hz_p).reverse
    have hpR_path : pR.IsPath := hp.dropUntil hz_p
    have hqL_path : qL.IsPath := (hq.takeUntil hz_q).reverse
    have hqR_path : qR.IsPath := hq.dropUntil hz_q
    have hdrop_notS : ∀ {x y : ℕ} (w : T.Walk x y) (hw : w.IsPath)
        (hw_int : ∀ t ∈ w.support.tail.dropLast, t ∉ S) (hyS : y ∈ S) (hxS : x ∈ S)
        (hzw : z ∈ w.support.tail.dropLast),
        (∀ t ∈ (w.takeUntil z (List.mem_of_mem_tail (List.mem_of_mem_dropLast hzw))).reverse.support.dropLast, t ∉ S) ∧
        (∀ t ∈ (w.dropUntil z (List.mem_of_mem_tail (List.mem_of_mem_dropLast hzw))).support.dropLast, t ∉ S) := by
      intro x y w hw hw_int _ _ hzw
      have hz_s : z ∈ w.support := List.mem_of_mem_tail (List.mem_of_mem_dropLast hzw)
      have hspec := SimpleGraph.Walk.take_spec w hz_s
      have hsupp_app : (w.takeUntil z hz_s).support ++ (w.dropUntil z hz_s).support.tail = w.support := by
        rw [← SimpleGraph.Walk.support_append, hspec]
      refine ⟨fun t ht => ?_, fun t ht => ?_⟩
      · -- `t` is in `(takeUntil z).reverse.support.dropLast`, i.e., `t ∈ (takeUntil z).support.tail`, hence `t ≠ x` and `t ≠ y`!
        have ht_in : t ∈ (w.takeUntil z hz_s).support := by
          rw [← List.mem_reverse, ← SimpleGraph.Walk.support_reverse]; exact List.mem_of_mem_dropLast ht
        have ht_w : t ∈ w.support := by rw [← hsupp_app]; exact List.mem_append_left _ ht_in
        have ht_ne_x : t ≠ x := by
          have hnd := (hw.takeUntil hz_s).reverse.support_nodup
          have hlast : (w.takeUntil z hz_s).reverse.support.getLast (SimpleGraph.Walk.support_ne_nil _) = x :=
            SimpleGraph.Walk.getLast_support _
          have hsp := (List.dropLast_append_getLast (SimpleGraph.Walk.support_ne_nil (w.takeUntil z hz_s).reverse)).symm
          rw [hsp, List.nodup_append] at hnd
          intro h; exact hnd.2.2 t ht _ (List.mem_singleton_self _) (h.trans hlast.symm)
        have ht_ne_y : t ≠ y := by
          have hnd := hw.support_nodup
          have hlast : w.support.getLast (SimpleGraph.Walk.support_ne_nil _) = y :=
            SimpleGraph.Walk.getLast_support _
          have hdrop_ne : (w.dropUntil z hz_s).support.tail ≠ [] := by
            intro hnil
            have hlen0 : (w.dropUntil z hz_s).length = 0 := by
              have hls : (w.dropUntil z hz_s).support.length = (w.dropUntil z hz_s).length + 1 :=
                SimpleGraph.Walk.length_support _
              have hltail : (w.dropUntil z hz_s).support.tail.length = (w.dropUntil z hz_s).support.length - 1 :=
                List.length_tail
              rw [hnil] at hltail; simp at hltail; omega
            have hzy : z = y := SimpleGraph.Walk.eq_of_length_eq_zero hlen0
            cases hs : w.support with
            | nil => exact absurd hs (SimpleGraph.Walk.support_ne_nil _)
            | cons aa as =>
              cases has : as with
              | nil => rw [hs, has] at hzw; simp at hzw
              | cons bb bs =>
                rw [hs, has] at hzw hnd
                have hgl := walk_support_last_eq w (hs.trans (congrArg (aa :: ·) has))
                rw [List.nodup_cons] at hnd
                have hnd2 := hnd.2
                rw [← List.dropLast_append_getLast (List.cons_ne_nil bb bs), List.nodup_append] at hnd2
                exact hnd2.2.2 z hzw _ (List.mem_singleton_self _) (hzy.trans hgl.symm)
          have hnd_app := List.nodup_append.mp (hsupp_app ▸ hnd)
          have hy_tail : y ∈ (w.dropUntil z hz_s).support.tail :=
            walk_end_mem_support_tail (w.dropUntil z hz_s) hdrop_ne
          intro h; exact hnd_app.2.2 t ht_in y hy_tail h
        -- Since `t ∈ w.support`, `t ≠ x`, `t ≠ y`, `t ∈ w.support.tail.dropLast`!
        apply hw_int t
        cases hs : w.support with
        | nil => exact absurd hs (SimpleGraph.Walk.support_ne_nil _)
        | cons aa as =>
          have haa : aa = x := walk_support_head_eq w hs
          rw [hs] at ht_w
          rcases List.mem_cons.mp ht_w with rfl | htas
          · exact absurd haa ht_ne_x
          · cases has : as with
            | nil => rw [has] at htas; simp at htas
            | cons bb bs =>
              rw [has] at htas
              have hgl : (bb :: bs).getLast (List.cons_ne_nil _ _) = y :=
                walk_support_last_eq w (hs.trans (congrArg (aa :: ·) has))
              rw [← List.dropLast_append_getLast (List.cons_ne_nil bb bs), List.mem_append, List.mem_singleton] at htas
              exact htas.resolve_right (hgl ▸ ht_ne_y)
      · -- `t ∈ (dropUntil z).support.dropLast`
        have ht_in : t ∈ (w.dropUntil z hz_s).support := List.mem_of_mem_dropLast ht
        have ht_w : t ∈ w.support := by
          cases hds : (w.dropUntil z hz_s).support with
          | nil => exact absurd hds (SimpleGraph.Walk.support_ne_nil _)
          | cons aa as =>
            have haa : aa = z := walk_support_head_eq (w.dropUntil z hz_s) hds
            rw [hds] at ht_in
            rcases List.mem_cons.mp ht_in with rfl | htas
            · exact haa ▸ hz_s
            · rw [← hsupp_app]; exact List.mem_append_right _ (by rw [hds]; exact htas)
        have ht_ne_y : t ≠ y := by
          have hnd := (hw.dropUntil hz_s).support_nodup
          have hlast : (w.dropUntil z hz_s).support.getLast (SimpleGraph.Walk.support_ne_nil _) = y :=
            SimpleGraph.Walk.getLast_support _
          rw [← List.dropLast_append_getLast (SimpleGraph.Walk.support_ne_nil _), List.nodup_append] at hnd
          intro h; exact hnd.2.2 t ht _ (List.mem_singleton_self _) (h.trans hlast.symm)
        have ht_ne_x : t ≠ x := by
          by_cases htz : t = z
          · subst htz
            have hnd := hw.support_nodup
            cases hs : w.support with
            | nil => exact absurd hs (SimpleGraph.Walk.support_ne_nil _)
            | cons aa as =>
              rw [hs] at hzw hnd
              have haa : aa = x := walk_support_head_eq w hs
              rw [List.nodup_cons] at hnd
              intro h; exact hnd.1 (haa ▸ h ▸ List.mem_of_mem_dropLast hzw)
          · have ht_tail : t ∈ (w.dropUntil z hz_s).support.tail := by
              cases hds : (w.dropUntil z hz_s).support with
              | nil => exact absurd hds (SimpleGraph.Walk.support_ne_nil _)
              | cons aa as =>
                have haa : aa = z := walk_support_head_eq (w.dropUntil z hz_s) hds
                rw [hds] at ht_in
                exact (List.mem_cons.mp ht_in).resolve_left (haa ▸ htz)
            have hnd_app := List.nodup_append.mp (hsupp_app ▸ hw.support_nodup)
            intro h
            exact hnd_app.2.2 x (SimpleGraph.Walk.start_mem_support _) t ht_tail h.symm
        apply hw_int t
        cases hs : w.support with
        | nil => exact absurd hs (SimpleGraph.Walk.support_ne_nil _)
        | cons aa as =>
          have haa : aa = x := walk_support_head_eq w hs
          rw [hs] at ht_w
          rcases List.mem_cons.mp ht_w with rfl | htas
          · exact absurd haa ht_ne_x
          · cases has : as with
            | nil => rw [has] at htas; simp at htas
            | cons bb bs =>
              rw [has] at htas
              have hgl : (bb :: bs).getLast (List.cons_ne_nil _ _) = y :=
                walk_support_last_eq w (hs.trans (congrArg (aa :: ·) has))
              rw [← List.dropLast_append_getLast (List.cons_ne_nil bb bs), List.mem_append, List.mem_singleton] at htas
              exact htas.resolve_right (hgl ▸ ht_ne_y)
    obtain ⟨hpL_ns, hpR_ns⟩ := hdrop_notS p hp hp_int huv.2.2.1 huv.2.1 hzp
    obtain ⟨hqL_ns, hqR_ns⟩ := hdrop_notS q hq hq_int hab.2.2.1 hab.2.1 hzq
    cases hpL : pL with
    | nil => exact absurd huv.2.1 hz_notS
    | @cons _ p1 _ hzp1 pL' =>
      cases hpR : pR with
      | nil => exact absurd huv.2.2.1 hz_notS
      | @cons _ p2 _ hzp2 pR' =>
        cases hqL : qL with
        | nil => exact absurd hab.2.1 hz_notS
        | @cons _ q1 _ hzq1 qL' =>
          cases hqR : qR with
          | nil => exact absurd hab.2.2.1 hz_notS
          | @cons _ q2 _ hzq2 qR' =>
            have hp12 : p1 ≠ p2 := by
              have hspec := SimpleGraph.Walk.take_spec p hz_p
              have hnd := hp.support_nodup
              rw [← hspec, SimpleGraph.Walk.support_append] at hnd
              have hnd_app := List.nodup_append.mp hnd
              have hp1_in : p1 ∈ (p.takeUntil z hz_p).support := by
                rw [← List.mem_reverse, ← SimpleGraph.Walk.support_reverse]
                change p1 ∈ pL.support; rw [hpL]; simp
              have hp2_in : p2 ∈ pR.support.tail := by rw [hpR]; simp
              intro h; exact hnd_app.2.2 p1 hp1_in p2 hp2_in h
            have hq12 : q1 ≠ q2 := by
              have hspec := SimpleGraph.Walk.take_spec q hz_q
              have hnd := hq.support_nodup
              rw [← hspec, SimpleGraph.Walk.support_append] at hnd
              have hnd_app := List.nodup_append.mp hnd
              have hq1_in : q1 ∈ (q.takeUntil z hz_q).support := by
                rw [← List.mem_reverse, ← SimpleGraph.Walk.support_reverse]
                change q1 ∈ qL.support; rw [hqL]; simp
              have hq2_in : q2 ∈ qR.support.tail := by rw [hqR]; simp
              intro h; exact hnd_app.2.2 q1 hq1_in q2 hq2_in h
            -- Since `deg z = 2` and `{p1, p2}` are 2 distinct neighbors of `z` in `T`, `{q1, q2} = {p1, p2}`!
            have hzV : z ∈ V := (hT_verts z p1 hzp1).1
            have hpair_eq : V.filter (fun y => T.Adj z y) = {p1, p2} := by
              refine (Finset.eq_of_subset_of_card_le ?_ ?_).symm
              · intro t ht; simp only [Finset.mem_insert, Finset.mem_singleton] at ht
                rcases ht with ht | ht
                · rw [ht]; exact Finset.mem_filter.mpr ⟨(hT_verts z p1 hzp1).2, hzp1⟩
                · rw [ht]; exact Finset.mem_filter.mpr ⟨(hT_verts z p2 hzp2).2, hzp2⟩
              · rw [Finset.card_pair hp12]; exact (hdeg2 z hzV hz_notS).le
            have hq1_mem : q1 ∈ ({p1, p2} : Finset ℕ) :=
              hpair_eq ▸ Finset.mem_filter.mpr ⟨(hT_verts z q1 hzq1).2, hzq1⟩
            have hq2_mem : q2 ∈ ({p1, p2} : Finset ℕ) :=
              hpair_eq ▸ Finset.mem_filter.mpr ⟨(hT_verts z q2 hzq2).2, hzq2⟩
            simp only [Finset.mem_insert, Finset.mem_singleton] at hq1_mem hq2_mem
            rcases hq1_mem with hq1 | hq1 <;> rcases hq2_mem with hq2 | hq2
            · exact absurd (hq1.trans hq2.symm) hq12
            · subst hq1; subst hq2
              have hua : u = a := hwalk_det pL qL hpL_path hqL_path huv.2.1 hab.2.1 hpL_ns hqL_ns ⟨q1, hzp1, pL', qL', hpL, hqL⟩
              have hvb : v = b := hwalk_det pR qR hpR_path hqR_path huv.2.2.1 hab.2.2.1 hpR_ns hqR_ns ⟨q2, hzp2, pR', qR', hpR, hqR⟩
              exact hne_e (by rw [hua, hvb])
            · subst hq1; subst hq2
              have hub : u = b := hwalk_det pL qR hpL_path hqR_path huv.2.1 hab.2.2.1 hpL_ns hqR_ns ⟨q2, hzp1, pL', qR', hpL, hqR⟩
              have hva : v = a := hwalk_det pR qL hpR_path hqL_path huv.2.2.1 hab.2.1 hpR_ns hqL_ns ⟨q1, hzp2, pR', qL', hpR, hqL⟩
              exact hne_e (by rw [hub, hva, Sym2.eq_swap])
            · exact absurd (hq1.trans hq2.symm) hq12
  -- Prove `TS.induce S` is acyclic (hence a tree!): any cycle in `TS` expands into a closed walk
  -- of `T` whose segments are pairwise internally disjoint and meet `S` only at their endpoints,
  -- giving a simple cycle in `T.induce V`, contradicting `hT_tree.isAcyclic`!
  have hTS_acyclic : (TS.induce (S : Set ℕ)).IsAcyclic := by
    intro u c hc
    -- Expand each edge of `c` into its simple path in `T` to form a cycle in `T.induce V`!
    -- Even easier: `c` has length `≥ 3` (`hc.three_le_length`), take its first edge `(u, v)` and
    -- the remaining simple path `c'` from `v` to `u` in `TS.induce S`!
    -- Expanding `c'` gives a walk `w'` in `T` from `v` to `u` avoiding all internal vertices of the
    -- `(u, v)`-path `p_uv` (by `hTS_intern_disj`), AND avoiding the first edge of `p_uv`!
    -- Hence `w'.toPath.1` is a simple path in `T` from `v` to `u` different from `p_uv.reverse`,
    -- contradicting `hT_unique_path`!!
    cases hc_eq : c with
    | nil => exact hc.ne_nil hc_eq
    | @cons _ v _ huv rest =>
      have hrest_no_e : s(u, v) ∉ rest.edges := by
        have hnd := hc.edges_nodup
        rw [hc_eq, SimpleGraph.Walk.edges_cons, List.nodup_cons] at hnd
        exact hnd.1
      -- Expand `rest` to a walk `w` in `T` from `v.1` to `u.1` such that `w.edges` never uses any
      -- edge of `p_uv` (or simpler: if `p_uv` has an internal vertex `z`, `z ∉ w.support`; if
      -- `p_uv` is a single edge `(u, v)`, `s(u.1, v.1) ∉ w.edges`)!
      obtain ⟨p_uv, hp_uv, hp_uv_int⟩ := huv.2.2.2
      have hexpand : ∀ {a b : (S : Set ℕ)} (r : (TS.induce (S : Set ℕ)).Walk a b),
          s(u, v) ∉ r.edges →
          ∃ w : T.Walk a.1 b.1,
            (∀ z ∈ p_uv.support.tail.dropLast, z ∉ w.support) ∧
            (p_uv.length = 1 → s(u.1, v.1) ∉ w.edges) := by
        intro a b r
        induction r with
        | @nil a₀ =>
          intro _
          refine ⟨SimpleGraph.Walk.nil, fun z hz hzm => ?_, fun _ h => by simp at h⟩
          simp only [SimpleGraph.Walk.support_nil, List.mem_singleton] at hzm
          exact hp_uv_int z hz (by rw [hzm]; exact a₀.2)
        | @cons a₁ a₂ a₃ ha12 rest' ihr =>
          intro hnot_e
          rw [SimpleGraph.Walk.edges_cons, List.mem_cons, not_or] at hnot_e
          obtain ⟨q, hq_path, hq_int⟩ := ha12.2.2.2
          obtain ⟨w', hw'_int, hw'_e⟩ := ihr hnot_e.2
          have hne_sym2 : s(a₁.1, a₂.1) ≠ s(u.1, v.1) := by
            intro heq; apply hnot_e.1
            rw [Sym2.eq_iff] at heq ⊢
            rcases heq with ⟨h1, h2⟩ | ⟨h1, h2⟩
            · exact Or.inl ⟨Subtype.ext h1.symm, Subtype.ext h2.symm⟩
            · exact Or.inr ⟨Subtype.ext h2.symm, Subtype.ext h1.symm⟩
          refine ⟨q.append w', fun z hzp hzm => ?_, fun hlen1 he => ?_⟩
          · have hzm' : z ∈ q.support ++ w'.support.tail := (SimpleGraph.Walk.support_append q w') ▸ hzm
            rw [List.mem_append] at hzm'
            rcases hzm' with hzq | hzw
            · have hz_ne1 : z ≠ a₁.1 := fun h => hp_uv_int z hzp (h ▸ a₁.2)
              have hz_ne2 : z ≠ a₂.1 := fun h => hp_uv_int z hzp (h ▸ a₂.2)
              have hz_qint : z ∈ q.support.tail.dropLast := by
                cases hs : q.support with
                | nil => exact absurd hs (SimpleGraph.Walk.support_ne_nil _)
                | cons aa as =>
                  have haa : aa = a₁.1 := walk_support_head_eq q hs
                  rw [hs] at hzq
                  rcases List.mem_cons.mp hzq with rfl | hzas
                  · exact absurd haa hz_ne1
                  · cases has : as with
                    | nil => rw [has] at hzas; simp at hzas
                    | cons bb bs =>
                      rw [has] at hzas
                      have hgl : (bb :: bs).getLast (List.cons_ne_nil _ _) = a₂.1 :=
                        walk_support_last_eq q (hs.trans (congrArg (aa :: ·) has))
                      rw [← List.dropLast_append_getLast (List.cons_ne_nil bb bs), List.mem_append, List.mem_singleton] at hzas
                      exact hzas.resolve_right (hgl ▸ hz_ne2)
              exact hTS_intern_disj u.1 v.1 a₁.1 a₂.1 huv ha12 hne_sym2 p_uv hp_uv hp_uv_int q hq_path hq_int z hzp hz_qint
            · exact hw'_int z hzp (List.mem_of_mem_tail hzw)
          · have he' : s(u.1, v.1) ∈ q.edges ++ w'.edges := (SimpleGraph.Walk.edges_append q w') ▸ he
            rw [List.mem_append] at he'
            rcases he' with heq | hew
            · -- `s(u.1, v.1) ∈ q.edges`, so both `u.1` and `v.1` are in `q.support` and in `S`!
              have huq : u.1 ∈ q.support := SimpleGraph.Walk.fst_mem_support_of_mem_edges q heq
              have hvq : v.1 ∈ q.support := SimpleGraph.Walk.snd_mem_support_of_mem_edges q heq
              have hmem_ends : ∀ x ∈ q.support, x ∈ S → x = a₁.1 ∨ x = a₂.1 := by
                intro x hxq hxS
                by_contra hneither; push Not at hneither
                cases hs : q.support with
                | nil => exact absurd hs (SimpleGraph.Walk.support_ne_nil _)
                | cons aa as =>
                  have haa : aa = a₁.1 := walk_support_head_eq q hs
                  rw [hs] at hxq
                  rcases List.mem_cons.mp hxq with rfl | hxas
                  · exact hneither.1 haa
                  · cases has : as with
                    | nil => rw [has] at hxas; simp at hxas
                    | cons bb bs =>
                      rw [has] at hxas
                      have hgl : (bb :: bs).getLast (List.cons_ne_nil _ _) = a₂.1 :=
                        walk_support_last_eq q (hs.trans (congrArg (aa :: ·) has))
                      rw [← List.dropLast_append_getLast (List.cons_ne_nil bb bs), List.mem_append, List.mem_singleton] at hxas
                      exact hq_int x (by rw [hs, has]; exact hxas.resolve_right (hgl ▸ hneither.2)) hxS
              rcases hmem_ends u.1 huq u.2 with h1 | h1 <;> rcases hmem_ends v.1 hvq v.2 with h2 | h2
              · exact huv.1 (h1.trans h2.symm)
              · exact hne_sym2 (by rw [h1, h2])
              · exact hne_sym2 (by rw [h1, h2, Sym2.eq_swap])
              · exact huv.1 (h1.trans h2.symm)
            · exact hw'_e hlen1 hew
      obtain ⟨w, hw_int, hw_e⟩ := hexpand rest hrest_no_e
      have hw_path : w.toPath.1 = p_uv.reverse :=
        hT_unique_path (hSV v.2) (hSV u.2) w.toPath.1 p_uv.reverse w.toPath.2 hp_uv.reverse
      by_cases hlen1 : p_uv.length = 1
      · have h_edge_of_len1 : ∀ {x y : ℕ} (p : T.Walk x y), p.length = 1 → s(x, y) ∈ p.reverse.edges := by
          intro x y p hp1
          cases p with
          | nil => simp at hp1
          | @cons _ z _ hxz r' =>
            cases r' with
            | nil => simp [Sym2.eq_swap]
            | cons _ _ => simp at hp1
        have he_in : s(u.1, v.1) ∈ p_uv.reverse.edges := h_edge_of_len1 p_uv hlen1
        rw [← hw_path] at he_in
        exact hw_e hlen1 (SimpleGraph.Walk.edges_toPath_subset_edges w he_in)
      · -- `p_uv.length ≥ 2`, so `p_uv` has an internal vertex `z`!
        have h_int_of_len2 : ∀ {x y : ℕ} (p : T.Walk x y), x ≠ y → p.length ≠ 1 →
            ∃ z ∈ p.support.tail.dropLast, z ∈ p.reverse.support := by
          intro x y p hne hl1
          cases p with
          | nil => exact absurd rfl hne
          | @cons _ z _ hxz r' =>
            cases r' with
            | nil => simp at hl1
            | @cons _ w₂ _ hzw2 r'' =>
              refine ⟨z, ?_, ?_⟩
              · rw [SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_cons,
                  List.tail_cons, List.dropLast_cons_of_ne_nil (SimpleGraph.Walk.support_ne_nil _)]
                exact List.mem_cons_self
              · rw [SimpleGraph.Walk.support_reverse, List.mem_reverse, SimpleGraph.Walk.support_cons]
                exact List.mem_cons_of_mem _ (SimpleGraph.Walk.start_mem_support _)
        obtain ⟨z, hz_int, hz_rev⟩ := h_int_of_len2 p_uv huv.1 hlen1
        rw [← hw_path] at hz_rev
        exact hw_int z hz_int (SimpleGraph.Walk.support_toPath_subset_support w hz_rev)
  refine ⟨S, TS, hKS, hSV, hS_card, fun u v h => ⟨h.2.1, h.2.2.1⟩, ⟨hTS_conn, hTS_acyclic⟩, fun u v huv => ?_⟩
  obtain ⟨p, hp, hp_int⟩ := huv.2.2.2
  have hp_V : ∀ z ∈ p.support, z ∈ V := by
    have hgo : ∀ {x y : ℕ} (r : T.Walk x y), x ∈ V → ∀ t ∈ r.support, t ∈ V := by
      intro x y r; induction r with
      | nil => intro hx t ht; simp at ht; exact ht ▸ hx
      | @cons x₁ x₂ _ h12 _ ihr =>
        intro hx t ht; rcases List.mem_cons.mp ht with rfl | ht'
        · exact hx
        · exact ihr (hT_verts x₁ x₂ h12).2 t ht'
    exact hgo p (hSV huv.2.1)
  exact ⟨p, hp, hp_V, hp_int, fun a b hab hne q hq hq_int =>
    hTS_intern_disj u v a b huv hab hne p hp hp_int q hq hq_int⟩

end TreeSuppress

/-! ## Section 2: `RowModel` ↔ `RootedTopoMinor` in `H - v` -/

open Classical in
/-- **Part C (`RowModel` preservation via `InDeltaFolio`):**
Let `H` be a valid graph with `k ≤ H.n`, and `v` a non-root vertex (`k ≤ v < H.n`).
If every rooted graph in the `(topoDetailBound k δ)`-folio of `rootedGraphOfRange H hH k hk`
also lies in the `(topoDetailBound k δ)`-folio of `(rootedGraphOfRange H hH k hk).deleteVerts {v}`,
then `deleteVertReindex H v` has the exact same detail-`δ` folio and named adjacencies on
`Finset.range k` as `H`. -/
public theorem rowModel_deleteVert_of_deltaFolio_eq {H : Graph} (hH : H.IsValid) {k δ v : ℕ}
    (hk : k ≤ H.n) (hkv : k ≤ v) (hv : v < H.n)
    (hfolio_del : ∀ H_top : RootedGraph,
      InDeltaFolio (topoDetailBound k δ) (rootedGraphOfRange H hH k hk) H_top →
      Nonempty (RootedTopoMinor H_top ((rootedGraphOfRange H hH k hk).deleteVerts {v}))) :
    PreservesRange H k δ (deleteVertReindex H v) := by
  let G_root := rootedGraphOfRange H hH k hk
  let H' := deleteVertReindex H v
  have hH'_n : H'.n = H.n - 1 := deleteVertReindex_n hv
  have hS_sort : ∀ i < H.n - 1,
      (((Finset.range H.n).erase v).sort (· ≤ ·)).getD i 0 = if i < v then i else i + 1 :=
    fun i hi => deleteVertReindex_sort_getD hv hi
  have hH'_adj : ∀ i j, H'.adj.Adj i j ↔
      i < H.n - 1 ∧ j < H.n - 1 ∧
      H.adj.Adj (if i < v then i else i + 1) (if j < v then j else j + 1) := by
    intro i j
    unfold H' deleteVertReindex
    rw [induceSorted_adj, Finset.card_erase_of_mem (Finset.mem_range.mpr hv), Finset.card_range]
    constructor
    · rintro ⟨hi, hj, hadj⟩; rw [hS_sort i hi, hS_sort j hj] at hadj; exact ⟨hi, hj, hadj⟩
    · rintro ⟨hi, hj, hadj⟩; exact ⟨hi, hj, by rw [hS_sort i hi, hS_sort j hj]; exact hadj⟩
  -- Forward/backward index maps between `H'` (`0 .. H.n - 2`) and `H - {v}`.
  let toH (i : ℕ) : ℕ := if i < v then i else i + 1
  let ofH (x : ℕ) : ℕ := if x < v then x else x - 1
  have htoH_lt : ∀ i < H.n - 1, toH i < H.n ∧ toH i ≠ v := fun i hi => by
    dsimp only [toH]; split_ifs <;> omega
  have hofH_lt : ∀ x < H.n, x ≠ v → ofH x < H.n - 1 := fun x hx hne => by
    dsimp only [ofH]; split_ifs <;> omega
  have hto_of : ∀ x < H.n, x ≠ v → toH (ofH x) = x := fun x hx hne => by
    dsimp only [toH, ofH]; split_ifs <;> omega
  have hof_to : ∀ i < H.n - 1, ofH (toH i) = i := fun i hi => by
    dsimp only [toH, ofH]; split_ifs <;> omega
  have htoH_fix : ∀ i < k, toH i = i := fun i hi => by
    dsimp only [toH]; simp only [show i < v by omega, ↓reduceIte]
  have hofH_fix : ∀ i < k, ofH i = i := fun i hi => by
    dsimp only [ofH]; simp only [show i < v by omega, ↓reduceIte]
  refine ⟨deleteVertReindex_isSimple H v, by rw [hH'_n]; omega, ?_, ?_⟩
  · intro i hi j hj
    rw [hH'_adj]
    simp only [show i < v by omega, show j < v by omega, ↓reduceIte]
    exact ⟨fun h => h.2.2, fun h => ⟨by omega, by omega, h⟩⟩
  · rw [folio_eq_iff]
    intro R hdet
    constructor
    · -- Easy direction: any `RowModel H' R` embeds directly into `H` via `toH`!
      rintro ⟨M⟩
      refine ⟨RowModel.mkOfAdj (fun u => (M.branch u).image toH)
        (fun u x hx => by
          rcases Finset.mem_image.mp hx with ⟨i, hi, rfl⟩
          have hi' : i < H.n - 1 := hH'_n ▸ M.branch_subset u i hi
          exact (htoH_lt i hi').1)
        (fun u => by
          have hconn := M.branch_connected u
          rcases hconn.nonempty with ⟨⟨i₀, hi₀⟩⟩
          have : Nonempty (((M.branch u).image toH : Finset ℕ) : Set ℕ) :=
            ⟨⟨toH i₀, Finset.mem_image_of_mem _ hi₀⟩⟩
          refine ⟨fun a b => ?_⟩
          rcases Finset.mem_image.mp a.2 with ⟨ia, hia, ha_eq⟩
          rcases Finset.mem_image.mp b.2 with ⟨ib, hib, hb_eq⟩
          rcases hconn.preconnected ⟨ia, hia⟩ ⟨ib, hib⟩ with ⟨p⟩
          suffices ∀ {x y : (M.branch u : Set ℕ)}
              (_ : (H'.adj.induce (M.branch u : Set ℕ)).Walk x y),
              (H.adj.induce ((M.branch u).image toH : Set ℕ)).Reachable
                ⟨toH x.1, Finset.mem_image_of_mem _ x.2⟩
                ⟨toH y.1, Finset.mem_image_of_mem _ y.2⟩ by
            have ha' : (⟨toH ia, Finset.mem_image_of_mem _ hia⟩ :
                ((M.branch u).image toH : Set ℕ)) = a := Subtype.ext ha_eq
            have hb' : (⟨toH ib, Finset.mem_image_of_mem _ hib⟩ :
                ((M.branch u).image toH : Set ℕ)) = b := Subtype.ext hb_eq
            rw [← ha', ← hb']; exact this p
          intro x y p; induction p with
          | nil => exact SimpleGraph.Reachable.refl _
          | @cons x₁ x₂ _ hadj _ ih =>
            have hstep : (H.adj.induce ((M.branch u).image toH : Set ℕ)).Adj
                ⟨toH x₁.1, Finset.mem_image_of_mem _ x₁.2⟩
                ⟨toH x₂.1, Finset.mem_image_of_mem _ x₂.2⟩ := ((hH'_adj x₁.1 x₂.1).mp hadj).2.2
            exact hstep.reachable.trans ih)
        (fun u w huw => by
          rw [Finset.disjoint_left]; intro x hx1 hx2
          rcases Finset.mem_image.mp hx1 with ⟨a, ha, rfl⟩
          rcases Finset.mem_image.mp hx2 with ⟨b, hb, heq⟩
          have hab : a = b := by
            have := congrArg ofH heq
            rw [hof_to a (hH'_n ▸ M.branch_subset u a ha),
                hof_to b (hH'_n ▸ M.branch_subset w b hb)] at this
            exact this.symm
          subst hab; exact Finset.disjoint_left.mp (M.branch_disjoint u w huw) ha hb)
        (fun u => by
          ext i; simp only [Finset.mem_inter, Finset.mem_image]
          constructor
          · rintro ⟨⟨a, ha, rfl⟩, hi⟩
            have hi_k : toH a < k := Finset.mem_range.mp hi
            have ha_eq : a = toH a := by
              calc a = ofH (toH a) := (hof_to a (hH'_n ▸ M.branch_subset u a ha)).symm
                _ = toH a := hofH_fix _ hi_k
            rw [← M.branch_inter_names u]; exact Finset.mem_inter.mpr ⟨ha_eq ▸ ha, hi⟩
          · intro hi
            have hi_rng := R.label_subset u hi
            have hi_br := (Finset.mem_inter.mp (M.branch_inter_names u ▸ hi)).1
            exact ⟨⟨i, hi_br, htoH_fix i (Finset.mem_range.mp hi_rng)⟩, hi_rng⟩)
        (fun u w huw => by
          obtain ⟨a, ha, b, hb, hab⟩ := M.exists_adj_join huw
          exact ⟨toH a, Finset.mem_image_of_mem _ ha, toH b, Finset.mem_image_of_mem _ hb,
            ((hH'_adj a b).mp hab).2.2⟩)⟩
    · -- Main direction: lift `RowModel H R` into `H_top`, invoke `hfolio_del`, reconstruct `RowModel H' R`!
      rintro ⟨M⟩
      have hRn : R.n ≤ k + δ := by
        have := R.card_le_of_detail_le hdet; rwa [Finset.card_range] at this
      -- Step 1: Pick one joining edge `(a_e, b_e)` in `H` for every oriented edge `u₁ < u₂` of `R.graph`.
      let rEdges : Finset (Fin R.n × Fin R.n) :=
        Finset.univ.filter fun p => p.1.1 < p.2.1 ∧ R.graph.Adj p.1 p.2
      have hjoin_pick : ∀ p ∈ rEdges, ∃ a ∈ M.branch p.1, ∃ b ∈ M.branch p.2, H.adj.Adj a b :=
        fun p hp => M.exists_adj_join (Finset.mem_filter.mp hp).2.2
      let jA (p : Fin R.n × Fin R.n) : ℕ :=
        if hp : p ∈ rEdges then (hjoin_pick p hp).choose else 0
      let jB (p : Fin R.n × Fin R.n) : ℕ :=
        if hp : p ∈ rEdges then (hjoin_pick p hp).choose_spec.2.choose else 0
      have hjSpec : ∀ p ∈ rEdges,
          jA p ∈ M.branch p.1 ∧ jB p ∈ M.branch p.2 ∧ H.adj.Adj (jA p) (jB p) := by
        intro p hp
        dsimp only [jA, jB]; simp only [hp, ↓reduceDIte]
        exact ⟨(hjoin_pick p hp).choose_spec.1,
          (hjoin_pick p hp).choose_spec.2.choose_spec.1,
          (hjoin_pick p hp).choose_spec.2.choose_spec.2⟩
      -- Step 2: Key vertices `K u ⊆ M.branch u` for each `u : Fin R.n`.
      let rep (u : Fin R.n) : ℕ := (M.branch_nonempty u).choose
      have hrep_mem : ∀ u, rep u ∈ M.branch u := fun u => (M.branch_nonempty u).choose_spec
      let K (u : Fin R.n) : Finset ℕ :=
        insert (rep u) (R.label u ∪
          ((rEdges.filter fun p => p.1 = u).image jA) ∪
          ((rEdges.filter fun p => p.2 = u).image jB))
      have hK_sub : ∀ u, K u ⊆ M.branch u := by
        intro u x hx
        simp only [K, Finset.mem_insert, Finset.mem_union, Finset.mem_image, Finset.mem_filter] at hx
        rcases hx with rfl | ((hx | ⟨p, ⟨hp, rfl⟩, rfl⟩) | ⟨p, ⟨hp, rfl⟩, rfl⟩)
        · exact hrep_mem u
        · exact (Finset.mem_inter.mp (M.branch_inter_names u ▸ hx)).1
        · exact (hjSpec p hp).1
        · exact (hjSpec p hp).2.1
      have hK_ne : ∀ u, (K u).Nonempty := fun u => ⟨rep u, Finset.mem_insert_self _ _⟩
      -- Step 3: Build the minimal Steiner tree `(V u, T u)` and degree-2-suppressed tree `(S u, TS u)` in each branch!
      have hbranch_supp : ∀ u : Fin R.n,
          ∃ (V S : Finset ℕ) (T TS : SimpleGraph ℕ),
            K u ⊆ S ∧ S ⊆ V ∧ V ⊆ M.branch u ∧ S.card ≤ 2 * (K u).card ∧
            (∀ a b, T.Adj a b → H.adj.Adj a b ∧ a ∈ V ∧ b ∈ V) ∧
            (∀ a b, TS.Adj a b → a ∈ S ∧ b ∈ S) ∧
            (TS.induce (S : Set ℕ)).IsTree ∧
            (∀ a b, TS.Adj a b →
              ∃ p : T.Walk a b, p.IsPath ∧
                (∀ z ∈ p.support, z ∈ V) ∧
                (∀ z ∈ p.support.tail.dropLast, z ∉ S) ∧
                (∀ c d, TS.Adj c d → s(c, d) ≠ s(a, b) →
                  ∀ q : T.Walk c d, q.IsPath → (∀ z ∈ q.support.tail.dropLast, z ∉ S) →
                    ∀ z ∈ p.support.tail.dropLast, z ∉ q.support.tail.dropLast)) := by
        intro u
        obtain ⟨V, T, hKV, hVB, hT_sub, hT_tree, hleaves⟩ :=
          exists_min_steiner_tree (M.branch_connected u) (hK_sub u) (hK_ne u)
        obtain ⟨S, TS, hKS, hSV, hScard, hTS_sub, hTS_tree, hTS_paths⟩ :=
          suppress_tree_deg2 hKV (hK_ne u) (fun a b h => (hT_sub a b h).2) hT_tree hleaves
        exact ⟨V, S, T, TS, hKS, hSV, hVB, hScard, hT_sub, hTS_sub, hTS_tree, hTS_paths⟩
      choose V_br S_br T_br TS_br hKS hSV hVB hScard hT_sub hTS_sub hTS_tree hTS_paths using hbranch_supp
      -- Step 4: Assemble `H_top : RootedGraph` on `V_top = (⋃ u, S_br u) ∪ Finset.range k`.
      let V_top : Finset ℕ := (Finset.univ.biUnion S_br) ∪ Finset.range k
      let adj_top : SimpleGraph ℕ :=
        { Adj := fun a b =>
            (∃ u : Fin R.n, TS_br u |>.Adj a b) ∨
            (∃ p ∈ rEdges, (a = jA p ∧ b = jB p) ∨ (a = jB p ∧ b = jA p))
          symm := ⟨fun a b h => h.elim (fun ⟨u, hu⟩ => Or.inl ⟨u, hu.symm⟩)
            (fun ⟨p, hp, h⟩ => Or.inr ⟨p, hp, h.elim (fun ⟨h1, h2⟩ => Or.inr ⟨h2, h1⟩) (fun ⟨h1, h2⟩ => Or.inl ⟨h2, h1⟩)⟩)⟩
          loopless := ⟨fun a h => by
            rcases h with ⟨u, hu⟩ | ⟨p, hp, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩
            · exact (TS_br u).loopless.irrefl a hu
            · have hne : p.1 ≠ p.2 := Fin.ne_of_val_ne (Nat.ne_of_lt (Finset.mem_filter.mp hp).2.1)
              exact Finset.disjoint_left.mp (M.branch_disjoint p.1 p.2 hne)
                (h1 ▸ (hjSpec p hp).1) (h2 ▸ (hjSpec p hp).2.1)
            · have hne : p.1 ≠ p.2 := Fin.ne_of_val_ne (Nat.ne_of_lt (Finset.mem_filter.mp hp).2.1)
              exact Finset.disjoint_left.mp (M.branch_disjoint p.1 p.2 hne)
                (h2 ▸ (hjSpec p hp).1) (h1 ▸ (hjSpec p hp).2.1)⟩ }
      have hjA_in_S : ∀ p ∈ rEdges, jA p ∈ S_br p.1 := fun p hp =>
        hKS p.1 (Finset.mem_insert_of_mem (Finset.mem_union_left _ (Finset.mem_union_right _
          (Finset.mem_image.mpr ⟨p, Finset.mem_filter.mpr ⟨hp, rfl⟩, rfl⟩))))
      have hjB_in_S : ∀ p ∈ rEdges, jB p ∈ S_br p.2 := fun p hp =>
        hKS p.2 (Finset.mem_insert_of_mem (Finset.mem_union_right _
          (Finset.mem_image.mpr ⟨p, Finset.mem_filter.mpr ⟨hp, rfl⟩, rfl⟩)))
      have hadj_top_verts : ∀ a b, adj_top.Adj a b → a ∈ V_top ∧ b ∈ V_top := by
        intro a b h
        rcases h with ⟨u, hu⟩ | ⟨p, hp, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
        · exact ⟨Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨u, Finset.mem_univ _, (hTS_sub u a b hu).1⟩),
            Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨u, Finset.mem_univ _, (hTS_sub u a b hu).2⟩)⟩
        · exact ⟨Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨p.1, Finset.mem_univ _, hjA_in_S p hp⟩),
            Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨p.2, Finset.mem_univ _, hjB_in_S p hp⟩)⟩
        · exact ⟨Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨p.2, Finset.mem_univ _, hjB_in_S p hp⟩),
            Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨p.1, Finset.mem_univ _, hjA_in_S p hp⟩)⟩
      let H_top : RootedGraph :=
        { graph := ⟨V_top, adj_top, hadj_top_verts⟩
          roots := Finset.range k
          roots_sub := Finset.subset_union_right
          label := id
          label_inj := fun _ _ _ _ h => h }
      -- Step 5: Bound `|E(H_top)| + |isolated(H_top)| ≤ topoDetailBound k δ`!
      have hS_sum : ∑ u : Fin R.n, (S_br u).card ≤ 2 * (k + (k + δ) ^ 2 + (k + δ)) := by
        have hK_sum : ∑ u : Fin R.n, (K u).card ≤ k + (k + δ) ^ 2 + (k + δ) := by
          have h1 : ∀ u : Fin R.n, (K u).card ≤
              1 + (R.label u).card + (rEdges.filter fun p => p.1 = u).card + (rEdges.filter fun p => p.2 = u).card := by
            intro u
            calc (K u).card ≤ (R.label u ∪ ((rEdges.filter fun p => p.1 = u).image jA) ∪
                  ((rEdges.filter fun p => p.2 = u).image jB)).card + 1 := Finset.card_insert_le _ _
              _ = 1 + (R.label u ∪ ((rEdges.filter fun p => p.1 = u).image jA) ∪
                  ((rEdges.filter fun p => p.2 = u).image jB)).card := Nat.add_comm _ 1
              _ ≤ 1 + ((R.label u).card + ((rEdges.filter fun p => p.1 = u).image jA).card +
                  ((rEdges.filter fun p => p.2 = u).image jB).card) := by
                    have ha := Finset.card_union_le (R.label u ∪ ((rEdges.filter fun p => p.1 = u).image jA))
                      ((rEdges.filter fun p => p.2 = u).image jB)
                    have hb := Finset.card_union_le (R.label u) ((rEdges.filter fun p => p.1 = u).image jA)
                    omega
              _ ≤ _ := by
                    have ha := Finset.card_image_le (f := jA) (s := rEdges.filter fun p => p.1 = u)
                    have hb := Finset.card_image_le (f := jB) (s := rEdges.filter fun p => p.2 = u)
                    omega
          have hlab_sum : ∑ u : Fin R.n, (R.label u).card ≤ k := by
            rw [← Finset.card_biUnion (fun u _ w _ h => R.label_disjoint u w h)]
            calc (Finset.univ.biUnion R.label).card ≤ (Finset.range k).card :=
                  Finset.card_le_card (Finset.biUnion_subset.mpr fun u _ => R.label_subset u)
              _ = k := Finset.card_range k
          have hf1 : ∑ u : Fin R.n, (rEdges.filter fun p => p.1 = u).card = rEdges.card := by
            simpa using (Finset.card_eq_sum_card_fiberwise (f := Prod.fst) (s := rEdges) (t := Finset.univ)
              (fun _ _ => Finset.mem_univ _)).symm
          have hf2 : ∑ u : Fin R.n, (rEdges.filter fun p => p.2 = u).card = rEdges.card := by
            simpa using (Finset.card_eq_sum_card_fiberwise (f := Prod.snd) (s := rEdges) (t := Finset.univ)
              (fun _ _ => Finset.mem_univ _)).symm
          have hrE_le : 2 * rEdges.card ≤ (k + δ) ^ 2 := by
            -- `rEdges` and `rEdges.map swap` are disjoint subsets of `Fin R.n × Fin R.n`!
            let rEdges' := rEdges.image Prod.swap
            have hdisj : Disjoint rEdges rEdges' := by
              rw [Finset.disjoint_left]; intro p hp1 hp2
              rcases Finset.mem_image.mp hp2 with ⟨q, hq, rfl⟩
              have h1 := (Finset.mem_filter.mp hp1).2.1
              have h2 := (Finset.mem_filter.mp hq).2.1
              simp at h1; omega
            have hcard' : rEdges'.card = rEdges.card :=
              Finset.card_image_of_injective _ Prod.swap_injective
            have hsub : rEdges ∪ rEdges' ⊆ Finset.univ := Finset.subset_univ _
            have htot := Finset.card_le_card hsub
            rw [Finset.card_union_of_disjoint hdisj, hcard', Finset.card_univ, Fintype.card_prod,
                Fintype.card_fin] at htot
            calc 2 * rEdges.card = rEdges.card + rEdges.card := by omega
              _ ≤ R.n * R.n := htot
              _ ≤ (k + δ) * (k + δ) := Nat.mul_le_mul hRn hRn
              _ = (k + δ) ^ 2 := (sq _).symm
          have hsum_le : ∑ u : Fin R.n, (K u).card ≤
              (∑ _u : Fin R.n, 1) + (∑ u : Fin R.n, (R.label u).card) +
              (∑ u : Fin R.n, (rEdges.filter fun p => p.1 = u).card) +
              (∑ u : Fin R.n, (rEdges.filter fun p => p.2 = u).card) := by
            calc ∑ u : Fin R.n, (K u).card
                ≤ ∑ u : Fin R.n, (1 + (R.label u).card + (rEdges.filter fun p => p.1 = u).card +
                    (rEdges.filter fun p => p.2 = u).card) := Finset.sum_le_sum fun u _ => h1 u
              _ = _ := by simp only [Finset.sum_add_distrib]
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one,
            hf1, hf2] at hsum_le
          omega
        calc ∑ u : Fin R.n, (S_br u).card
            ≤ ∑ u : Fin R.n, 2 * (K u).card := Finset.sum_le_sum fun u _ => hScard u
          _ = 2 * ∑ u : Fin R.n, (K u).card := (Finset.mul_sum ..).symm
          _ ≤ 2 * (k + (k + δ) ^ 2 + (k + δ)) := Nat.mul_le_mul_left 2 hK_sum
      have hInDelta : InDeltaFolio (topoDetailBound k δ) G_root H_top := by
        refine ⟨?_, ?_⟩
        · -- `edgePairs.card + isolatedVerts.card ≤ topoDetailBound k δ`
          have hiso_le : H_top.graph.isolatedVerts.card ≤ V_top.card :=
            finSimpleGraph_isolatedVerts_card_le H_top.graph
          have hVtop_le : V_top.card ≤ (∑ u : Fin R.n, (S_br u).card) + k := by
            calc V_top.card ≤ (Finset.univ.biUnion S_br).card + (Finset.range k).card := Finset.card_union_le _ _
              _ ≤ (∑ u : Fin R.n, (S_br u).card) + k := by rw [Finset.card_range]; exact Nat.add_le_add_right Finset.card_biUnion_le k
          have hedge_le : H_top.graph.edgePairs.card ≤ (∑ u : Fin R.n, (S_br u).card) + rEdges.card := by
            let tsEdges (u : Fin R.n) : Finset (ℕ × ℕ) :=
              (S_br u ×ˢ S_br u).filter fun e => e.1 < e.2 ∧ (TS_br u).Adj e.1 e.2
            let jEdges : Finset (ℕ × ℕ) :=
              rEdges.image fun p => if jA p < jB p then (jA p, jB p) else (jB p, jA p)
            have hsub : H_top.graph.edgePairs ⊆ (Finset.univ.biUnion tsEdges) ∪ jEdges := by
              intro e he
              simp only [FinSimpleGraph.edgePairs, Finset.mem_filter, Finset.mem_product] at he
              rcases he with ⟨_, hlt, ⟨u, hu⟩ | ⟨p, hp, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩⟩
              · refine Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨u, Finset.mem_univ _, ?_⟩)
                exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr (hTS_sub u _ _ hu), hlt, hu⟩
              · refine Finset.mem_union_right _ (Finset.mem_image.mpr ⟨p, hp, ?_⟩)
                have hlt' : jA p < jB p := h1 ▸ h2 ▸ hlt
                simp only [hlt', ↓reduceIte]; exact Prod.ext h1.symm h2.symm
              · refine Finset.mem_union_right _ (Finset.mem_image.mpr ⟨p, hp, ?_⟩)
                have hnot : ¬ jA p < jB p := by omega
                simp only [hnot, ↓reduceIte]; exact Prod.ext h1.symm h2.symm
            have hts_card : ∀ u : Fin R.n, (tsEdges u).card ≤ (S_br u).card := fun u => by
              have hcard := SimpleGraph.IsTree.card_edgeFinset (hTS_tree u)
              have hcardS : Fintype.card (S_br u : Set ℕ) = (S_br u).card :=
                Fintype.card_ofFinset (S_br u) fun _ => Iff.rfl
              rw [hcardS] at hcard
              have hinj : (tsEdges u).card ≤ ((TS_br u).induce (S_br u : Set ℕ)).edgeFinset.card := by
                refine Finset.card_le_card_of_injOn
                  (fun e => if h : e.1 ∈ S_br u ∧ e.2 ∈ S_br u then s(⟨e.1, h.1⟩, ⟨e.2, h.2⟩)
                    else s(⟨rep u, hKS u (Finset.mem_insert_self _ _)⟩, ⟨rep u, hKS u (Finset.mem_insert_self _ _)⟩))
                  ?_ ?_
                · intro e he
                  rcases Finset.mem_filter.mp he with ⟨hmem, _, hadj⟩
                  rcases Finset.mem_product.mp hmem with ⟨h1, h2⟩
                  simp only [h1, h2, and_self, ↓reduceDIte]
                  rw [Finset.mem_coe, SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet]
                  exact hadj
                · intro e₁ he₁ e₂ he₂ heq
                  rcases Finset.mem_filter.mp he₁ with ⟨hm1, hlt1, _⟩
                  rcases Finset.mem_filter.mp he₂ with ⟨hm2, hlt2, _⟩
                  rcases Finset.mem_product.mp hm1 with ⟨h1a, h1b⟩
                  rcases Finset.mem_product.mp hm2 with ⟨h2a, h2b⟩
                  simp only [h1a, h1b, h2a, h2b, and_self, ↓reduceDIte, Sym2.eq_iff, Subtype.mk.injEq] at heq
                  rcases heq with ⟨h1, h2⟩ | ⟨h3, h4⟩
                  · exact Prod.ext h1 h2
                  · omega
              omega
            calc H_top.graph.edgePairs.card
                ≤ (Finset.univ.biUnion tsEdges).card + jEdges.card :=
                  (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
              _ ≤ (∑ u : Fin R.n, (tsEdges u).card) + rEdges.card :=
                  Nat.add_le_add Finset.card_biUnion_le Finset.card_image_le
              _ ≤ (∑ u : Fin R.n, (S_br u).card) + rEdges.card :=
                  Nat.add_le_add_right (Finset.sum_le_sum fun u _ => hts_card u) _
          have hrE_le' : rEdges.card ≤ (k + δ) ^ 2 := by
            have hsub : rEdges ⊆ Finset.univ := Finset.subset_univ _
            have h1 := Finset.card_le_card hsub
            rw [Finset.card_univ, Fintype.card_prod, Fintype.card_fin] at h1
            exact h1.trans (by rw [sq]; exact Nat.mul_le_mul hRn hRn)
          unfold topoDetailBound
          omega
        · -- Construct `RootedTopoMinor H_top G_root` with `phi = id`!
          have hS_disj : ∀ u w : Fin R.n, u ≠ w → Disjoint (S_br u) (S_br w) := fun u w h =>
            (M.branch_disjoint u w h).mono ((hSV u).trans (hVB u)) ((hSV w).trans (hVB w))
          have hV_disj : ∀ u w : Fin R.n, u ≠ w → Disjoint (V_br u) (V_br w) := fun u w h =>
            (M.branch_disjoint u w h).mono (hVB u) (hVB w)
          have hVtop_inter : ∀ u : Fin R.n, ∀ z ∈ V_br u, z ∈ V_top → z ∈ S_br u := by
            intro u z hzV hzTop
            rcases Finset.mem_union.mp hzTop with hzU | hzk
            · rcases Finset.mem_biUnion.mp hzU with ⟨w, _, hzw⟩
              by_cases huw : u = w
              · exact huw ▸ hzw
              · exact False.elim (Finset.disjoint_left.mp (M.branch_disjoint u w huw) (hVB u hzV) ((hSV w).trans (hVB w) hzw))
            · have hz_lab : z ∈ R.label u := by
                rw [← M.branch_inter_names u]; exact Finset.mem_inter.mpr ⟨hVB u hzV, hzk⟩
              exact hKS u (Finset.mem_insert_of_mem (Finset.mem_union_left _ (Finset.mem_union_left _ hz_lab)))
          -- Lift a walk in `T_br u` to a walk in `G_root.graph.adj = H.adj`.
          let liftHom (u : Fin R.n) : (T_br u) →g G_root.graph.adj :=
            ⟨id, fun {x y} h => (hT_sub u x y h).1⟩
          let liftWalk (u : Fin R.n) {a b : ℕ} (p : (T_br u).Walk a b) : G_root.graph.adj.Walk a b :=
            p.map (liftHom u)
          have hliftWalk_supp : ∀ (u : Fin R.n) {a b : ℕ} (p : (T_br u).Walk a b),
              (liftWalk u p).support = p.support := fun u {a b} p => by
            dsimp only [liftWalk]; rw [SimpleGraph.Walk.support_map]; exact List.map_id' p.support
          -- For every `a < b` with `adj_top.Adj a b`, pick the path `varphi a b`.
          have hpick_path : ∀ (a b : ℕ), a < b → adj_top.Adj a b →
              ∃ q : G_root.graph.adj.Walk a b, q.IsPath ∧
                (∀ x ∈ q.support.tail.dropLast, x ∉ V_top) ∧
                ((∃ u : Fin R.n, (TS_br u).Adj a b ∧ (∀ x ∈ q.support, x ∈ V_br u) ∧
                  ∃ pw : (T_br u).Walk a b, pw.IsPath ∧ q = liftWalk u pw ∧
                    (∀ z ∈ pw.support.tail.dropLast, z ∉ S_br u) ∧
                    (∀ c d, (TS_br u).Adj c d → s(c, d) ≠ s(a, b) →
                      ∀ q' : (T_br u).Walk c d, q'.IsPath →
                        (∀ z ∈ q'.support.tail.dropLast, z ∉ S_br u) →
                        ∀ z ∈ pw.support.tail.dropLast, z ∉ q'.support.tail.dropLast)) ∨
                 q.support.tail.dropLast = []) := by
            intro a b _ hab
            rcases hab with ⟨u, hu⟩ | ⟨p, hp, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
            · obtain ⟨pw, hpw_path, hpw_V, hpw_int, hpw_disj⟩ := hTS_paths u a b hu
              refine ⟨liftWalk u pw, hpw_path.map Function.injective_id, fun x hx hxTop => ?_,
                Or.inl ⟨u, hu, ?_, pw, hpw_path, rfl, hpw_int, hpw_disj⟩⟩
              · rw [hliftWalk_supp] at hx
                exact hpw_int x hx (hVtop_inter u x (hpw_V x (List.mem_of_mem_tail (List.mem_of_mem_dropLast hx))) hxTop)
              · intro x hx
                rw [hliftWalk_supp] at hx; exact hpw_V x hx
            · have hadj : G_root.graph.adj.Adj (jA p) (jB p) := (hjSpec p hp).2.2
              refine ⟨SimpleGraph.Walk.cons hadj SimpleGraph.Walk.nil, ?_, ?_, Or.inr rfl⟩
              · rw [SimpleGraph.Walk.isPath_def]
                simp [SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil, G_root.graph.adj.ne_of_adj hadj]
              · intro x hx; cases hx
            · have hadj : G_root.graph.adj.Adj (jB p) (jA p) := (hjSpec p hp).2.2.symm
              refine ⟨SimpleGraph.Walk.cons hadj SimpleGraph.Walk.nil, ?_, ?_, Or.inr rfl⟩
              · rw [SimpleGraph.Walk.isPath_def]
                simp [SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil, G_root.graph.adj.ne_of_adj hadj]
              · intro x hx; cases hx
          choose varphi hvp_path hvp_avoid hvp_loc using hpick_path
          refine ⟨{
            phi := id
            phi_maps := fun x hx => by
              rcases Finset.mem_union.mp hx with hxU | hxk
              · rcases Finset.mem_biUnion.mp hxU with ⟨u, _, hxu⟩
                exact Finset.mem_range.mpr (M.branch_subset u x (hVB u (hSV u hxu)))
              · exact Finset.range_mono hk hxk
            phi_inj := fun _ _ _ _ h => h
            phi_roots := fun r hr => ⟨hr, rfl⟩
            varphi := varphi
            varphi_isPath := hvp_path
            intern_avoid_branch := fun a b hlt hab x hx hmem => hvp_avoid a b hlt hab x hmem hx
            intern_disjoint := fun a₁ b₁ h1 ha1 a₂ b₂ h2 ha2 hne x hx1 hx2 => by
              rcases hvp_loc a₁ b₁ h1 ha1 with ⟨u₁, hu₁, hloc₁, pw₁, hpw₁_path, hpw₁_eq, hpw₁_int, hpw₁_disj⟩ | hnil₁
              · rcases hvp_loc a₂ b₂ h2 ha2 with ⟨u₂, hu₂, hloc₂, pw₂, hpw₂_path, hpw₂_eq, hpw₂_int, _⟩ | hnil₂
                · by_cases hu12 : u₁ = u₂
                  · subst hu12
                    have hne_sym : s(a₂, b₂) ≠ s(a₁, b₁) := by
                      intro heq
                      rw [Sym2.eq_iff] at heq
                      rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
                      · exact hne rfl
                      · omega
                    rw [hpw₁_eq, hliftWalk_supp] at hx1
                    rw [hpw₂_eq, hliftWalk_supp] at hx2
                    exact hpw₁_disj a₂ b₂ hu₂ hne_sym pw₂ hpw₂_path hpw₂_int x hx1 hx2
                  · exact Finset.disjoint_left.mp (hV_disj u₁ u₂ hu12)
                      (hloc₁ x (List.mem_of_mem_tail (List.mem_of_mem_dropLast hx1)))
                      (hloc₂ x (List.mem_of_mem_tail (List.mem_of_mem_dropLast hx2)))
                · rw [hnil₂] at hx2; simp at hx2
              · rw [hnil₁] at hx1; simp at hx1 }⟩
      -- Step 6: Apply `hfolio_del` to get `M' : RootedTopoMinor H_top (G_root.deleteVerts {v})`
      -- and reconstruct `RowModel H' R`!
      obtain ⟨M'⟩ := hfolio_del H_top hInDelta
      -- Every root `i < k` is fixed by `M'.phi`: `M'.phi i = i`!
      have hM'_root : ∀ i < k, M'.phi i = i := fun i hi => by
        have h := (M'.phi_roots i (Finset.mem_range.mpr hi)).2
        exact h.symm
      -- Every vertex in `M'.realization` is `< H.n` and `≠ v`!
      have hM'_phi_ok : ∀ x ∈ V_top, M'.phi x < H.n ∧ M'.phi x ≠ v := fun x hx => by
        have h := FinSimpleGraph.mem_deleteVerts_verts.mp (M'.phi_maps x hx)
        exact ⟨Finset.mem_range.mp h.1, fun heq => h.2 (Finset.mem_singleton.mpr heq)⟩
      -- Oriented `TS_br u` edge pairs:
      let tsPairs (u : Fin R.n) : Finset (ℕ × ℕ) :=
        (S_br u ×ˢ S_br u).filter fun e => e.1 < e.2 ∧ (TS_br u).Adj e.1 e.2
      -- For any `a b` with `adj_top.Adj a b`, define the undirected walk `mWalk a b : (G_root.deleteVerts {v}).graph.adj.Walk (M'.phi a) (M'.phi b)`.
      let mWalk (a b : ℕ) (hab : adj_top.Adj a b) :
          (G_root.deleteVerts {v}).graph.adj.Walk (M'.phi a) (M'.phi b) :=
        if hlt : a < b then M'.varphi a b hlt hab
        else (M'.varphi b a (lt_of_le_of_ne (not_lt.mp hlt) (adj_top.ne_of_adj hab).symm) hab.symm).reverse
      have hmWalk_path : ∀ a b (hab : adj_top.Adj a b), (mWalk a b hab).IsPath := fun a b hab => by
        dsimp only [mWalk]; split_ifs with hlt
        · exact M'.varphi_isPath a b hlt hab
        · exact (M'.varphi_isPath b a _ hab.symm).reverse
      have hmWalk_supp_ok : ∀ a b (hab : adj_top.Adj a b),
          ∀ x ∈ (mWalk a b hab).support, x < H.n ∧ x ≠ v := by
        intro a b hab x hx
        have hwalk_v : ∀ {s t : ℕ} (w : (G_root.deleteVerts {v}).graph.adj.Walk s t),
            s ∈ (G_root.deleteVerts {v}).graph.verts → ∀ z ∈ w.support, z ∈ (G_root.deleteVerts {v}).graph.verts := by
          intro s t w; induction w with
          | nil => intro hs z hz; simp at hz; exact hz ▸ hs
          | @cons s₁ s₂ _ h12 _ ih =>
            intro hs z hz; rcases List.mem_cons.mp hz with rfl | hz'
            · exact hs
            · exact ih ((G_root.deleteVerts {v}).graph.adj_verts s₁ s₂ h12).2 z hz'
        have hx' := hwalk_v (mWalk a b hab) (M'.phi_maps a (hadj_top_verts a b hab).1) x hx
        have hx'' := FinSimpleGraph.mem_deleteVerts_verts.mp hx'
        exact ⟨Finset.mem_range.mp hx''.1, fun heq => hx''.2 (Finset.mem_singleton.mpr heq)⟩
      -- Reconstruct branch `B_new u` in `H - {v}`:
      -- `M'.phi '' S_br u` ∪ tree-edge paths `mWalk e.1 e.2` (`e ∈ tsPairs u`) ∪ join-edge path prefixes `(mWalk (jA p) (jB p)).support.dropLast` (`p ∈ rEdges`, `p.1 = u`)!
      let B_new (u : Fin R.n) : Finset ℕ :=
        (S_br u).image M'.phi ∪
        ((tsPairs u).biUnion fun e =>
          if he : e.1 < e.2 ∧ (TS_br u).Adj e.1 e.2 then
            (M'.varphi e.1 e.2 he.1 (Or.inl ⟨u, he.2⟩)).support.toFinset
          else ∅) ∪
        ((rEdges.filter fun p => p.1 = u).biUnion fun p =>
          if hp : p ∈ rEdges then
            (mWalk (jA p) (jB p) (Or.inr ⟨p, hp, Or.inl ⟨rfl, rfl⟩⟩)).support.dropLast.toFinset
          else ∅)
      -- Helper: any vertex of `B_new u` is either in `M'.phi '' S_br u`, or an internal vertex of a
      -- `tsPairs u` path, or an internal vertex of a join path `p ∈ rEdges` with `p.1 = u`!
      have hBnew_cases : ∀ u x, x ∈ B_new u →
          (∃ s ∈ S_br u, M'.phi s = x) ∨
          (∃ e ∈ tsPairs u, ∃ he : e.1 < e.2 ∧ (TS_br u).Adj e.1 e.2,
            x ∈ (M'.varphi e.1 e.2 he.1 (Or.inl ⟨u, he.2⟩)).support.tail.dropLast) ∨
          (∃ p, ∃ hp : p ∈ rEdges, p.1 = u ∧
            x ∈ (mWalk (jA p) (jB p) (Or.inr ⟨p, hp, Or.inl ⟨rfl, rfl⟩⟩)).support.tail.dropLast) := by
        intro u x hx
        simp only [B_new, Finset.mem_union, Finset.mem_image, Finset.mem_biUnion, Finset.mem_filter] at hx
        rcases hx with (⟨s, hs, rfl⟩ | ⟨e, he_mem, hxe⟩) | ⟨p, ⟨hp, rfl⟩, hxp⟩
        · exact Or.inl ⟨s, hs, rfl⟩
        · have he : e.1 < e.2 ∧ (TS_br u).Adj e.1 e.2 := (Finset.mem_filter.mp he_mem).2
          split_ifs at hxe
          rw [List.mem_toFinset] at hxe
          by_cases h1 : x = M'.phi e.1
          · exact Or.inl ⟨e.1, (hTS_sub u e.1 e.2 he.2).1, h1.symm⟩
          · by_cases h2 : x = M'.phi e.2
            · exact Or.inl ⟨e.2, (hTS_sub u e.1 e.2 he.2).2, h2.symm⟩
            · right; left; refine ⟨e, he_mem, he, ?_⟩
              cases hs : (M'.varphi e.1 e.2 he.1 (Or.inl ⟨u, he.2⟩)).support with
              | nil => exact absurd hs (SimpleGraph.Walk.support_ne_nil _)
              | cons aa as =>
                have haa : aa = M'.phi e.1 := walk_support_head_eq (M'.varphi e.1 e.2 he.1 (Or.inl ⟨u, he.2⟩)) hs
                rw [hs] at hxe
                rcases List.mem_cons.mp hxe with rfl | hxas
                · exact absurd haa h1
                · cases has : as with
                  | nil => rw [has] at hxas; simp at hxas
                  | cons bb bs =>
                    rw [has] at hxas
                    have hgl : (bb :: bs).getLast (List.cons_ne_nil _ _) = M'.phi e.2 :=
                      walk_support_last_eq (M'.varphi e.1 e.2 he.1 (Or.inl ⟨u, he.2⟩)) (hs.trans (congrArg (aa :: ·) has))
                    rw [← List.dropLast_append_getLast (List.cons_ne_nil bb bs), List.mem_append, List.mem_singleton] at hxas
                    exact hxas.resolve_right (hgl ▸ h2)
        · split_ifs at hxp
          rw [List.mem_toFinset] at hxp
          by_cases h1 : x = M'.phi (jA p)
          · exact Or.inl ⟨jA p, hjA_in_S p hp, h1.symm⟩
          · right; right; refine ⟨p, hp, rfl, ?_⟩
            cases hs : (mWalk (jA p) (jB p) (Or.inr ⟨p, hp, Or.inl ⟨rfl, rfl⟩⟩)).support with
            | nil => exact absurd hs (SimpleGraph.Walk.support_ne_nil _)
            | cons aa as =>
              have haa : aa = M'.phi (jA p) :=
                walk_support_head_eq (mWalk (jA p) (jB p) (Or.inr ⟨p, hp, Or.inl ⟨rfl, rfl⟩⟩)) hs
              cases has : as with
              | nil => rw [hs, has] at hxp; simp at hxp
              | cons bb bs =>
                rw [hs, has, List.dropLast_cons_of_ne_nil (List.cons_ne_nil _ _)] at hxp
                rcases List.mem_cons.mp hxp with rfl | hrest
                · exact absurd haa h1
                · exact hrest
      -- Note: internal vertices of `mWalk a b hab` equal internal vertices of `M'.varphi (min a b) (max a b)`!
      have hmWalk_intern_avoid : ∀ a b (hab : adj_top.Adj a b) y, y ∈ V_top →
          M'.phi y ∉ (mWalk a b hab).support.tail.dropLast := by
        intro a b hab y hy hmem
        dsimp only [mWalk] at hmem
        split_ifs at hmem with hlt
        · exact M'.intern_avoid_branch a b hlt hab y hy hmem
        · have hrev : ∀ {s t : ℕ} (w : (G_root.deleteVerts {v}).graph.adj.Walk s t),
              w.reverse.support.tail.dropLast = w.support.tail.dropLast.reverse := by
            intro s t w
            rw [SimpleGraph.Walk.support_reverse]
            cases hs : w.support with
            | nil => exact absurd hs (SimpleGraph.Walk.support_ne_nil _)
            | cons x xs =>
              cases xs with
              | nil => simp
              | cons y ys =>
                have hrt : ∀ l : List ℕ, l.reverse.tail = l.dropLast.reverse := by
                  intro l; induction l with
                  | nil => rfl
                  | cons c cl ih =>
                    cases cl with
                    | nil => rfl
                    | cons d dl =>
                      rw [List.dropLast_cons_of_ne_nil (by simp), List.reverse_cons,
                        List.tail_append_of_ne_nil (by simp), ih, List.reverse_cons]
                rw [List.reverse_cons, List.tail_append_of_ne_nil (by simp),
                  List.dropLast_append_of_ne_nil (by simp), List.dropLast_singleton, List.append_nil,
                  List.tail_cons, hrt]
          rw [hrev, List.mem_reverse] at hmem
          exact M'.intern_avoid_branch b a _ hab.symm y hy hmem
      have hmWalk_intern_disj : ∀ a₁ b₁ (h1 : adj_top.Adj a₁ b₁) a₂ b₂ (h2 : adj_top.Adj a₂ b₂),
          s(a₁, b₁) ≠ s(a₂, b₂) → ∀ x,
          x ∈ (mWalk a₁ b₁ h1).support.tail.dropLast → x ∉ (mWalk a₂ b₂ h2).support.tail.dropLast := by
        intro a₁ b₁ h1 a₂ b₂ h2 hne x hx1 hx2
        have hrev : ∀ {s t : ℕ} (w : (G_root.deleteVerts {v}).graph.adj.Walk s t),
            w.reverse.support.tail.dropLast = w.support.tail.dropLast.reverse := by
          intro s t w; rw [SimpleGraph.Walk.support_reverse]
          cases hs : w.support with
          | nil => exact absurd hs (SimpleGraph.Walk.support_ne_nil _)
          | cons c cs =>
            cases cs with
            | nil => simp
            | cons d ds =>
              have hrt : ∀ l : List ℕ, l.reverse.tail = l.dropLast.reverse := by
                intro l; induction l with
                | nil => rfl
                | cons e el ih =>
                  cases el with
                  | nil => rfl
                  | cons f fl =>
                    rw [List.dropLast_cons_of_ne_nil (by simp), List.reverse_cons,
                      List.tail_append_of_ne_nil (by simp), ih, List.reverse_cons]
              rw [List.reverse_cons, List.tail_append_of_ne_nil (by simp),
                List.dropLast_append_of_ne_nil (by simp), List.dropLast_singleton, List.append_nil,
                List.tail_cons, hrt]
        dsimp only [mWalk] at hx1 hx2
        split_ifs at hx1 with hlt1 <;> split_ifs at hx2 with hlt2
        · exact M'.intern_disjoint a₁ b₁ hlt1 h1 a₂ b₂ hlt2 h2
            (fun heq => hne (by rcases Prod.mk.inj heq with ⟨rfl, rfl⟩; rfl)) x hx1 hx2
        · rw [hrev, List.mem_reverse] at hx2
          exact M'.intern_disjoint a₁ b₁ hlt1 h1 b₂ a₂ _ h2.symm
            (fun heq => hne (by rcases Prod.mk.inj heq with ⟨rfl, rfl⟩; exact Sym2.eq_swap)) x hx1 hx2
        · rw [hrev, List.mem_reverse] at hx1
          exact M'.intern_disjoint b₁ a₁ _ h1.symm a₂ b₂ hlt2 h2
            (fun heq => hne (by rcases Prod.mk.inj heq with ⟨rfl, rfl⟩; exact Sym2.eq_swap)) x hx1 hx2
        · rw [hrev, List.mem_reverse] at hx1 hx2
          exact M'.intern_disjoint b₁ a₁ _ h1.symm b₂ a₂ _ h2.symm
            (fun heq => hne (by rcases Prod.mk.inj heq with ⟨rfl, rfl⟩; rfl)) x hx1 hx2
      -- Map `B_new u` into `H'` via `ofH`!
      have hBnew_ok : ∀ u, ∀ x ∈ B_new u, x < H.n ∧ x ≠ v := by
        intro u x hx
        rcases hBnew_cases u x hx with ⟨s, hs, rfl⟩ | ⟨e, _, he, hxe⟩ | ⟨p, hp, _, hxp⟩
        · exact hM'_phi_ok s (Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨u, Finset.mem_univ _, hs⟩))
        · have hmem : x ∈ (M'.varphi e.1 e.2 he.1 (Or.inl ⟨u, he.2⟩)).support :=
            List.mem_of_mem_tail (List.mem_of_mem_dropLast hxe)
          have hm := hmWalk_supp_ok e.1 e.2 (Or.inl ⟨u, he.2⟩) x (by simpa [mWalk, he.1] using hmem)
          exact hm
        · exact hmWalk_supp_ok (jA p) (jB p) (Or.inr ⟨p, hp, Or.inl ⟨rfl, rfl⟩⟩) x
            (List.mem_of_mem_tail (List.mem_of_mem_dropLast hxp))
      have hBnew_disj : ∀ u w : Fin R.n, u ≠ w → Disjoint (B_new u) (B_new w) := by
        intro u w huw
        rw [Finset.disjoint_left]; intro x hxu hxw
        have hS_disj : Disjoint (S_br u) (S_br w) :=
          (M.branch_disjoint u w huw).mono ((hSV u).trans (hVB u)) ((hSV w).trans (hVB w))
        have hts_ne_ts : ∀ (e₁ e₂ : ℕ × ℕ), (TS_br u).Adj e₁.1 e₁.2 → (TS_br w).Adj e₂.1 e₂.2 →
            s(e₁.1, e₁.2) ≠ s(e₂.1, e₂.2) := fun e₁ e₂ h1 h2 heq => by
          rw [Sym2.eq_iff] at heq
          rcases heq with ⟨h, _⟩ | ⟨h, _⟩
          · exact Finset.disjoint_left.mp hS_disj (hTS_sub u _ _ h1).1 (h ▸ (hTS_sub w _ _ h2).1)
          · exact Finset.disjoint_left.mp hS_disj (hTS_sub u _ _ h1).1 (h ▸ (hTS_sub w _ _ h2).2)
        have hts_ne_j : ∀ (u' : Fin R.n) (e : ℕ × ℕ) (p : Fin R.n × Fin R.n), (TS_br u').Adj e.1 e.2 → p ∈ rEdges →
            s(e.1, e.2) ≠ s(jA p, jB p) := fun u' e p h1 hp heq => by
          have hpne : p.1 ≠ p.2 := Fin.ne_of_val_ne (Nat.ne_of_lt (Finset.mem_filter.mp hp).2.1)
          rw [Sym2.eq_iff] at heq
          rcases heq with ⟨hA, hB⟩ | ⟨hA, hB⟩
          · have h1u : jA p ∈ M.branch u' := hA ▸ hVB u' (hSV u' (hTS_sub u' _ _ h1).1)
            have h2u : jB p ∈ M.branch u' := hB ▸ hVB u' (hSV u' (hTS_sub u' _ _ h1).2)
            by_cases h : p.1 = u'
            · exact Finset.disjoint_left.mp (M.branch_disjoint u' p.2 (h ▸ hpne)) h2u (hjSpec p hp).2.1
            · exact Finset.disjoint_left.mp (M.branch_disjoint u' p.1 (Ne.symm h)) h1u (hjSpec p hp).1
          · have h1u : jB p ∈ M.branch u' := hA ▸ hVB u' (hSV u' (hTS_sub u' _ _ h1).1)
            have h2u : jA p ∈ M.branch u' := hB ▸ hVB u' (hSV u' (hTS_sub u' _ _ h1).2)
            by_cases h : p.1 = u'
            · exact Finset.disjoint_left.mp (M.branch_disjoint u' p.2 (h ▸ hpne)) h1u (hjSpec p hp).2.1
            · exact Finset.disjoint_left.mp (M.branch_disjoint u' p.1 (Ne.symm h)) h2u (hjSpec p hp).1
        have hj_ne_j : ∀ p₁ p₂, p₁ ∈ rEdges → p₂ ∈ rEdges → p₁.1 = u → p₂.1 = w →
            s(jA p₁, jB p₁) ≠ s(jA p₂, jB p₂) := fun p₁ p₂ hp1 hp2 h1u h2w heq => by
          rw [Sym2.eq_iff] at heq
          rcases heq with ⟨hA, _⟩ | ⟨hAB, hBA⟩
          · exact Finset.disjoint_left.mp (M.branch_disjoint u w huw)
              (h1u ▸ (hjSpec p₁ hp1).1) (hA ▸ h2w ▸ (hjSpec p₂ hp2).1)
          · -- `jA p₁ = jB p₂` (`∈ branch u ∩ branch p₂.2`) and `jB p₁ = jA p₂` (`∈ branch p₁.2 ∩ branch w`),
            -- so `p₂.2 = u` and `p₁.2 = w`, contradicting `u = p₁.1 < p₁.2 = w = p₂.1 < p₂.2 = u`!
            have hu_eq : u = p₂.2 := by
              by_contra hne
              exact Finset.disjoint_left.mp (M.branch_disjoint u p₂.2 hne) (h1u ▸ (hjSpec p₁ hp1).1) (hAB ▸ (hjSpec p₂ hp2).2.1)
            have hw_eq : w = p₁.2 := by
              by_contra hne
              exact Finset.disjoint_left.mp (M.branch_disjoint w p₁.2 hne) (h2w ▸ (hjSpec p₂ hp2).1) (hBA.symm ▸ (hjSpec p₁ hp1).2.1)
            have hlt1 := (Finset.mem_filter.mp hp1).2.1
            have hlt2 := (Finset.mem_filter.mp hp2).2.1
            rw [h1u, ← hw_eq] at hlt1; rw [h2w, ← hu_eq] at hlt2; omega
        rcases hBnew_cases u x hxu with ⟨s₁, hs₁, hs1_eq⟩ | ⟨e₁, _, he₁, hxe₁⟩ | ⟨p₁, hp₁, hp1u, hxp₁⟩ <;>
        rcases hBnew_cases w x hxw with ⟨s₂, hs₂, heq⟩ | ⟨e₂, _, he₂, hxe₂⟩ | ⟨p₂, hp₂, hp2w, hxp₂⟩
        · have hs12 : s₁ = s₂ := M'.phi_inj s₁ (Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨u, Finset.mem_univ _, hs₁⟩))
            s₂ (Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨w, Finset.mem_univ _, hs₂⟩)) (hs1_eq.trans heq.symm)
          exact Finset.disjoint_left.mp hS_disj hs₁ (hs12 ▸ hs₂)
        · exact M'.intern_avoid_branch e₂.1 e₂.2 he₂.1 (Or.inl ⟨w, he₂.2⟩) s₁
            (Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨u, Finset.mem_univ _, hs₁⟩)) (hs1_eq ▸ hxe₂)
        · exact hmWalk_intern_avoid (jA p₂) (jB p₂) (Or.inr ⟨p₂, hp₂, Or.inl ⟨rfl, rfl⟩⟩) s₁
            (Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨u, Finset.mem_univ _, hs₁⟩)) (hs1_eq ▸ hxp₂)
        · exact M'.intern_avoid_branch e₁.1 e₁.2 he₁.1 (Or.inl ⟨u, he₁.2⟩) s₂
            (Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨w, Finset.mem_univ _, hs₂⟩)) (heq ▸ hxe₁)
        · exact hmWalk_intern_disj e₁.1 e₁.2 (Or.inl ⟨u, he₁.2⟩) e₂.1 e₂.2 (Or.inl ⟨w, he₂.2⟩)
            (hts_ne_ts e₁ e₂ he₁.2 he₂.2) x (by simpa [mWalk, he₁.1] using hxe₁) (by simpa [mWalk, he₂.1] using hxe₂)
        · exact hmWalk_intern_disj e₁.1 e₁.2 (Or.inl ⟨u, he₁.2⟩) (jA p₂) (jB p₂) (Or.inr ⟨p₂, hp₂, Or.inl ⟨rfl, rfl⟩⟩)
            (hts_ne_j u e₁ p₂ he₁.2 hp₂) x (by simpa [mWalk, he₁.1] using hxe₁) hxp₂
        · exact hmWalk_intern_avoid (jA p₁) (jB p₁) (Or.inr ⟨p₁, hp₁, Or.inl ⟨rfl, rfl⟩⟩) s₂
            (Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨w, Finset.mem_univ _, hs₂⟩)) (heq ▸ hxp₁)
        · exact hmWalk_intern_disj (jA p₁) (jB p₁) (Or.inr ⟨p₁, hp₁, Or.inl ⟨rfl, rfl⟩⟩) e₂.1 e₂.2 (Or.inl ⟨w, he₂.2⟩)
            (hts_ne_j w e₂ p₁ he₂.2 hp₁).symm x hxp₁ (by simpa [mWalk, he₂.1] using hxe₂)
        · exact hmWalk_intern_disj (jA p₁) (jB p₁) (Or.inr ⟨p₁, hp₁, Or.inl ⟨rfl, rfl⟩⟩)
            (jA p₂) (jB p₂) (Or.inr ⟨p₂, hp₂, Or.inl ⟨rfl, rfl⟩⟩)
            (hj_ne_j p₁ p₂ hp₁ hp₂ hp1u hp2w) x hxp₁ hxp₂
      -- Every `B_new u` is connected in `(G_root.deleteVerts {v}).graph.adj`!
      have hBnew_conn : ∀ u : Fin R.n, ((G_root.deleteVerts {v}).graph.adj.induce (B_new u : Set ℕ)).Connected := by
        intro u
        have hrep_S : rep u ∈ S_br u := hKS u (Finset.mem_insert_self _ _)
        let r0 : ℕ := M'.phi (rep u)
        have hr0 : r0 ∈ B_new u :=
          Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_image_of_mem _ hrep_S))
        have : Nonempty (B_new u : Set ℕ) := ⟨⟨r0, hr0⟩⟩
        have hlift_seg : ∀ {s t : ℕ} (w : (G_root.deleteVerts {v}).graph.adj.Walk s t)
            (hsub : ∀ z ∈ w.support, z ∈ B_new u),
            ((G_root.deleteVerts {v}).graph.adj.induce (B_new u : Set ℕ)).Reachable
              ⟨s, hsub s w.start_mem_support⟩ ⟨t, hsub t w.end_mem_support⟩ := by
          intro s t w; induction w with
          | nil => intro _; exact SimpleGraph.Reachable.refl _
          | @cons s₁ s₂ _ h12 _ ih =>
            intro hsub
            have hstep : ((G_root.deleteVerts {v}).graph.adj.induce (B_new u : Set ℕ)).Adj
                ⟨s₁, hsub s₁ (by simp)⟩ ⟨s₂, hsub s₂ (by simp)⟩ := h12
            exact hstep.reachable.trans (ih fun z hz => hsub z (List.mem_cons_of_mem s₁ hz))
        -- Every `M'.phi s` (`s ∈ S_br u`) reaches `r0` via `TS_br u`'s tree connectivity!
        have hS_reach : ∀ s (hs : s ∈ S_br u),
            ((G_root.deleteVerts {v}).graph.adj.induce (B_new u : Set ℕ)).Reachable
              ⟨M'.phi s, Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_image_of_mem _ hs))⟩ ⟨r0, hr0⟩ := by
          suffices ∀ (a b : (S_br u : Set ℕ)), ((TS_br u).induce (S_br u : Set ℕ)).Walk a b →
              ((G_root.deleteVerts {v}).graph.adj.induce (B_new u : Set ℕ)).Reachable
                ⟨M'.phi a.1, Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_image_of_mem _ a.2))⟩
                ⟨M'.phi b.1, Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_image_of_mem _ b.2))⟩ by
            intro s hs
            obtain ⟨pw⟩ := (hTS_tree u).connected.preconnected ⟨s, hs⟩ ⟨rep u, hrep_S⟩
            exact this ⟨s, hs⟩ ⟨rep u, hrep_S⟩ pw
          intro a b pw
          induction pw with
          | nil => exact SimpleGraph.Reachable.refl _
          | @cons a b c hab _ ih =>
            have hwalk_sub : ∀ z ∈ (mWalk a.1 b.1 (Or.inl ⟨u, hab⟩)).support, z ∈ B_new u := by
              intro z hz
              dsimp only [mWalk] at hz
              split_ifs at hz with hlt
              · refine Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨(a.1, b.1), ?_, ?_⟩))
                · exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨a.2, b.2⟩, hlt, hab⟩
                · dsimp only; split_ifs with hcond
                  · exact List.mem_toFinset.mpr hz
                  · exact absurd ⟨hlt, hab⟩ hcond
              · rw [SimpleGraph.Walk.support_reverse, List.mem_reverse] at hz
                have hgt : b.1 < a.1 := lt_of_le_of_ne (not_lt.mp hlt) ((TS_br u).ne_of_adj hab).symm
                refine Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨(b.1, a.1), ?_, ?_⟩))
                · exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨b.2, a.2⟩, hgt, hab.symm⟩
                · dsimp only; split_ifs with hcond
                  · exact List.mem_toFinset.mpr hz
                  · exact absurd ⟨hgt, hab.symm⟩ hcond
            exact (hlift_seg (mWalk a.1 b.1 (Or.inl ⟨u, hab⟩)) hwalk_sub).trans ih
        -- Every `x ∈ B_new u` reaches `r0`!
        have hall_reach : ∀ x : (B_new u : Set ℕ),
            ((G_root.deleteVerts {v}).graph.adj.induce (B_new u : Set ℕ)).Reachable x ⟨r0, hr0⟩ := by
          intro ⟨x, hx⟩
          change x ∈ B_new u at hx
          simp only [B_new, Finset.mem_union, Finset.mem_image, Finset.mem_biUnion, Finset.mem_filter] at hx
          rcases hx with (⟨s, hs, rfl⟩ | ⟨e, he_mem, hxe⟩) | ⟨p, ⟨hp, rfl⟩, hxp⟩
          · exact hS_reach s hs
          · have he : e.1 < e.2 ∧ (TS_br u).Adj e.1 e.2 := (Finset.mem_filter.mp he_mem).2
            split_ifs at hxe
            rw [List.mem_toFinset] at hxe
            let w := M'.varphi e.1 e.2 he.1 (Or.inl ⟨u, he.2⟩)
            have hw_sub : ∀ z ∈ w.support, z ∈ B_new u := fun z hz =>
              Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_biUnion.mpr
                ⟨e, he_mem, by split_ifs; exact List.mem_toFinset.mpr hz⟩))
            have hreach_e1 := hlift_seg (w.takeUntil x hxe) fun z hz => hw_sub z (SimpleGraph.Walk.support_takeUntil_subset_support w hxe hz)
            exact hreach_e1.symm.trans (hS_reach e.1 (hTS_sub u e.1 e.2 he.2).1)
          · split_ifs at hxp
            rw [List.mem_toFinset] at hxp
            let w := mWalk (jA p) (jB p) (Or.inr ⟨p, hp, Or.inl ⟨rfl, rfl⟩⟩)
            have hx_s : x ∈ w.support := List.mem_of_mem_dropLast hxp
            have htake_sub : ∀ z ∈ (w.takeUntil x hx_s).support, z ∈ B_new p.1 := fun z hz => by
              have hz_dl : z ∈ w.support.dropLast :=
                walk_takeUntil_mem_dropLast w (hmWalk_path (jA p) (jB p) (Or.inr ⟨p, hp, Or.inl ⟨rfl, rfl⟩⟩)) hxp hz
              exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr
                ⟨p, Finset.mem_filter.mpr ⟨hp, rfl⟩, by split_ifs; exact List.mem_toFinset.mpr hz_dl⟩)
            have hreach_jA := hlift_seg (w.takeUntil x hx_s) htake_sub
            exact hreach_jA.symm.trans (hS_reach (jA p) (hjA_in_S p hp))
        exact ⟨fun a b => (hall_reach a).trans (hall_reach b).symm⟩
      -- Assemble `RowModel H' R` via `ofH`!
      refine ⟨RowModel.mkOfAdj (fun u => (B_new u).image ofH)
        (fun u i hi => by
          rcases Finset.mem_image.mp hi with ⟨x, hx, rfl⟩
          rw [hH'_n]; exact hofH_lt x (hBnew_ok u x hx).1 (hBnew_ok u x hx).2)
        (fun u => by
          have hconn := hBnew_conn u
          rcases hconn.nonempty with ⟨⟨x₀, hx₀⟩⟩
          have : Nonempty (((B_new u).image ofH : Finset ℕ) : Set ℕ) :=
            ⟨⟨ofH x₀, Finset.mem_image_of_mem _ hx₀⟩⟩
          refine ⟨fun a b => ?_⟩
          rcases Finset.mem_image.mp a.2 with ⟨xa, hxa, ha_eq⟩
          rcases Finset.mem_image.mp b.2 with ⟨xb, hxb, hb_eq⟩
          rcases hconn.preconnected ⟨xa, hxa⟩ ⟨xb, hxb⟩ with ⟨p⟩
          suffices ∀ {x y : (B_new u : Set ℕ)}
              (_ : ((G_root.deleteVerts {v}).graph.adj.induce (B_new u : Set ℕ)).Walk x y),
              (H'.adj.induce ((B_new u).image ofH : Set ℕ)).Reachable
                ⟨ofH x.1, Finset.mem_image_of_mem _ x.2⟩
                ⟨ofH y.1, Finset.mem_image_of_mem _ y.2⟩ by
            have ha' : (⟨ofH xa, Finset.mem_image_of_mem _ hxa⟩ :
                ((B_new u).image ofH : Set ℕ)) = a := Subtype.ext ha_eq
            have hb' : (⟨ofH xb, Finset.mem_image_of_mem _ hxb⟩ :
                ((B_new u).image ofH : Set ℕ)) = b := Subtype.ext hb_eq
            rw [← ha', ← hb']; exact this p
          intro x y p; induction p with
          | nil => exact SimpleGraph.Reachable.refl _
          | @cons x₁ x₂ _ hadj _ ih =>
            have hx1 := hBnew_ok u x₁.1 x₁.2
            have hx2 := hBnew_ok u x₂.1 x₂.2
            have hstep : (H'.adj.induce ((B_new u).image ofH : Set ℕ)).Adj
                ⟨ofH x₁.1, Finset.mem_image_of_mem _ x₁.2⟩
                ⟨ofH x₂.1, Finset.mem_image_of_mem _ x₂.2⟩ :=
              (hH'_adj _ _).mpr ⟨hofH_lt x₁.1 hx1.1 hx1.2, hofH_lt x₂.1 hx2.1 hx2.2, by
                change H.adj.Adj (toH (ofH x₁.1)) (toH (ofH x₂.1))
                rw [hto_of x₁.1 hx1.1 hx1.2, hto_of x₂.1 hx2.1 hx2.2]
                exact (FinSimpleGraph.deleteVerts_adj_iff.mp hadj).1⟩
            exact hstep.reachable.trans ih)
        (fun u w huw => by
          rw [Finset.disjoint_left]; intro i hi1 hi2
          rcases Finset.mem_image.mp hi1 with ⟨a, ha, rfl⟩
          rcases Finset.mem_image.mp hi2 with ⟨b, hb, heq⟩
          have hab : a = b := by
            have := congrArg toH heq
            rw [hto_of a (hBnew_ok u a ha).1 (hBnew_ok u a ha).2,
                hto_of b (hBnew_ok w b hb).1 (hBnew_ok w b hb).2] at this
            exact this.symm
          subst hab; exact Finset.disjoint_left.mp (hBnew_disj u w huw) ha hb)
        (fun u => by
          ext i; simp only [Finset.mem_inter, Finset.mem_image]
          constructor
          · rintro ⟨⟨x, hx, rfl⟩, hi_rng⟩
            have hi_k : ofH x < k := Finset.mem_range.mp hi_rng
            have hx_eq : x = ofH x := by
              calc x = toH (ofH x) := (hto_of x (hBnew_ok u x hx).1 (hBnew_ok u x hx).2).symm
                _ = ofH x := htoH_fix _ hi_k
            have hx_k : x < k := hx_eq ▸ hi_k
            have hx_phi : M'.phi x = x := hM'_root x hx_k
            rcases hBnew_cases u x hx with ⟨s, hs, hse⟩ | ⟨e, _, he, hxe⟩ | ⟨p, hp, _, hxp⟩
            · have hsx : s = x := M'.phi_inj s (Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨u, Finset.mem_univ _, hs⟩))
                x (Finset.mem_union_right _ (Finset.mem_range.mpr hx_k)) (hse.trans hx_phi.symm)
              rw [← hx_eq, ← M.branch_inter_names u]
              exact Finset.mem_inter.mpr ⟨hsx ▸ hVB u (hSV u hs), Finset.mem_range.mpr hx_k⟩
            · exfalso
              exact M'.intern_avoid_branch e.1 e.2 he.1 (Or.inl ⟨u, he.2⟩) x
                (Finset.mem_union_right _ (Finset.mem_range.mpr hx_k)) (hx_phi.symm ▸ hxe)
            · exfalso
              exact hmWalk_intern_avoid (jA p) (jB p) (Or.inr ⟨p, hp, Or.inl ⟨rfl, rfl⟩⟩) x
                (Finset.mem_union_right _ (Finset.mem_range.mpr hx_k)) (hx_phi.symm ▸ hxp)
          · intro hi_lab
            have hi_rng := R.label_subset u hi_lab
            have hi_k : i < k := Finset.mem_range.mp hi_rng
            have hi_S : i ∈ S_br u :=
              hKS u (Finset.mem_insert_of_mem (Finset.mem_union_left _ (Finset.mem_union_left _ hi_lab)))
            have hi_Bnew : i ∈ B_new u :=
              Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨i, hi_S, hM'_root i hi_k⟩))
            exact ⟨⟨i, hi_Bnew, hofH_fix i hi_k⟩, hi_rng⟩)
        (fun u w huw => by
          -- Orient `(u, w)` as `p ∈ rEdges`, take the penultimate vertex of `mWalk (jA p) (jB p)`!
          have hlast_edge' : ∀ {s t : ℕ} (q : (G_root.deleteVerts {v}).graph.adj.Walk s t),
              0 < q.length → ∃ x ∈ q.support.dropLast, (G_root.deleteVerts {v}).graph.adj.Adj x t := by
            intro s t q; induction q with
            | nil => intro h; simp at h
            | @cons a b c hab rest ih =>
              intro _
              cases rest with
              | nil => exact ⟨a, by simp, hab⟩
              | @cons _ d _ hbd r' =>
                obtain ⟨x, hx, hxt⟩ := ih (by simp)
                refine ⟨x, ?_, hxt⟩
                rw [SimpleGraph.Walk.support_cons, List.dropLast_cons_of_ne_nil (SimpleGraph.Walk.support_ne_nil _)]
                exact List.mem_cons_of_mem a hx
          rcases lt_or_gt_of_ne (Fin.val_ne_of_ne huw.ne) with hlt | hgt
          · let p : Fin R.n × Fin R.n := (u, w)
            have hp : p ∈ rEdges := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt, huw⟩
            let q := mWalk (jA p) (jB p) (Or.inr ⟨p, hp, Or.inl ⟨rfl, rfl⟩⟩)
            have hq_pos : 0 < q.length := by
              by_contra h0
              have hq0 : q.length = 0 := by omega
              have heq : M'.phi (jA p) = M'.phi (jB p) := SimpleGraph.Walk.eq_of_length_eq_zero hq0
              have hj_eq := M'.phi_inj (jA p) (hadj_top_verts _ _ (Or.inr ⟨p, hp, Or.inl ⟨rfl, rfl⟩⟩)).1
                (jB p) (hadj_top_verts _ _ (Or.inr ⟨p, hp, Or.inl ⟨rfl, rfl⟩⟩)).2 heq
              exact Finset.disjoint_left.mp (M.branch_disjoint u w huw.ne) (hjSpec p hp).1 (hj_eq ▸ (hjSpec p hp).2.1)
            obtain ⟨x, hxdl, hxt⟩ := hlast_edge' q hq_pos
            have hx_u : x ∈ B_new u :=
              Finset.mem_union_right _ (Finset.mem_biUnion.mpr
                ⟨p, Finset.mem_filter.mpr ⟨hp, rfl⟩, by split_ifs; exact List.mem_toFinset.mpr hxdl⟩)
            have hy_w : M'.phi (jB p) ∈ B_new w :=
              Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_image_of_mem _ (hjB_in_S p hp)))
            have hx_ok := hBnew_ok u x hx_u
            have hy_ok := hBnew_ok w (M'.phi (jB p)) hy_w
            exact ⟨ofH x, Finset.mem_image_of_mem _ hx_u, ofH (M'.phi (jB p)), Finset.mem_image_of_mem _ hy_w,
              (hH'_adj _ _).mpr ⟨hofH_lt _ hx_ok.1 hx_ok.2, hofH_lt _ hy_ok.1 hy_ok.2, by
                change H.adj.Adj (toH (ofH x)) (toH (ofH (M'.phi (jB p))))
                rw [hto_of _ hx_ok.1 hx_ok.2, hto_of _ hy_ok.1 hy_ok.2]
                exact (FinSimpleGraph.deleteVerts_adj_iff.mp hxt).1⟩⟩
          · let p : Fin R.n × Fin R.n := (w, u)
            have hp : p ∈ rEdges := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgt, huw.symm⟩
            let q := mWalk (jA p) (jB p) (Or.inr ⟨p, hp, Or.inl ⟨rfl, rfl⟩⟩)
            have hq_pos : 0 < q.length := by
              by_contra h0
              have hq0 : q.length = 0 := by omega
              have heq : M'.phi (jA p) = M'.phi (jB p) := SimpleGraph.Walk.eq_of_length_eq_zero hq0
              have hj_eq := M'.phi_inj (jA p) (hadj_top_verts _ _ (Or.inr ⟨p, hp, Or.inl ⟨rfl, rfl⟩⟩)).1
                (jB p) (hadj_top_verts _ _ (Or.inr ⟨p, hp, Or.inl ⟨rfl, rfl⟩⟩)).2 heq
              exact Finset.disjoint_left.mp (M.branch_disjoint w u huw.ne.symm) (hjSpec p hp).1 (hj_eq ▸ (hjSpec p hp).2.1)
            obtain ⟨x, hxdl, hxt⟩ := hlast_edge' q hq_pos
            have hx_w : x ∈ B_new w :=
              Finset.mem_union_right _ (Finset.mem_biUnion.mpr
                ⟨p, Finset.mem_filter.mpr ⟨hp, rfl⟩, by split_ifs; exact List.mem_toFinset.mpr hxdl⟩)
            have hy_u : M'.phi (jB p) ∈ B_new u :=
              Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_image_of_mem _ (hjB_in_S p hp)))
            have hx_ok := hBnew_ok w x hx_w
            have hy_ok := hBnew_ok u (M'.phi (jB p)) hy_u
            exact ⟨ofH (M'.phi (jB p)), Finset.mem_image_of_mem _ hy_u, ofH x, Finset.mem_image_of_mem _ hx_w,
              (hH'_adj _ _).mpr ⟨hofH_lt _ hy_ok.1 hy_ok.2, hofH_lt _ hx_ok.1 hx_ok.2, by
                change H.adj.Adj (toH (ofH (M'.phi (jB p)))) (toH (ofH x))
                rw [hto_of _ hy_ok.1 hy_ok.2, hto_of _ hx_ok.1 hx_ok.2]
                exact (FinSimpleGraph.deleteVerts_adj_iff.mp hxt).1.symm⟩⟩)⟩

end MinorDecomp
