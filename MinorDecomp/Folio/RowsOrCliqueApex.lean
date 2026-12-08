module

public import MinorDecomp.Folio.RowsOrCliqueDefs
public import MinorDecomp.Folio.AlmostEmbedExcl
public import MinorDecomp.Bridge.GM16Structure
public import MinorDecomp.Bridge.Menger
public import MinorDecomp.Lean.Basic
public import MinorDecomp.Grid.ApexGrid
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import MinorDecomp.Wram.FastArithHook

/-!
# Unconditional structural components of the rows-or-clique step of Lemma 14.1

This file proves all unconditional mathematical ingredients of **the rows-or-clique step of Lemma
14.1** (Section 14) of M. Hajiaghayi and M. JafariRaviz, *Graph Minor Decomposition in
Almost-Linear Time* (version of November 27, 2026), without invoking `[KPS, Lemma 6.13]`:

1. **Clique addition and simple shadows (`addClique`, `simpleShadowGraph`):**
   - `addClique G S` adds all clique edges between distinct vertices of `S ∩ V(G)`.
   - `simpleShadowGraph J` is the simple loopless deduplicated graph on `J.n` vertices with the
     same adjacency relation `J.adj`, preserving `HasMinor` for every simple graph `H`.
2. **Torso apex containment (`grid_apices_in_torso_apexSet`):**
   In any `K_h`-minor-free valid graph `J` where `addClique J S` (`|S| < m`) is `m`-linked on `B`
   (`r(h) + ⌊(m - 1)/2⌋ < m`), applying `[KTW, Theorem 16.3]` (`ktw_theorem_16_3`) to
   `simpleShadowGraph J` and taking a weighted centroid `k*` (`exists_owner_and_centroid`) yields
   an apex set `A ⊆ V(J)` of size at most `a(h)` such that every vertex `u` dominating `t(h)`
   pairwise vertex-disjoint `t(h) × t(h)` grid minor models in `J - {u}` whose branches each meet
   `B` in at least `m` vertices must belong to `A` (otherwise projecting a grid avoiding `A` into
   the torso minus `A` yields an `apexGrid t(h)` minor contradicting the apex-grid exclusion step of
   Lemma 14.1 `apexGridExclusion_simple`).
3. **Helpers for per-bag apex peeling:** monotonicity of `folioOn` equality
   (`folioOn_eq_of_subset`), minors of induced subgraphs (`hasMinor_of_inducedSubgraph`), and
   lifting an apex grid from an induced subgraph (`lift_topApexGrid_of_inducedSubgraph`,
   `isBigGridApex_of_topApexGrid`).
4. **Minimal clique prefix (`first_clique_prefix_excludes_succ`):**
   If `G[0..k-1]` is the shortest prefix of `G` containing a `K_h`-minor, then `G[0..k-1]`
   excludes `K_{h+1}` as a minor.
-/

namespace MinorDecomp

/-! ## Section 1: Clique addition and simple shadow -/

@[expose] public section

/-- Add a clique on `S` (among vertices `< G.n`) to a `Graph`. -/
noncomputable def addCliqueGraph (G : Graph) (S : Finset ℕ) : Graph where
  n := G.n
  edges := G.edges ++
    ((S.filter (· < G.n)).toList.flatMap fun u =>
      ((S.filter (· < G.n)).toList.filter (· ≠ u)).map fun v => (u, v))

/-- The simple loopless deduplicated shadow of a valid graph `J`: same vertex count `J.n` and
same adjacency relation `J.adj`. -/
def simpleShadowGraph (J : Graph) : Graph where
  n := J.n
  edges := ((J.edges.filter fun e => decide (e.1 ≠ e.2)).map fun e =>
    if e.1 < e.2 then (e.1, e.2) else (e.2, e.1)).dedup

end

public section

theorem addCliqueGraph_isValid {G : Graph} (hG : G.IsValid) (S : Finset ℕ) :
    (addCliqueGraph G S).IsValid := by
  intro e he
  simp only [addCliqueGraph, List.mem_append, List.mem_flatMap, List.mem_map, List.mem_filter,
    Finset.mem_toList, Finset.mem_filter, decide_eq_true_eq] at he
  rcases he with h | ⟨u, ⟨_, hu⟩, v, ⟨⟨_, hv⟩, _⟩, rfl⟩
  · exact hG e h
  · exact ⟨hu, hv⟩

theorem addCliqueGraph_adj_iff {G : Graph} (S : Finset ℕ) {u v : ℕ} :
    (addCliqueGraph G S).adj.Adj u v ↔
      G.adj.Adj u v ∨ (u ≠ v ∧ u ∈ S ∧ v ∈ S ∧ u < G.n ∧ v < G.n) := by
  constructor
  · rintro ⟨hne, e, he, hj⟩
    simp only [addCliqueGraph, List.mem_append, List.mem_flatMap, List.mem_map, List.mem_filter,
      Finset.mem_toList, Finset.mem_filter, decide_eq_true_eq] at he
    rcases he with h | ⟨a, ⟨haS, ha⟩, b, ⟨⟨hbS, hb⟩, _⟩, rfl⟩
    · exact Or.inl ⟨hne, e, h, hj⟩
    · right
      rcases hj with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact ⟨hne, haS, hbS, ha, hb⟩
      · exact ⟨hne, hbS, haS, hb, ha⟩
  · rintro (⟨hne, e, he, hj⟩ | ⟨hne, huS, hvS, hu, hv⟩)
    · exact ⟨hne, e, List.mem_append_left _ he, hj⟩
    · refine ⟨hne, (u, v), List.mem_append_right _ ?_, Or.inl ⟨rfl, rfl⟩⟩
      simp only [List.mem_flatMap, List.mem_map, List.mem_filter, Finset.mem_toList,
        Finset.mem_filter, decide_eq_true_eq]
      exact ⟨u, ⟨huS, hu⟩, v, ⟨⟨hvS, hv⟩, hne.symm⟩, rfl⟩

theorem simpleShadowGraph_isValid {J : Graph} (hJ : J.IsValid) :
    (simpleShadowGraph J).IsValid := by
  intro e he
  simp only [simpleShadowGraph, List.mem_dedup, List.mem_map, List.mem_filter,
    decide_eq_true_eq] at he
  obtain ⟨e', ⟨he', _⟩, rfl⟩ := he
  have h := hJ e' he'
  split_ifs
  · exact ⟨h.1, h.2⟩
  · exact ⟨h.2, h.1⟩

theorem simpleShadowGraph_isSimple {J : Graph} (hJ : J.IsValid) :
    (simpleShadowGraph J).IsSimple := by
  refine ⟨simpleShadowGraph_isValid hJ, ?_, ?_⟩
  · intro e he
    simp only [simpleShadowGraph, List.mem_dedup, List.mem_map, List.mem_filter,
      decide_eq_true_eq] at he
    obtain ⟨e', ⟨_, hne⟩, rfl⟩ := he
    split_ifs <;> wr_omega
  · have hnd : (simpleShadowGraph J).edges.Nodup := List.nodup_dedup _
    have hlt : ∀ e ∈ (simpleShadowGraph J).edges, e.1 < e.2 := by
      intro e he
      simp only [simpleShadowGraph, List.mem_dedup, List.mem_map, List.mem_filter,
        decide_eq_true_eq] at he
      obtain ⟨e', ⟨_, hne⟩, rfl⟩ := he
      split_ifs <;> wr_omega
    refine List.Nodup.map_on (fun a ha b hb hEq => ?_) hnd
    have ha' := hlt a ha
    have hb' := hlt b hb
    rcases Sym2.eq_iff.mp hEq with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Prod.ext h1 h2
    · wr_omega

theorem simpleShadowGraph_adj_eq (J : Graph) :
    (simpleShadowGraph J).adj = J.adj := by
  ext u v
  constructor
  · rintro ⟨hne, e, he, hj⟩
    simp only [simpleShadowGraph, List.mem_dedup, List.mem_map, List.mem_filter,
      decide_eq_true_eq] at he
    obtain ⟨e', ⟨he', _⟩, rfl⟩ := he
    refine ⟨hne, e', he', ?_⟩
    split_ifs at hj <;> rcases hj with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Or.inl ⟨h1, h2⟩
    · exact Or.inr ⟨h1, h2⟩
    · exact Or.inr ⟨h2, h1⟩
    · exact Or.inl ⟨h2, h1⟩
  · rintro ⟨hne, e', he', hj⟩
    have he'_ne : e'.1 ≠ e'.2 := by
      rcases hj with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hne
      · exact hne.symm
    let e := if e'.1 < e'.2 then (e'.1, e'.2) else (e'.2, e'.1)
    have he : e ∈ (simpleShadowGraph J).edges := by
      simp only [simpleShadowGraph, List.mem_dedup, List.mem_map, List.mem_filter,
        decide_eq_true_eq]
      exact ⟨e', ⟨he', he'_ne⟩, rfl⟩
    refine ⟨hne, e, he, ?_⟩
    dsimp only [e]
    split_ifs <;> rcases hj with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact Or.inl ⟨rfl, rfl⟩
    · exact Or.inr ⟨rfl, rfl⟩
    · exact Or.inr ⟨rfl, rfl⟩
    · exact Or.inl ⟨rfl, rfl⟩

/-- Any simple graph `H` is a minor of `simpleShadowGraph J` iff it is a minor of `J`. -/
theorem hasMinor_simpleShadowGraph_iff {H J : Graph} (hH : H.IsSimple) :
    H.HasMinor (simpleShadowGraph J) ↔ H.HasMinor J := by
  have htransfer : ∀ (G₁ G₂ : Graph), G₁.n = G₂.n → G₁.adj = G₂.adj →
      H.HasMinor G₁ → H.HasMinor G₂ := by
    intro G₁ G₂ hn hadj ⟨M, hM⟩
    have hex : ∀ j : Fin H.m, ∃ idx : Fin G₂.m, ∃ a ∈ M.branchSet (H.edge j).1,
        ∃ b ∈ M.branchSet (H.edge j).2, Joins (G₂.edge idx) a b := by
      intro j
      obtain ⟨hm1, a, ha, b, hb, hj⟩ := hM.2.2.2.2.2 j
      have hne_end : (H.edge j).1 ≠ (H.edge j).2 := hH.2.1 _ (List.getElem_mem j.2)
      have hlt_end := hH.1 _ (List.getElem_mem j.2)
      have hab_ne : a ≠ b := fun h =>
        Set.disjoint_left.mp (hM.2.2.2.2.1 _ hlt_end.1 _ hlt_end.2 hne_end) ha (h ▸ hb)
      have hadj1 : G₁.adj.Adj a b := ⟨hab_ne, G₁.edge ⟨M.edge.getD j.1 0, hm1⟩, List.getElem_mem hm1, hj⟩
      rw [hadj] at hadj1
      obtain ⟨_, e2, he2, hj2⟩ := hadj1
      obtain ⟨idx, hidx, hget⟩ := List.mem_iff_getElem.mp he2
      exact ⟨⟨idx, hidx⟩, a, ha, b, hb, by change Joins G₂.edges[idx] a b; rw [hget]; exact hj2⟩
    choose fIdx fa hfa fb hfb hfj using hex
    refine ⟨{ branch := M.branch, edge := (List.finRange H.m).map fun j => (fIdx j).1 },
      hM.1, by simp, ?_, ?_, hM.2.2.2.2.1, ?_⟩
    · intro x hx v hv; rw [← hn]; exact hM.2.2.1 x hx v hv
    · intro x hx; change (G₂.adj.induce _).Connected; rw [← hadj]; exact hM.2.2.2.1 x hx
    · intro j
      have hget : (((List.finRange H.m).map fun i => (fIdx i).1).getD j.1 0) = (fIdx j).1 := by
        rw [List.getD_eq_getElem _ _ (by simp [j.2]), List.getElem_map, List.getElem_finRange]
        rfl
      refine ⟨hget.symm ▸ (fIdx j).2, fa j, hfa j, fb j, hfb j, ?_⟩
      have hfin : (⟨(((List.finRange H.m).map fun i => (fIdx i).1).getD j.1 0),
          hget.symm ▸ (fIdx j).2⟩ : Fin G₂.m) = fIdx j := Fin.ext hget
      rw [hfin]; exact hfj j
  exact ⟨htransfer _ _ rfl (simpleShadowGraph_adj_eq J),
         htransfer _ _ rfl (simpleShadowGraph_adj_eq J).symm⟩

/-! ## Section 2: Torso apex containment (the rows-or-clique step of Lemma 14.1) -/

/-- A vertex `u < J.n` is a *`(t, m)`-grid apex on `B`* in `J` if `J - {u}` contains `t`
pairwise vertex-disjoint `t × t` grid minor models whose branches each meet `B` in at least `m`
vertices and each contain a `J`-neighbor of `u`. -/
def IsBigGridApex (J : Graph) (B : Finset ℕ) (t m u : ℕ) : Prop :=
  u < J.n ∧
  ∃ M : Fin t → MinorModel,
    (∀ i, (M i).IsModel (grid t t) J) ∧
    (∀ i x, x < t * t → u ∉ (M i).branchSet x) ∧
    (∀ i₁ i₂, i₁ ≠ i₂ → ∀ x₁ < t * t, ∀ x₂ < t * t,
      Disjoint ((M i₁).branchSet x₁) ((M i₂).branchSet x₂)) ∧
    (∀ i x, x < t * t → m ≤ (B ∩ ((M i).branch.getD x []).toFinset).card) ∧
    (∀ i x, x < t * t → ∃ v ∈ (M i).branchSet x, J.adj.Adj u v)

/-- In a walk `w` of `J` starting outside `K` and ending in `K`, extract the first vertex `y ∈ K`
and the nonempty prefix `P` of vertices strictly before `y` (which is connected in `J` and
disjoint from `K`, with `y` adjacent in `J` to some vertex of `P`). -/
private lemma walk_first_hit_K {J : Graph} {K : Finset ℕ} {a b : ℕ}
    (w : J.adj.Walk a b) (ha : a ∉ K) (hb : b ∈ K) :
    ∃ (y : ℕ) (P : Finset ℕ),
      y ∈ K ∧ y ∈ w.support ∧ a ∈ P ∧
      (∀ v ∈ P, v ∈ w.support) ∧
      Disjoint P K ∧
      (J.adj.induce (P : Set ℕ)).Connected ∧
      ∃ p ∈ P, J.adj.Adj p y := by
  classical
  induction w with
  | nil => exact absurd hb ha
  | @cons a₁ a₂ b hadj rest ih =>
    by_cases ha₂ : a₂ ∈ K
    · refine ⟨a₂, {a₁}, ha₂, by simp, Finset.mem_singleton_self _,
        fun v hv => by rw [Finset.mem_singleton] at hv; subst hv; simp,
        Finset.disjoint_singleton_left.mpr ha, ?_, a₁, Finset.mem_singleton_self _, hadj⟩
      have : Nonempty (({a₁} : Finset ℕ) : Set ℕ) := ⟨⟨a₁, Finset.mem_singleton_self _⟩⟩
      exact ⟨fun x y => by
        have hx := Finset.mem_singleton.mp x.2
        have hy := Finset.mem_singleton.mp y.2
        rw [Subtype.ext (hx.trans hy.symm)]⟩
    · obtain ⟨y, P, hyK, hyS, ha₂P, hPS, hPdisj, hPconn, p, hpP, hpy⟩ := ih ha₂ hb
      refine ⟨y, insert a₁ P, hyK, List.mem_cons_of_mem _ hyS, Finset.mem_insert_self _ _,
        fun v hv => by
          rcases Finset.mem_insert.mp hv with rfl | hvP
          · exact List.mem_cons_self
          · exact List.mem_cons_of_mem _ (hPS v hvP),
        Finset.disjoint_insert_left.mpr ⟨ha, hPdisj⟩, ?_, p, Finset.mem_insert_of_mem hpP, hpy⟩
      refine { nonempty := ⟨⟨a₁, Finset.mem_insert_self _ _⟩⟩, preconnected := ?_ }
      have hto_a2 : ∀ z (hz : z ∈ insert a₁ P),
          (J.adj.induce ((insert a₁ P : Finset ℕ) : Set ℕ)).Reachable ⟨z, hz⟩
            ⟨a₂, Finset.mem_insert_of_mem ha₂P⟩ := by
        intro z hz
        rcases Finset.mem_insert.mp hz with rfl | hzP
        · exact SimpleGraph.Adj.reachable hadj
        · obtain ⟨q⟩ := hPconn.preconnected ⟨z, hzP⟩ ⟨a₂, ha₂P⟩
          let emb : (J.adj.induce (P : Set ℕ)) →g (J.adj.induce ((insert a₁ P : Finset ℕ) : Set ℕ)) :=
            ⟨fun x => ⟨x.1, Finset.mem_insert_of_mem x.2⟩, fun h => h⟩
          exact ⟨q.map emb⟩
      exact fun x y => (hto_a2 x.1 x.2).trans (hto_a2 y.1 y.2).symm

/-- Helper for `grid_apices_in_torso_apexSet`: projecting a `grid t t` minor model `M₀` avoiding
`A` whose branches each meet `K = D.bag kStar`, together with an apex `u ∈ K \ A` adjacent to
every branch, into `deleteSimpleVerts (D.torso Js kStar) A` yields a contradiction with the
apex-grid exclusion step of Lemma 14.1. -/
private theorem torso_apexGrid_contra {J Js : Graph} {D : TreeDecomp} {kStar : Fin D.k}
    {A : Finset ℕ} {E : AlmostEmbedding} {h t u : ℕ} {M₀ : MinorModel}
    (ht : rowsOrCliqueB h ≤ t)
    (hJs_adj : Js.adj = J.adj)
    (branchVerts : Fin D.k → Finset ℕ)
    (hbranch_notK : ∀ w v, v ∈ branchVerts w → v ∉ D.bag kStar)
    (hbranch_exit : ∀ {w : Fin D.k}, D.tree.Adj kStar w →
      ∀ {x y : ℕ}, x ∈ branchVerts w → y ∉ branchVerts w → J.adj.Adj x y →
        y ∈ D.bag kStar ∩ D.bag w)
    (hconn_in_branch : ∀ {C : Finset ℕ}, C ⊆ Finset.range J.n → Disjoint C (D.bag kStar) →
      C.Nonempty → (J.adj.induce (C : Set ℕ)).Connected →
      ∃ w : Fin D.k, D.tree.Adj kStar w ∧ C ⊆ branchVerts w)
    (hEapex : E.apex = [])
    (hEemb : E.IsAlmostEmbedding (deleteSimpleVerts (D.torso Js kStar) A) (D.bag kStar \ A))
    (hEgen : 2 - E.map.eulerChar ≤ (rowsOrCliqueG h : ℤ))
    (hEvort : E.vortices.length ≤ rowsOrCliqueV h)
    (hEw : ∀ W ∈ E.vortices, ∀ bag ∈ W.bags, bag.toFinset.card ≤ rowsOrCliqueW h)
    (huK : u ∈ D.bag kStar) (huNotA : u ∉ A)
    (hM₀_mod : M₀.IsModel (grid t t) J)
    (hM₀_notu : ∀ x < t * t, u ∉ M₀.branchSet x)
    (hM₀_adj : ∀ x < t * t, ∃ v ∈ M₀.branchSet x, J.adj.Adj u v)
    (hM₀_disjA : ∀ x < t * t, Disjoint (M₀.branchSet x) (A : Set ℕ))
    (hM₀_meetsK : ∀ x < t * t, ∃ v ∈ M₀.branchSet x, v ∈ D.bag kStar) :
    False := by
  classical
  let K := D.bag kStar
  let Br (x : ℕ) : Finset ℕ := (M₀.branch.getD x []).toFinset
  have hBr_mem : ∀ x v, v ∈ Br x ↔ v ∈ M₀.branchSet x := fun _ _ => List.mem_toFinset
  have hBr_coe : ∀ x, (Br x : Set ℕ) = M₀.branchSet x := fun x => by ext v; exact hBr_mem x v
  have hBr_meetsK : ∀ x < t * t, (Br x ∩ K).Nonempty := fun x hx => by
    obtain ⟨v, hvM, hvK⟩ := hM₀_meetsK x hx
    exact ⟨v, Finset.mem_inter.mpr ⟨(hBr_mem x v).mpr hvM, hvK⟩⟩
  have hBr_sub : ∀ x < t * t, Br x ⊆ Finset.range J.n := fun x hx v hv =>
    Finset.mem_range.mpr (hM₀_mod.2.2.1 x hx v ((hBr_mem x v).mp hv))
  have hBr_conn : ∀ x < t * t, (J.adj.induce (Br x : Set ℕ)).Connected := fun x hx => by
    rw [hBr_coe x]; exact hM₀_mod.2.2.2.1 x hx
  have hBr_disj : ∀ x y, x < t * t → y < t * t → x ≠ y → Disjoint (Br x) (Br y) :=
    fun x y hx hy hne => by
      rw [Finset.disjoint_left]; intro v hvx hvy
      exact Set.disjoint_left.mp (hM₀_mod.2.2.2.2.1 x hx y hy hne)
        ((hBr_mem x v).mp hvx) ((hBr_mem y v).mp hvy)
  have hBr_disjA : ∀ x < t * t, Disjoint (Br x) A := fun x hx => by
    rw [Finset.disjoint_left]; intro v hvx hvA
    exact Set.disjoint_left.mp (hM₀_disjA x hx) ((hBr_mem x v).mp hvx) hvA
  let TGraph := deleteSimpleVerts (D.torso Js kStar) A
  have hTGraph_adj_J : ∀ a b, a ∈ K \ A → b ∈ K \ A → J.adj.Adj a b → TGraph.Adj a b := by
    intro a b ha hb hab
    obtain ⟨haK, haA⟩ := Finset.mem_sdiff.mp ha
    obtain ⟨hbK, hbA⟩ := Finset.mem_sdiff.mp hb
    exact ⟨⟨hab.ne, haK, hbK, Or.inl (hJs_adj.symm ▸ hab)⟩, haA, hbA⟩
  have hTGraph_adj_adh : ∀ a b, a ∈ K \ A → b ∈ K \ A → a ≠ b →
      (∃ w : Fin D.k, D.tree.Adj kStar w ∧ a ∈ D.bag w ∧ b ∈ D.bag w) → TGraph.Adj a b := by
    intro a b ha hb hne ⟨w, hkw, haw, hbw⟩
    obtain ⟨haK, haA⟩ := Finset.mem_sdiff.mp ha
    obtain ⟨hbK, hbA⟩ := Finset.mem_sdiff.mp hb
    exact ⟨⟨hne, haK, hbK, Or.inr ⟨w, hkw, haw, hbw⟩⟩, haA, hbA⟩
  let B' : Fin (apexGrid t).n → Finset ℕ := fun x =>
    if hx : x.1 < t * t then Br x.1 ∩ K else {u}
  have hB'_sub : ∀ x, B' x ⊆ K \ A := by
    intro x z hz
    dsimp only [B'] at hz
    split_ifs at hz with hx
    · obtain ⟨hzBr, hzK⟩ := Finset.mem_inter.mp hz
      exact Finset.mem_sdiff.mpr ⟨hzK, Finset.disjoint_left.mp (hBr_disjA x.1 hx) hzBr⟩
    · rw [Finset.mem_singleton] at hz; subst hz
      exact Finset.mem_sdiff.mpr ⟨huK, huNotA⟩
  have hB'_disj : ∀ x y, x ≠ y → Disjoint (B' x) (B' y) := by
    intro x y hxy
    dsimp only [B']
    split_ifs with hx hy hy
    · exact (hBr_disj x.1 y.1 hx hy (Fin.val_ne_of_ne hxy)).mono
        Finset.inter_subset_left Finset.inter_subset_left
    · rw [Finset.disjoint_singleton_right]
      intro huM; exact hM₀_notu x.1 hx ((hBr_mem x.1 u).mp (Finset.mem_inter.mp huM).1)
    · rw [Finset.disjoint_singleton_left]
      intro huM; exact hM₀_notu y.1 hy ((hBr_mem y.1 u).mp (Finset.mem_inter.mp huM).1)
    · exfalso
      have hx' := x.2; have hy' := y.2; simp only [apexGrid] at hx' hy'
      exact hxy (Fin.ext (by wr_omega))
  have hB'_conn : ∀ x, (TGraph.induce (B' x : Set ℕ)).Connected := by
    intro x
    by_cases hx : x.1 < t * t
    · have hBx : B' x = Br x.1 ∩ K := by simp only [B', hx, ↓reduceDIte]
      rw [hBx]
      obtain ⟨v₀, hv₀⟩ := hBr_meetsK x.1 hx
      refine { nonempty := ⟨⟨v₀, hv₀⟩⟩, preconnected := ?_ }
      intro ⟨a, ha⟩ ⟨b, hb⟩
      obtain ⟨haBr, haK⟩ := Finset.mem_inter.mp ha
      obtain ⟨hbBr, hbK⟩ := Finset.mem_inter.mp hb
      obtain ⟨q⟩ := (hBr_conn x.1 hx).preconnected ⟨a, haBr⟩ ⟨b, hbBr⟩
      suffices ∀ (n : ℕ) (a' b' : (Br x.1 : Set ℕ))
          (p : (J.adj.induce (Br x.1 : Set ℕ)).Walk a' b'),
          p.length ≤ n → (ha' : a'.1 ∈ Br x.1 ∩ K) → (hb' : b'.1 ∈ Br x.1 ∩ K) →
          (TGraph.induce ((Br x.1 ∩ K : Finset ℕ) : Set ℕ)).Reachable ⟨a'.1, ha'⟩ ⟨b'.1, hb'⟩ from
        this q.length ⟨a, haBr⟩ ⟨b, hbBr⟩ q le_rfl ha hb
      intro n
      induction n with
      | zero =>
        intro a' b' p hlen ha' hb'
        cases p with
        | nil => exact .refl _
        | cons _ _ => simp at hlen
      | succ n ih =>
        intro a' b' p hlen ha' hb'
        cases p with
        | nil => exact .refl _
        | @cons _ a₂ _ hadj rest =>
          have hlen_rest : rest.length ≤ n := by simp at hlen; wr_omega
          by_cases ha₂K : a₂.1 ∈ K
          · have ha₂' : a₂.1 ∈ Br x.1 ∩ K := Finset.mem_inter.mpr ⟨a₂.2, ha₂K⟩
            have hstep : (TGraph.induce ((Br x.1 ∩ K : Finset ℕ) : Set ℕ)).Adj ⟨a'.1, ha'⟩ ⟨a₂.1, ha₂'⟩ :=
              hTGraph_adj_J a'.1 a₂.1
                (Finset.mem_sdiff.mpr ⟨(Finset.mem_inter.mp ha').2,
                  Finset.disjoint_left.mp (hBr_disjA x.1 hx) a'.2⟩)
                (Finset.mem_sdiff.mpr ⟨ha₂K,
                  Finset.disjoint_left.mp (hBr_disjA x.1 hx) a₂.2⟩) hadj
            exact (SimpleGraph.Adj.reachable hstep).trans (ih a₂ b' rest hlen_rest ha₂' hb')
          · let restJ := rest.map (SimpleGraph.Embedding.induce _).toHom
            obtain ⟨y, P, hyK, hyS, ha₂P, hPS, hPdisj, hPconn, p_last, hpP, hpy⟩ :=
              walk_first_hit_K restJ ha₂K (Finset.mem_inter.mp hb').2
            have hrestS_sub : ∀ z ∈ restJ.support, z ∈ Br x.1 := by
              intro z hz
              rw [SimpleGraph.Walk.support_map, List.mem_map] at hz
              obtain ⟨⟨z', hz'⟩, _, rfl⟩ := hz; exact hz'
            have hyBr : y ∈ Br x.1 := hrestS_sub y hyS
            have hPsub : P ⊆ Finset.range J.n := fun z hz => hBr_sub x.1 hx (hrestS_sub z (hPS z hz))
            obtain ⟨w, hkw, hPbw⟩ := hconn_in_branch hPsub hPdisj ⟨a₂.1, ha₂P⟩ hPconn
            have ha'_adh : a'.1 ∈ K ∩ D.bag w :=
              hbranch_exit hkw (hPbw ha₂P) (fun h => hbranch_notK w _ h (Finset.mem_inter.mp ha').2) hadj.symm
            have hy_adh : y ∈ K ∩ D.bag w :=
              hbranch_exit hkw (hPbw hpP) (fun h => hbranch_notK w _ h hyK) hpy
            have hy' : y ∈ Br x.1 ∩ K := Finset.mem_inter.mpr ⟨hyBr, hyK⟩
            have hy_in_rest : (⟨y, hyBr⟩ : (Br x.1 : Set ℕ)) ∈ rest.support := by
              dsimp only [restJ] at hyS
              rw [SimpleGraph.Walk.support_map, List.mem_map] at hyS
              obtain ⟨z, hzS, hzy⟩ := hyS
              have hzeq : z = ⟨y, hyBr⟩ := Subtype.ext hzy
              rw [← hzeq]; exact hzS
            let suf := rest.dropUntil ⟨y, hyBr⟩ hy_in_rest
            have hsuf_len : suf.length ≤ n :=
              le_trans (SimpleGraph.Walk.length_dropUntil_le_length rest hy_in_rest) hlen_rest
            have hreach_suf := ih ⟨y, hyBr⟩ b' suf hsuf_len hy' hb'
            by_cases hay : a'.1 = y
            · have hsub_eq : (⟨a'.1, ha'⟩ : ((Br x.1 ∩ K : Finset ℕ) : Set ℕ)) = ⟨y, hy'⟩ :=
                Subtype.ext hay
              rw [hsub_eq]; exact hreach_suf
            · have hstep : (TGraph.induce ((Br x.1 ∩ K : Finset ℕ) : Set ℕ)).Adj ⟨a'.1, ha'⟩ ⟨y, hy'⟩ :=
                hTGraph_adj_adh a'.1 y
                  (Finset.mem_sdiff.mpr ⟨(Finset.mem_inter.mp ha').2,
                    Finset.disjoint_left.mp (hBr_disjA x.1 hx) a'.2⟩)
                  (Finset.mem_sdiff.mpr ⟨hyK, Finset.disjoint_left.mp (hBr_disjA x.1 hx) hyBr⟩)
                  hay ⟨w, hkw, (Finset.mem_inter.mp ha'_adh).2, (Finset.mem_inter.mp hy_adh).2⟩
              exact (SimpleGraph.Adj.reachable hstep).trans hreach_suf
    · have hBx : B' x = {u} := by simp only [B', hx, ↓reduceDIte]
      rw [hBx]
      have : Nonempty (({u} : Finset ℕ) : Set ℕ) := ⟨⟨u, Finset.mem_singleton_self _⟩⟩
      exact ⟨fun a b => by
        rw [Subtype.ext ((Finset.mem_singleton.mp a.2).trans (Finset.mem_singleton.mp b.2).symm)]⟩
  have hB'_join : ∀ x y : Fin (apexGrid t).n, (apexGrid t).adj.Adj x.1 y.1 →
      ∃ a ∈ B' x, ∃ b ∈ B' y, TGraph.Adj a b := by
    have hjoin_grid : ∀ (x₁ x₂ : ℕ) (hx₁ : x₁ < t * t) (hx₂ : x₂ < t * t) (hne : x₁ ≠ x₂)
        (p : ℕ) (hp : p ∈ Br x₁) (q : ℕ) (hq : q ∈ Br x₂) (hpq : J.adj.Adj p q),
        ∃ a ∈ Br x₁ ∩ K, ∃ b ∈ Br x₂ ∩ K, TGraph.Adj a b := by
      intro x₁ x₂ hx₁ hx₂ hne p hp q hq hpq
      by_cases hpK : p ∈ K
      · by_cases hqK : q ∈ K
        · exact ⟨p, Finset.mem_inter.mpr ⟨hp, hpK⟩, q, Finset.mem_inter.mpr ⟨hq, hqK⟩,
            hTGraph_adj_J p q
              (Finset.mem_sdiff.mpr ⟨hpK, Finset.disjoint_left.mp (hBr_disjA x₁ hx₁) hp⟩)
              (Finset.mem_sdiff.mpr ⟨hqK, Finset.disjoint_left.mp (hBr_disjA x₂ hx₂) hq⟩) hpq⟩
        · obtain ⟨k₂, hk₂⟩ := hBr_meetsK x₂ hx₂
          obtain ⟨hk₂Br, hk₂K⟩ := Finset.mem_inter.mp hk₂
          obtain ⟨wq⟩ := (hBr_conn x₂ hx₂).preconnected ⟨q, hq⟩ ⟨k₂, hk₂Br⟩
          let wqJ := wq.map (SimpleGraph.Embedding.induce _).toHom
          obtain ⟨q', Pq, hq'K, hq'S, hqPq, hPqS, hPqDisj, hPqConn, r, hrPq, hrq'⟩ :=
            walk_first_hit_K wqJ hqK hk₂K
          have hwqS_sub : ∀ z ∈ wqJ.support, z ∈ Br x₂ := fun z hz => by
            rw [SimpleGraph.Walk.support_map, List.mem_map] at hz
            obtain ⟨⟨z', hz'⟩, _, rfl⟩ := hz; exact hz'
          have hq'Br : q' ∈ Br x₂ := hwqS_sub q' hq'S
          have hPqSub : Pq ⊆ Finset.range J.n := fun z hz => hBr_sub x₂ hx₂ (hwqS_sub z (hPqS z hz))
          obtain ⟨w, hkw, hPqbw⟩ := hconn_in_branch hPqSub hPqDisj ⟨q, hqPq⟩ hPqConn
          have hp_adh := hbranch_exit hkw (hPqbw hqPq) (fun h => hbranch_notK w _ h hpK) hpq.symm
          have hq'_adh := hbranch_exit hkw (hPqbw hrPq) (fun h => hbranch_notK w _ h hq'K) hrq'
          have hne_pq' : p ≠ q' := fun h =>
            Finset.disjoint_left.mp (hBr_disj x₁ x₂ hx₁ hx₂ hne) hp (h ▸ hq'Br)
          exact ⟨p, Finset.mem_inter.mpr ⟨hp, hpK⟩, q', Finset.mem_inter.mpr ⟨hq'Br, hq'K⟩,
            hTGraph_adj_adh p q'
              (Finset.mem_sdiff.mpr ⟨hpK, Finset.disjoint_left.mp (hBr_disjA x₁ hx₁) hp⟩)
              (Finset.mem_sdiff.mpr ⟨hq'K, Finset.disjoint_left.mp (hBr_disjA x₂ hx₂) hq'Br⟩)
              hne_pq' ⟨w, hkw, (Finset.mem_inter.mp hp_adh).2, (Finset.mem_inter.mp hq'_adh).2⟩⟩
      · obtain ⟨k₁, hk₁⟩ := hBr_meetsK x₁ hx₁
        obtain ⟨hk₁Br, hk₁K⟩ := Finset.mem_inter.mp hk₁
        obtain ⟨wp⟩ := (hBr_conn x₁ hx₁).preconnected ⟨p, hp⟩ ⟨k₁, hk₁Br⟩
        let wpJ := wp.map (SimpleGraph.Embedding.induce _).toHom
        obtain ⟨p', Pp, hp'K, hp'S, hpPp, hPpS, hPpDisj, hPpConn, rp, hrpPp, hrpp'⟩ :=
          walk_first_hit_K wpJ hpK hk₁K
        have hwpS_sub : ∀ z ∈ wpJ.support, z ∈ Br x₁ := fun z hz => by
          rw [SimpleGraph.Walk.support_map, List.mem_map] at hz
          obtain ⟨⟨z', hz'⟩, _, rfl⟩ := hz; exact hz'
        have hp'Br : p' ∈ Br x₁ := hwpS_sub p' hp'S
        have hPpSub : Pp ⊆ Finset.range J.n := fun z hz => hBr_sub x₁ hx₁ (hwpS_sub z (hPpS z hz))
        by_cases hqK : q ∈ K
        · obtain ⟨w, hkw, hPpbw⟩ := hconn_in_branch hPpSub hPpDisj ⟨p, hpPp⟩ hPpConn
          have hp'_adh := hbranch_exit hkw (hPpbw hrpPp) (fun h => hbranch_notK w _ h hp'K) hrpp'
          have hq_adh := hbranch_exit hkw (hPpbw hpPp) (fun h => hbranch_notK w _ h hqK) hpq
          have hne_p'q : p' ≠ q := fun h =>
            Finset.disjoint_left.mp (hBr_disj x₁ x₂ hx₁ hx₂ hne) hp'Br (h ▸ hq)
          exact ⟨p', Finset.mem_inter.mpr ⟨hp'Br, hp'K⟩, q, Finset.mem_inter.mpr ⟨hq, hqK⟩,
            hTGraph_adj_adh p' q
              (Finset.mem_sdiff.mpr ⟨hp'K, Finset.disjoint_left.mp (hBr_disjA x₁ hx₁) hp'Br⟩)
              (Finset.mem_sdiff.mpr ⟨hqK, Finset.disjoint_left.mp (hBr_disjA x₂ hx₂) hq⟩)
              hne_p'q ⟨w, hkw, (Finset.mem_inter.mp hp'_adh).2, (Finset.mem_inter.mp hq_adh).2⟩⟩
        · obtain ⟨k₂, hk₂⟩ := hBr_meetsK x₂ hx₂
          obtain ⟨hk₂Br, hk₂K⟩ := Finset.mem_inter.mp hk₂
          obtain ⟨wq⟩ := (hBr_conn x₂ hx₂).preconnected ⟨q, hq⟩ ⟨k₂, hk₂Br⟩
          let wqJ := wq.map (SimpleGraph.Embedding.induce _).toHom
          obtain ⟨q', Pq, hq'K, hq'S, hqPq, hPqS, hPqDisj, hPqConn, rq, hrqPq, hrqq'⟩ :=
            walk_first_hit_K wqJ hqK hk₂K
          have hwqS_sub : ∀ z ∈ wqJ.support, z ∈ Br x₂ := fun z hz => by
            rw [SimpleGraph.Walk.support_map, List.mem_map] at hz
            obtain ⟨⟨z', hz'⟩, _, rfl⟩ := hz; exact hz'
          have hq'Br : q' ∈ Br x₂ := hwqS_sub q' hq'S
          have hPqSub : Pq ⊆ Finset.range J.n := fun z hz => hBr_sub x₂ hx₂ (hwqS_sub z (hPqS z hz))
          have hunConn : (J.adj.induce ((Pp ∪ Pq : Finset ℕ) : Set ℕ)).Connected := by
            refine { nonempty := ⟨⟨p, Finset.mem_union_left _ hpPp⟩⟩, preconnected := ?_ }
            have hto_p : ∀ z (hz : z ∈ Pp ∪ Pq),
                (J.adj.induce ((Pp ∪ Pq : Finset ℕ) : Set ℕ)).Reachable
                  ⟨z, hz⟩ ⟨p, Finset.mem_union_left _ hpPp⟩ := by
              intro z hz
              rcases Finset.mem_union.mp hz with hzP | hzQ
              · obtain ⟨w1⟩ := hPpConn.preconnected ⟨z, hzP⟩ ⟨p, hpPp⟩
                let emb1 : (J.adj.induce (Pp : Set ℕ)) →g (J.adj.induce ((Pp ∪ Pq : Finset ℕ) : Set ℕ)) :=
                  ⟨fun s => ⟨s.1, Finset.mem_union_left _ s.2⟩, fun h => h⟩
                exact ⟨w1.map emb1⟩
              · obtain ⟨w2⟩ := hPqConn.preconnected ⟨z, hzQ⟩ ⟨q, hqPq⟩
                let emb2 : (J.adj.induce (Pq : Set ℕ)) →g (J.adj.induce ((Pp ∪ Pq : Finset ℕ) : Set ℕ)) :=
                  ⟨fun s => ⟨s.1, Finset.mem_union_right _ s.2⟩, fun h => h⟩
                have hstep : (J.adj.induce ((Pp ∪ Pq : Finset ℕ) : Set ℕ)).Adj
                    ⟨q, Finset.mem_union_right _ hqPq⟩ ⟨p, Finset.mem_union_left _ hpPp⟩ := hpq.symm
                exact SimpleGraph.Reachable.trans ⟨w2.map emb2⟩ (SimpleGraph.Adj.reachable hstep)
            exact fun a b => (hto_p a.1 a.2).trans (hto_p b.1 b.2).symm
          obtain ⟨w, hkw, hunbw⟩ := hconn_in_branch (Finset.union_subset hPpSub hPqSub)
            (Finset.disjoint_union_left.mpr ⟨hPpDisj, hPqDisj⟩) ⟨p, Finset.mem_union_left _ hpPp⟩ hunConn
          have hp'_adh := hbranch_exit hkw (hunbw (Finset.mem_union_left _ hrpPp))
            (fun h => hbranch_notK w _ h hp'K) hrpp'
          have hq'_adh := hbranch_exit hkw (hunbw (Finset.mem_union_right _ hrqPq))
            (fun h => hbranch_notK w _ h hq'K) hrqq'
          have hne_p'q' : p' ≠ q' := fun h =>
            Finset.disjoint_left.mp (hBr_disj x₁ x₂ hx₁ hx₂ hne) hp'Br (h ▸ hq'Br)
          exact ⟨p', Finset.mem_inter.mpr ⟨hp'Br, hp'K⟩, q', Finset.mem_inter.mpr ⟨hq'Br, hq'K⟩,
            hTGraph_adj_adh p' q'
              (Finset.mem_sdiff.mpr ⟨hp'K, Finset.disjoint_left.mp (hBr_disjA x₁ hx₁) hp'Br⟩)
              (Finset.mem_sdiff.mpr ⟨hq'K, Finset.disjoint_left.mp (hBr_disjA x₂ hx₂) hq'Br⟩)
              hne_p'q' ⟨w, hkw, (Finset.mem_inter.mp hp'_adh).2, (Finset.mem_inter.mp hq'_adh).2⟩⟩
    have hjoin_apex : ∀ (x : ℕ) (hx : x < t * t), ∃ b ∈ Br x ∩ K, TGraph.Adj u b := by
      intro x hx
      obtain ⟨q, hqM, huq⟩ := hM₀_adj x hx
      have hq : q ∈ Br x := (hBr_mem x q).mpr hqM
      by_cases hqK : q ∈ K
      · exact ⟨q, Finset.mem_inter.mpr ⟨hq, hqK⟩,
          hTGraph_adj_J u q (Finset.mem_sdiff.mpr ⟨huK, huNotA⟩)
            (Finset.mem_sdiff.mpr ⟨hqK, Finset.disjoint_left.mp (hBr_disjA x hx) hq⟩) huq⟩
      · obtain ⟨k₂, hk₂⟩ := hBr_meetsK x hx
        obtain ⟨hk₂Br, hk₂K⟩ := Finset.mem_inter.mp hk₂
        obtain ⟨wq⟩ := (hBr_conn x hx).preconnected ⟨q, hq⟩ ⟨k₂, hk₂Br⟩
        let wqJ := wq.map (SimpleGraph.Embedding.induce _).toHom
        obtain ⟨q', Pq, hq'K, hq'S, hqPq, hPqS, hPqDisj, hPqConn, r, hrPq, hrq'⟩ :=
          walk_first_hit_K wqJ hqK hk₂K
        have hwqS_sub : ∀ z ∈ wqJ.support, z ∈ Br x := fun z hz => by
          rw [SimpleGraph.Walk.support_map, List.mem_map] at hz
          obtain ⟨⟨z', hz'⟩, _, rfl⟩ := hz; exact hz'
        have hq'Br : q' ∈ Br x := hwqS_sub q' hq'S
        have hPqSub : Pq ⊆ Finset.range J.n := fun z hz => hBr_sub x hx (hwqS_sub z (hPqS z hz))
        obtain ⟨w, hkw, hPqbw⟩ := hconn_in_branch hPqSub hPqDisj ⟨q, hqPq⟩ hPqConn
        have hu_adh := hbranch_exit hkw (hPqbw hqPq) (fun h => hbranch_notK w _ h huK) huq.symm
        have hq'_adh := hbranch_exit hkw (hPqbw hrPq) (fun h => hbranch_notK w _ h hq'K) hrq'
        have hne_uq' : u ≠ q' := fun h => hM₀_notu x hx ((hBr_mem x u).mp (h ▸ hq'Br))
        exact ⟨q', Finset.mem_inter.mpr ⟨hq'Br, hq'K⟩,
          hTGraph_adj_adh u q' (Finset.mem_sdiff.mpr ⟨huK, huNotA⟩)
            (Finset.mem_sdiff.mpr ⟨hq'K, Finset.disjoint_left.mp (hBr_disjA x hx) hq'Br⟩)
            hne_uq' ⟨w, hkw, (Finset.mem_inter.mp hu_adh).2, (Finset.mem_inter.mp hq'_adh).2⟩⟩
    intro x y hadj
    dsimp only [B']
    split_ifs with hx hy hy
    · have hadj_g : (grid t t).adj.Adj x.1 y.1 := by
        obtain ⟨hne, e, he, hj⟩ := hadj
        simp only [apexGrid, List.mem_append, List.mem_map, List.mem_range] at he
        rcases he with hg | ⟨v, _, rfl⟩
        · exact ⟨hne, e, hg, hj⟩
        · exfalso; rcases hj with ⟨_, h2⟩ | ⟨h1, _⟩ <;> wr_omega
      obtain ⟨hne, e, he, hj⟩ := hadj_g
      obtain ⟨j, hj_lt, rfl⟩ := List.mem_iff_getElem.mp he
      obtain ⟨hm, a, ha, b, hb, hjoin⟩ := hM₀_mod.2.2.2.2.2 ⟨j, hj_lt⟩
      change a ∈ M₀.branchSet ((grid t t).edges[j]'hj_lt).1 at ha
      change b ∈ M₀.branchSet ((grid t t).edges[j]'hj_lt).2 at hb
      have hlt_e := grid_isValid t t _ (List.getElem_mem hj_lt)
      have hne_e : ((grid t t).edges[j]'hj_lt).1 ≠ ((grid t t).edges[j]'hj_lt).2 :=
        (grid_isSimple t t).2.1 _ (List.getElem_mem hj_lt)
      have hab_ne : a ≠ b := fun h =>
        Set.disjoint_left.mp (hM₀_mod.2.2.2.2.1 _ hlt_e.1 _ hlt_e.2 hne_e) ha (h ▸ hb)
      have hJ_ab : J.adj.Adj a b := ⟨hab_ne, J.edge ⟨M₀.edge.getD j 0, hm⟩, List.getElem_mem hm, hjoin⟩
      rcases hj with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact hjoin_grid x.1 y.1 hx hy hne a ((hBr_mem x.1 a).mpr (h1 ▸ ha))
          b ((hBr_mem y.1 b).mpr (h2 ▸ hb)) hJ_ab
      · exact hjoin_grid x.1 y.1 hx hy hne b ((hBr_mem x.1 b).mpr (h2 ▸ hb))
          a ((hBr_mem y.1 a).mpr (h1 ▸ ha)) hJ_ab.symm
    · obtain ⟨a, ha, hadj_ua⟩ := hjoin_apex x.1 hx
      exact ⟨a, ha, u, Finset.mem_singleton_self u, hadj_ua.symm⟩
    · obtain ⟨b, hb, hadj_ub⟩ := hjoin_apex y.1 hy
      exact ⟨u, Finset.mem_singleton_self u, b, hb, hadj_ub⟩
    · exfalso
      have hx' := x.2; have hy' := y.2; simp only [apexGrid] at hx' hy'
      exact hadj.ne (by wr_omega)
  exact apexGridExclusion_simple hEemb hEapex hEgen hEvort (one_le_rowsOrCliqueW h) hEw
    ht B' hB'_sub hB'_conn hB'_disj hB'_join

/-- **The rows-or-clique step of Lemma 14.1, Part 1 (Torso apex containment)** (Section 14,
unconditional): Let `J` be a valid `K_h`-minor-free graph, `B, S ⊆ V(J)` with `S.card < m` and
`rowsOrCliqueR h + (m - 1) / 2 < m`, and suppose `addCliqueGraph J S` is `m`-linked on `B`. Then
there exists a set `A ⊆ V(J)` with `A.card ≤ rowsOrCliqueA h` containing every
`(rowsOrCliqueT h, m)`-grid apex on `B` in `J`. -/
public theorem grid_apices_in_torso_apexSet {J : Graph} {B S : Finset ℕ} {h m : ℕ}
    (hJ : J.IsValid)
    (hB : B ⊆ Finset.range J.n) (_hS : S ⊆ Finset.range J.n)
    (hSm : S.card < m) (hm_gap : rowsOrCliqueR h + (m - 1) / 2 < m)
    (hnoKh : ¬ (completeGraph h).HasMinor J)
    (hlink : ∀ Z₁ Z₂ : Finset ℕ, Z₁ ⊆ B → Z₂ ⊆ B → Z₁.card = m → Z₂.card = m →
      (addCliqueGraph J S).HasDisjointPaths Z₁ Z₂ m) :
    ∃ A : Finset ℕ, A ⊆ Finset.range J.n ∧ A.card ≤ rowsOrCliqueA h ∧
      ∀ u, IsBigGridApex J B (rowsOrCliqueT h) m u → u ∈ A := by
  classical
  let Js := simpleShadowGraph J
  have hJs_simple : Js.IsSimple := simpleShadowGraph_isSimple hJ
  have hJs_adj : Js.adj = J.adj := simpleShadowGraph_adj_eq J
  have hJs_noKh : ¬ (completeGraph h).HasMinor Js := fun hmin =>
    hnoKh ((hasMinor_simpleShadowGraph_iff (completeGraph_isSimple h)).mp hmin)
  -- 1. Apply `[KTW, Theorem 16.3]` (`ktw_theorem_16_3`) to `Js`.
  obtain ⟨D, hD_td, hD_adh, hD_torso⟩ := ktw_theorem_16_3.2.2.2.2.2.2 h Js hJs_simple hJs_noKh
  have hD_tree : D.tree.IsTree := hD_td.2.2.1
  -- 2. Weighted centroid `kStar` of `D` with unit weight on `B`.
  let wt : ℕ → ℕ := fun v => if v ∈ B then 1 else 0
  obtain ⟨owner, kStar, hown, hcent, hcent_comp⟩ := exists_owner_and_centroid hD_td wt
  obtain ⟨A, E, hAK, hAcard, hEapex, hEemb, hEgen, hEvort, hEw⟩ := hD_torso kStar
  let K : Finset ℕ := D.bag kStar
  have hK_sub : K ⊆ Finset.range J.n := fun v hv => Finset.mem_range.mpr (hD_td.2.2.2.2.1 kStar v hv)
  refine ⟨A, hAK.trans hK_sub, hAcard, ?_⟩
  -- Helper: branch vertex sets `branchVerts w := {v < J.n | v ∉ K ∧ owner v ∈ treeBranch D.tree kStar w}`
  -- for each neighbor `w` of `kStar` in `D.tree`.
  let branchVerts (w : Fin D.k) : Finset ℕ :=
    (Finset.range J.n).filter fun v => v ∉ K ∧ owner v ∈ treeBranch D.tree kStar w
  -- Any vertex `v ∈ Finset.range J.n \ K` with `v ∈ D.bag t` for `t ∈ treeBranch kStar w` has
  -- `owner v ∈ treeBranch kStar w` (and every bag containing `v` lies in `treeBranch kStar w`).
  have hbag_in_branch : ∀ {w : Fin D.k}, D.tree.Adj kStar w →
      ∀ {v : ℕ}, v < J.n → v ∉ K →
      ∀ {t₁ t₂ : Fin D.k}, v ∈ D.bag t₁ → v ∈ D.bag t₂ →
        t₁ ∈ treeBranch D.tree kStar w → t₂ ∈ treeBranch D.tree kStar w := by
    intro w hkw v hv hvK t₁ t₂ ht₁ ht₂ hbr₁
    obtain ⟨p⟩ := (hD_td.2.2.2.2.2.2.2 v hv).preconnected ⟨t₁, ht₁⟩ ⟨t₂, ht₂⟩
    have havoid : kStar ∉ (p.map (SimpleGraph.Embedding.induce _).toHom).support := by
      intro hc
      rw [SimpleGraph.Walk.support_map, List.mem_map] at hc
      obtain ⟨⟨t, ht⟩, _, htk⟩ := hc
      have htk' : t = kStar := htk
      rw [htk'] at ht
      exact hvK ht
    exact mem_treeBranch_of_walk_avoiding hD_tree hkw hbr₁ _ havoid
  -- Any `J`-edge `(x, y)` with `x ∈ branchVerts w` and `y ∉ branchVerts w` has `y ∈ K ∩ D.bag w`!
  have hbranch_exit : ∀ {w : Fin D.k}, D.tree.Adj kStar w →
      ∀ {x y : ℕ}, x ∈ branchVerts w → y ∉ branchVerts w → J.adj.Adj x y →
        y ∈ K ∩ D.bag w := by
    intro w hkw x y hx hy hxy
    have hxf := Finset.mem_filter.mp hx
    have hx_lt : x < J.n := Finset.mem_range.mp hxf.1
    have hxK : x ∉ K := hxf.2.1
    have hxbr : owner x ∈ treeBranch D.tree kStar w := hxf.2.2
    have hy_lt : y < J.n := by
      obtain ⟨_, e, he, hj⟩ := hxy
      have := hJ e he
      rcases hj with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> [exact this.2; exact this.1]
    have hJs_xy : Js.adj.Adj x y := hJs_adj.symm ▸ hxy
    obtain ⟨_, e, he, hj⟩ := hJs_xy
    obtain ⟨t, ht1, ht2⟩ := hD_td.2.2.2.2.2.2.1 e he
    have hxt : x ∈ D.bag t ∧ y ∈ D.bag t := by
      rcases hj with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact ⟨ht1, ht2⟩
      · exact ⟨ht2, ht1⟩
    have ht_br : t ∈ treeBranch D.tree kStar w :=
      hbag_in_branch hkw hx_lt hxK (hown x (Finset.mem_range.mpr hx_lt)) hxt.1 hxbr
    have hyK : y ∈ K := by
      by_contra hyK
      have hyown : owner y ∈ treeBranch D.tree kStar w :=
        hbag_in_branch hkw hy_lt hyK hxt.2 (hown y (Finset.mem_range.mpr hy_lt)) ht_br
      exact hy (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hy_lt, hyK, hyown⟩)
    -- Since `y ∈ D.bag kStar` and `y ∈ D.bag t` with `t ∈ treeBranch kStar w`, `y ∈ D.bag w`!
    obtain ⟨q⟩ := (hD_td.2.2.2.2.2.2.2 y hy_lt).preconnected ⟨kStar, hyK⟩ ⟨t, hxt.2⟩
    let q' := q.map (SimpleGraph.Embedding.induce _).toHom
    have hw_mem : w ∈ q'.toPath.1.support :=
      (mem_treeBranch_iff_mem_path_support hD_tree hkw q'.toPath.2).mp ht_br
    have hw_q' : w ∈ q'.support := q'.support_toPath_subset_support hw_mem
    rw [SimpleGraph.Walk.support_map, List.mem_map] at hw_q'
    obtain ⟨⟨t', ht'⟩, _, htw⟩ := hw_q'
    have htw' : t' = w := htw
    rw [htw'] at ht'
    exact Finset.mem_inter.mpr ⟨hyK, ht'⟩
  -- 3. Every branch `branchVerts w` contains `< m` vertices of `B`!
  have hbranch_inter_B_lt : ∀ {w : Fin D.k}, D.tree.Adj kStar w →
      (branchVerts w ∩ B).card < m := by
    intro w hkw
    by_contra hge
    push Not at hge
    -- Weight of `branchVerts w` is `(branchVerts w ∩ B).card ≤ B.card / 2`, so `(B \ branchVerts w).card ≥ m`!
    have hsum_bw : (branchVerts w ∩ B).card ≤ D.branchWeightOn (Finset.range Js.n) owner wt kStar w := by
      unfold TreeDecomp.branchWeightOn
      have hsub : branchVerts w ∩ B ⊆ (Finset.range Js.n).filter (fun v => owner v ∈ treeBranch D.tree kStar w) := by
        intro v hv
        have hv1 := (Finset.mem_inter.mp hv).1
        have hvf := Finset.mem_filter.mp hv1
        exact Finset.mem_filter.mpr ⟨hvf.1, hvf.2.2⟩
      calc (branchVerts w ∩ B).card
          = ∑ v ∈ branchVerts w ∩ B, wt v := by
              rw [Finset.card_eq_sum_ones]
              exact Finset.sum_congr rfl fun v hv => by simp [wt, (Finset.mem_inter.mp hv).2]
        _ ≤ ∑ v ∈ (Finset.range Js.n).filter (fun v => owner v ∈ treeBranch D.tree kStar w), wt v :=
              Finset.sum_le_sum_of_subset hsub
    have hsum_tot : ∑ v ∈ Finset.range Js.n, wt v = B.card := by
      have hfilt : (Finset.range Js.n).filter (· ∈ B) = B := by
        ext v; simp only [Finset.mem_filter, Finset.mem_range, and_iff_right_iff_imp]
        exact fun hv => Finset.mem_range.mp (hB hv)
      rw [← hfilt, Finset.card_eq_sum_ones, ← Finset.sum_filter]
    have hcent_w := hcent w hkw
    rw [hsum_tot] at hcent_w
    have hhalf : 2 * (branchVerts w ∩ B).card ≤ B.card := by wr_omega
    have hcomp_card : m ≤ (B \ branchVerts w).card := by
      have hadd := Finset.card_sdiff_add_card_inter B (branchVerts w)
      rw [Finset.inter_comm] at hadd
      wr_omega
    obtain ⟨Z₁, hZ₁sub, hZ₁card⟩ := Finset.exists_subset_card_eq hge
    obtain ⟨Z₂, hZ₂sub, hZ₂card⟩ := Finset.exists_subset_card_eq hcomp_card
    have hZ₁B : Z₁ ⊆ B := hZ₁sub.trans Finset.inter_subset_right
    have hZ₂B : Z₂ ⊆ B := hZ₂sub.trans Finset.sdiff_subset
    obtain ⟨P, hPdisj⟩ := hlink Z₁ Z₂ hZ₁B hZ₂B hZ₁card hZ₂card
    -- Build small separator `Sep = (K ∩ D.bag w) ∪ smaller(S ∩ branchVerts w, S \ branchVerts w)`.
    let S₁ := S ∩ branchVerts w
    let S₂ := S \ branchVerts w
    have hSsplit : S₁.card + S₂.card = S.card := by
      dsimp only [S₁, S₂]
      have := Finset.card_sdiff_add_card_inter S (branchVerts w); wr_omega
    let Smin := if S₁.card ≤ S₂.card then S₁ else S₂
    have hSmin_card : Smin.card ≤ (m - 1) / 2 := by
      dsimp only [Smin]; split_ifs <;> wr_omega
    let Sep := (K ∩ D.bag w) ∪ Smin
    have hSep_card : Sep.card < m := by
      dsimp only [Sep]
      have hadh : (K ∩ D.bag w).card ≤ rowsOrCliqueR h := hD_adh kStar w hkw
      have hun := Finset.card_union_le (K ∩ D.bag w) Smin
      wr_omega
    -- Every `(Z₁, Z₂)`-path in `addClique J S` crosses from `branchVerts w` to its complement,
    -- hence hits `Sep`!
    have hhit : ∀ i : Fin m, ∃ v ∈ (P i).walk.support, v ∈ Sep := by
      intro i
      have hstart : (P i).start ∈ branchVerts w :=
        (Finset.mem_inter.mp (hZ₁sub (P i).start_mem)).1
      have hend : (P i).finish ∉ branchVerts w :=
        (Finset.mem_sdiff.mp (hZ₂sub (P i).finish_mem)).2
      suffices ∀ {a b : ℕ} (q : (addCliqueGraph J S).adj.Walk a b),
          a ∈ branchVerts w → b ∉ branchVerts w → ∃ v ∈ q.support, v ∈ Sep from
        this (P i).walk hstart hend
      intro a b q
      induction q with
      | nil => intro ha hb; exact absurd ha hb
      | @cons a₁ a₂ b hadj rest ih =>
        intro ha₁ hb
        by_cases ha₂ : a₂ ∈ branchVerts w
        · obtain ⟨v, hv, hvS⟩ := ih ha₂ hb
          exact ⟨v, List.mem_cons_of_mem _ hv, hvS⟩
        · rcases (addCliqueGraph_adj_iff S).mp hadj with hJadj | ⟨_, ha₁S, ha₂S, _, _⟩
          · exact ⟨a₂, List.mem_cons_of_mem _ rest.start_mem_support,
              Finset.mem_union_left _ (hbranch_exit hkw ha₁ ha₂ hJadj)⟩
          · dsimp only [Sep, Smin]
            split_ifs
            · exact ⟨a₁, List.mem_cons_self,
                Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨ha₁S, ha₁⟩)⟩
            · exact ⟨a₂, List.mem_cons_of_mem _ rest.start_mem_support,
                Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨ha₂S, ha₂⟩)⟩
    choose f hf_supp hf_mem using hhit
    have hinj : Function.Injective (fun i : Fin m => (⟨f i, hf_mem i⟩ : Sep)) := by
      intro i j hij
      by_contra hne
      have hf_eq : f i = f j := congrArg Subtype.val hij
      exact hPdisj i j hne (f i) (hf_supp i) (hf_eq ▸ hf_supp j)
    have hle := Fintype.card_le_of_injective _ hinj
    simp only [Fintype.card_fin, Fintype.card_coe] at hle
    wr_omega
  -- Corollary: any nonempty connected `C ⊆ Finset.range J.n \ K` lies in one `branchVerts w` and
  -- has `(C ∩ B).card < m`!
  have hconn_in_branch : ∀ {C : Finset ℕ}, C ⊆ Finset.range J.n → Disjoint C K → C.Nonempty →
      (J.adj.induce (C : Set ℕ)).Connected →
      ∃ w : Fin D.k, D.tree.Adj kStar w ∧ C ⊆ branchVerts w := by
    intro C hCsub hCdisj hCne hCconn
    have hCconn' : (Js.adj.induce (C : Set ℕ)).Connected := hJs_adj.symm ▸ hCconn
    obtain ⟨w, hkw, hbr, _⟩ := hcent_comp C hCsub hCdisj hCne hCconn'
    refine ⟨w, hkw, fun v hv => Finset.mem_filter.mpr ⟨hCsub hv,
      Finset.disjoint_left.mp hCdisj hv, hbr v hv (owner v) (hown v (hCsub hv))⟩⟩
  -- 4. Now prove every `u` with `IsBigGridApex J B (rowsOrCliqueT h) m u` lies in `A`!
  intro u huApex
  by_contra huNotA
  let t := rowsOrCliqueT h
  obtain ⟨hu_lt, M, hM_mod, hM_notu, hM_disj, hM_B, hM_adj⟩ := huApex
  -- Pick one grid `M i₀` completely disjoint from `A` (since `A.card ≤ a < t`)!
  have hex_i0 : ∃ i : Fin t, ∀ x < t * t, Disjoint ((M i).branchSet x) (A : Set ℕ) := by
    by_contra hall
    push Not at hall
    have hpick : ∀ i : Fin t, ∃ x < t * t, ∃ a ∈ (M i).branchSet x, a ∈ A := by
      intro i
      obtain ⟨x, hx, hnd⟩ := hall i
      rw [Set.not_disjoint_iff] at hnd
      obtain ⟨a, ha1, ha2⟩ := hnd
      exact ⟨x, hx, a, ha1, ha2⟩
    choose fx hfx fa hfaM hfaA using hpick
    have hinj : Function.Injective (fun i : Fin t => (⟨fa i, hfaA i⟩ : A)) := by
      intro i j hij
      by_contra hne
      have hfa_eq : fa i = fa j := congrArg Subtype.val hij
      exact Set.disjoint_left.mp (hM_disj i j hne (fx i) (hfx i) (fx j) (hfx j))
        (hfaM i) (hfa_eq ▸ hfaM j)
    have hle := Fintype.card_le_of_injective _ hinj
    simp only [Fintype.card_fin, Fintype.card_coe] at hle
    have hAcard' : A.card ≤ rowsOrCliqueA h := hAcard
    have hlt := rowsOrCliqueA_lt_T h
    wr_omega
  obtain ⟨i₀, hi₀_disjA⟩ := hex_i0
  let M₀ := M i₀
  have hM₀_mod : M₀.IsModel (grid t t) J := hM_mod i₀
  let Br (x : ℕ) : Finset ℕ := (M₀.branch.getD x []).toFinset
  have hBr_mem : ∀ x v, v ∈ Br x ↔ v ∈ M₀.branchSet x := fun _ _ => List.mem_toFinset
  have hBr_coe : ∀ x, (Br x : Set ℕ) = M₀.branchSet x := fun x => by ext v; exact hBr_mem x v
  have hBr_sub : ∀ x < t * t, Br x ⊆ Finset.range J.n := fun x hx v hv =>
    Finset.mem_range.mpr (hM₀_mod.2.2.1 x hx v ((hBr_mem x v).mp hv))
  have hBr_conn : ∀ x < t * t, (J.adj.induce (Br x : Set ℕ)).Connected := fun x hx => by
    rw [hBr_coe x]; exact hM₀_mod.2.2.2.1 x hx
  have hBr_disj : ∀ x y, x < t * t → y < t * t → x ≠ y → Disjoint (Br x) (Br y) :=
    fun x y hx hy hne => by
      rw [Finset.disjoint_left]; intro v hvx hvy
      exact Set.disjoint_left.mp (hM₀_mod.2.2.2.2.1 x hx y hy hne)
        ((hBr_mem x v).mp hvx) ((hBr_mem y v).mp hvy)
  -- Every branch `Br x` (`x < t * t`) meets `K` (otherwise `|Br x ∩ B| < m`, contradiction)!
  have hBr_meets_K : ∀ x < t * t, (Br x ∩ K).Nonempty := by
    intro x hx
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty, ← Finset.disjoint_iff_inter_eq_empty] at hemp
    obtain ⟨⟨v₀, hv₀⟩⟩ := (hBr_conn x hx).nonempty
    obtain ⟨w, hkw, hsubw⟩ := hconn_in_branch (hBr_sub x hx) hemp ⟨v₀, hv₀⟩ (hBr_conn x hx)
    have hB_le : (B ∩ Br x).card ≤ (branchVerts w ∩ B).card := by
      refine Finset.card_le_card fun v hv => ?_
      obtain ⟨hvB, hvBr⟩ := Finset.mem_inter.mp hv
      exact Finset.mem_inter.mpr ⟨hsubw hvBr, hvB⟩
    have hlt := hbranch_inter_B_lt hkw
    have hge : m ≤ (B ∩ Br x).card := hM_B i₀ x hx
    wr_omega
  -- Prove `u ∈ K`! (Otherwise `u ∈ branchVerts w`, giving `t * t` distinct vertices of `K ∩ D.bag w`!)
  have huK : u ∈ K := by
    by_contra huNotK
    have hne_u : owner u ≠ kStar := by
      intro heq
      have h1 : u ∈ D.bag (owner u) := hown u (Finset.mem_range.mpr hu_lt)
      rw [heq] at h1; exact huNotK h1
    obtain ⟨w, hkw, hu_br⟩ := exists_adj_mem_treeBranch_of_ne hD_tree hne_u
    have hu_in_bw : u ∈ branchVerts w :=
      Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hu_lt, huNotK, hu_br⟩
    have hex_hit : ∀ x : Fin (t * t), ∃ z ∈ Br x.1, z ∈ K ∩ D.bag w := by
      intro x
      obtain ⟨v, hvM, huv⟩ := hM_adj i₀ x.1 x.2
      have hvBr : v ∈ Br x.1 := (hBr_mem x.1 v).mpr hvM
      by_cases hv_bw : v ∈ branchVerts w
      · obtain ⟨k₀, hk₀⟩ := hBr_meets_K x.1 x.2
        obtain ⟨hk₀Br, hk₀K⟩ := Finset.mem_inter.mp hk₀
        obtain ⟨q⟩ := (hBr_conn x.1 x.2).preconnected ⟨v, hvBr⟩ ⟨k₀, hk₀Br⟩
        have hk₀_not : k₀ ∉ branchVerts w := fun h => (Finset.mem_filter.mp h).2.1 hk₀K
        suffices ∀ {a b : (Br x.1 : Set ℕ)} (p : (J.adj.induce (Br x.1 : Set ℕ)).Walk a b),
            a.1 ∈ branchVerts w → b.1 ∉ branchVerts w → ∃ z ∈ Br x.1, z ∈ K ∩ D.bag w from
          this q hv_bw hk₀_not
        intro a b p
        induction p with
        | nil => intro ha hb; exact absurd ha hb
        | @cons a₁ a₂ b hadj _ ih =>
          intro ha₁ hb
          by_cases ha₂ : a₂.1 ∈ branchVerts w
          · exact ih ha₂ hb
          · exact ⟨a₂.1, a₂.2, hbranch_exit hkw ha₁ ha₂ hadj⟩
      · exact ⟨v, hvBr, hbranch_exit hkw hu_in_bw hv_bw huv⟩
    choose fz hfzBr hfzAdh using hex_hit
    have hinj : Function.Injective (fun x : Fin (t * t) => (⟨fz x, hfzAdh x⟩ : (K ∩ D.bag w : Finset ℕ))) := by
      intro x y hxy
      by_contra hne
      have hfz_eq : fz x = fz y := congrArg Subtype.val hxy
      exact Finset.disjoint_left.mp (hBr_disj x.1 y.1 x.2 y.2 (Fin.val_ne_of_ne hne))
        (hfzBr x) (hfz_eq ▸ hfzBr y)
    have hcard := Fintype.card_le_of_injective _ hinj
    simp only [Fintype.card_fin] at hcard
    have hcard' : t * t ≤ (K ∩ D.bag w).card := by simpa using hcard
    have hadh : (K ∩ D.bag w).card ≤ rowsOrCliqueR h := hD_adh kStar w hkw
    have hrt : rowsOrCliqueR h < t := rowsOrCliqueR_lt_T h
    have ht2 : 2 ≤ t := two_le_rowsOrCliqueT h
    have htt : t ≤ t * t := Nat.le_mul_self t
    wr_omega
  exact torso_apexGrid_contra (rowsOrCliqueB_le_T h) hJs_adj branchVerts
    (fun w v hv => (Finset.mem_filter.mp hv).2.1) hbranch_exit hconn_in_branch
    hEapex hEemb hEgen hEvort hEw huK huNotA hM₀_mod (hM_notu i₀) (hM_adj i₀)
    hi₀_disjA (fun x hx => by
      obtain ⟨v, hv⟩ := hBr_meets_K x hx
      obtain ⟨hvBr, hvK⟩ := Finset.mem_inter.mp hv
      exact ⟨v, (hBr_mem x v).mp hvBr, hvK⟩)

/-! ## Section 3: Helpers for per-bag apex peeling -/

/-- Monotonicity of `folioOn` equality under shrinking the named set `S ⊆ Y`. -/
theorem folioOn_eq_of_subset {G : Graph} (_hG : G.IsValid) {U Y S : Finset ℕ} {d : ℕ}
    (hU : U ⊆ Finset.range G.n) (_hYU : Y ⊆ U) (hSY : S ⊆ Y)
    (hfol : folioOn G U Y d = folio G Y d) :
    folioOn G U S d = folio G S d := by
  rw [← folioOn_range_eq_folio G Y d, folioOn_eq_iff] at hfol
  rw [← folioOn_range_eq_folio G S d, folioOn_eq_iff]
  intro R hdet
  constructor
  · exact Row.HasModelOn.mono hU
  · intro ⟨M, _⟩
    let extra : Fin R.n → Finset ℕ := fun v => M.branch v ∩ (Y \ S)
    have hsub : ∀ v, extra v ⊆ Y \ S := fun _ => Finset.inter_subset_right
    have hdisj : ∀ u v, u ≠ v → Disjoint (extra u) (extra v) := fun u v huv =>
      (M.branch_disjoint u v huv).mono Finset.inter_subset_left Finset.inter_subset_left
    let R' : Row Y :=
      { n := R.n
        graph := R.graph
        label := fun v => R.label v ∪ extra v
        label_subset := fun v => Finset.union_subset ((R.label_subset v).trans hSY)
          ((hsub v).trans Finset.sdiff_subset)
        label_disjoint := fun u v huv => by
          rw [Finset.disjoint_union_left, Finset.disjoint_union_right, Finset.disjoint_union_right]
          refine ⟨⟨R.label_disjoint u v huv, ?_⟩, ⟨?_, hdisj u v huv⟩⟩
          · rw [Finset.disjoint_left]; intro x hx hy
            exact (Finset.mem_sdiff.mp (hsub v hy)).2 (R.label_subset u hx)
          · rw [Finset.disjoint_left]; intro x hx hy
            exact (Finset.mem_sdiff.mp (hsub u hx)).2 (R.label_subset v hy) }
    have hdet' : R'.detail ≤ d := by
      refine le_trans ?_ hdet
      unfold Row.detail
      refine Finset.card_le_card fun v hv => ?_
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, R', Finset.union_eq_empty] at hv ⊢
      exact hv.1
    have hM' : R'.HasModelOn G (Finset.range G.n) := by
      refine ⟨⟨M.branch, M.branch_subset, M.branch_connected, M.branch_disjoint, ?_, M.has_join⟩,
        fun u v hv => Finset.mem_range.mpr (M.branch_subset u v hv)⟩
      intro u; ext x
      simp only [R', extra, Finset.mem_inter, Finset.mem_union, Finset.mem_sdiff]
      rw [← M.branch_inter_names u, Finset.mem_inter]
      constructor
      · rintro ⟨hxb, hxY⟩
        by_cases hxS : x ∈ S
        · exact Or.inl ⟨hxb, hxS⟩
        · exact Or.inr ⟨hxb, hxY, hxS⟩
      · rintro (⟨hxb, hxS⟩ | ⟨hxb, hxY, _⟩)
        · exact ⟨hxb, hSY hxS⟩
        · exact ⟨hxb, hxY⟩
    obtain ⟨M₂, hM₂U⟩ := (hfol R' hdet').mpr hM'
    refine ⟨⟨M₂.branch, M₂.branch_subset, M₂.branch_connected, M₂.branch_disjoint, ?_, M₂.has_join⟩, hM₂U⟩
    intro u; ext x
    simp only [Finset.mem_inter]
    constructor
    · rintro ⟨hxb, hxS⟩
      have hxY : x ∈ M₂.branch u ∩ Y := Finset.mem_inter.mpr ⟨hxb, hSY hxS⟩
      rw [M₂.branch_inter_names u] at hxY
      rcases Finset.mem_union.mp hxY with hxR | hxe
      · exact hxR
      · exact absurd hxS (Finset.mem_sdiff.mp (hsub u hxe)).2
    · intro hxR
      have hxS : x ∈ S := R.label_subset u hxR
      have hxext : x ∈ R'.label u := Finset.mem_union_left _ hxR
      rw [← M₂.branch_inter_names u] at hxext
      exact ⟨(Finset.mem_inter.mp hxext).1, hxS⟩

/-- Lift a minor model of a simple graph `H` from `inducedSubgraph J U` back to `J`. -/
theorem hasMinor_of_inducedSubgraph {H J : Graph} {U : Finset ℕ}
    (hH : H.IsSimple) (hJ : J.IsValid) (hmin : H.HasMinor (inducedSubgraph J U)) :
    H.HasMinor J := by
  obtain ⟨M, hM⟩ := hmin
  let φ : ℕ → ℕ := fun i => (inducedOrigV J U).getD i 0
  have hφ_lt : ∀ i < (inducedSubgraph J U).n, φ i < J.n := fun i hi =>
    (inducedOrigV_getD_mem hi).1
  have hφ_inj : ∀ i j, i < (inducedSubgraph J U).n → j < (inducedSubgraph J U).n →
      φ i = φ j → i = j := fun i j hi hj hEq => by
    dsimp only [φ] at hEq
    rw [← inducedNewId_origV_getD hi, ← inducedNewId_origV_getD hj, hEq]
  have hφ_adj : ∀ i j, i < (inducedSubgraph J U).n → j < (inducedSubgraph J U).n →
      (inducedSubgraph J U).adj.Adj i j → J.adj.Adj (φ i) (φ j) := fun i j hi hj hadj =>
    (inducedSubgraph_adj_iff hJ hi hj).mp hadj
  have hex_e : ∀ j : Fin H.m, ∃ idx : Fin J.m,
      ∃ a ∈ M.branchSet (H.edge j).1, ∃ b ∈ M.branchSet (H.edge j).2,
        Joins (J.edge idx) (φ a) (φ b) := by
    intro j
    obtain ⟨hm, a, ha, b, hb, hj⟩ := hM.2.2.2.2.2 j
    have hlt := hH.1 _ (List.getElem_mem j.2)
    have hne := hH.2.1 _ (List.getElem_mem j.2)
    have hab : a ≠ b := fun h =>
      Set.disjoint_left.mp (hM.2.2.2.2.1 _ hlt.1 _ hlt.2 hne) ha (h ▸ hb)
    have hadj_sub : (inducedSubgraph J U).adj.Adj a b :=
      ⟨hab, (inducedSubgraph J U).edge ⟨M.edge.getD j.1 0, hm⟩, List.getElem_mem hm, hj⟩
    have hadj_J := hφ_adj a b (hM.2.2.1 _ hlt.1 a ha) (hM.2.2.1 _ hlt.2 b hb) hadj_sub
    obtain ⟨_, eJ, heJ, hjJ⟩ := hadj_J
    obtain ⟨idx, hidx, hget⟩ := List.mem_iff_getElem.mp heJ
    exact ⟨⟨idx, hidx⟩, a, ha, b, hb, by change Joins J.edges[idx] _ _; rw [hget]; exact hjJ⟩
  choose fIdx fa hfa fb hfb hfj using hex_e
  let M' : MinorModel :=
    { branch := (List.range H.n).map fun x => (M.branch.getD x []).map φ
      edge := (List.finRange H.m).map fun j => (fIdx j).1 }
  have hbset : ∀ x < H.n, M'.branchSet x = φ '' M.branchSet x := fun x hx => by
    ext v; change v ∈ M'.branch.getD x [] ↔ _
    rw [List.getD_eq_getElem _ _ (by simp [M', hx])]
    simp [M', MinorModel.branchSet]
  refine ⟨M', by simp [M'], by simp [M'], ?_, ?_, ?_, ?_⟩
  · intro x hx v hv
    rw [hbset x hx] at hv
    obtain ⟨i, hi, rfl⟩ := hv
    exact hφ_lt i (hM.2.2.1 x hx i hi)
  · intro x hx
    rw [hbset x hx]
    obtain ⟨⟨i₀, hi₀⟩⟩ := (hM.2.2.2.1 x hx).nonempty
    refine { nonempty := ⟨⟨φ i₀, i₀, hi₀, rfl⟩⟩, preconnected := ?_ }
    rintro ⟨_, a, ha, rfl⟩ ⟨_, b, hb, rfl⟩
    obtain ⟨w⟩ := (hM.2.2.2.1 x hx).preconnected ⟨a, ha⟩ ⟨b, hb⟩
    let emb : ((inducedSubgraph J U).adj.induce (M.branchSet x)) →g
        (J.adj.induce (φ '' M.branchSet x)) :=
      ⟨fun z => ⟨φ z.1, z.1, z.2, rfl⟩,
       fun {s t} hst => hφ_adj s.1 t.1 (hM.2.2.1 x hx s.1 s.2) (hM.2.2.1 x hx t.1 t.2) hst⟩
    exact ⟨w.map emb⟩
  · intro x hx y hy hxy
    rw [hbset x hx, hbset y hy, Set.disjoint_left]
    rintro _ ⟨i, hi, rfl⟩ ⟨j, hj, hji⟩
    have hij := hφ_inj j i (hM.2.2.1 y hy j hj) (hM.2.2.1 x hx i hi) hji
    exact Set.disjoint_left.mp (hM.2.2.2.2.1 x hx y hy hxy) hi (hij ▸ hj)
  · intro j
    have hlt : (H.edge j).1 < H.n ∧ (H.edge j).2 < H.n := hH.1 (H.edge j) (List.getElem_mem j.2)
    have hget : M'.edge.getD j.1 0 = (fIdx j).1 := by
      dsimp only [M']
      rw [List.getD_eq_getElem _ _ (by simp [j.2]), List.getElem_map, List.getElem_finRange]
      rfl
    refine ⟨hget.symm ▸ (fIdx j).2, φ (fa j), by rw [hbset _ hlt.1]; exact ⟨fa j, hfa j, rfl⟩,
      φ (fb j), by rw [hbset _ hlt.2]; exact ⟨fb j, hfb j, rfl⟩, ?_⟩
    have hfin : (⟨M'.edge.getD j.1 0, hget.symm ▸ (fIdx j).2⟩ : Fin J.m) = fIdx j := Fin.ext hget
    rw [hfin]; exact hfj j

/-- Lift a top-apex grid from `inducedSubgraph J U` (`U ⊆ Finset.range J.n`) to `J`, keeping all
vertices inside `U` and preserving the original vertex `(inducedOrigV J U).getD u₀ 0`. -/
theorem lift_topApexGrid_of_inducedSubgraph {J : Graph} {U : Finset ℕ} {p u₀ : ℕ}
    {M₀ : MinorModel} (hJ : J.IsValid) (htop : IsTopApexGrid (inducedSubgraph J U) p u₀ M₀) :
    ∃ M : MinorModel,
      (inducedOrigV J U).getD u₀ 0 ∈ U ∧
      IsTopApexGrid J p ((inducedOrigV J U).getD u₀ 0) M ∧
      ∀ x < p * p, ∀ v ∈ M.branchSet x, v ∈ U := by
  obtain ⟨hu₀_lt, hM₀, hM₀_notu, hM₀_adj⟩ := htop
  let φ : ℕ → ℕ := fun i => (inducedOrigV J U).getD i 0
  have hφ_mem : ∀ i < (inducedSubgraph J U).n, φ i < J.n ∧ φ i ∈ U := fun i hi =>
    inducedOrigV_getD_mem hi
  have hφ_inj : ∀ i j, i < (inducedSubgraph J U).n → j < (inducedSubgraph J U).n →
      φ i = φ j → i = j := fun i j hi hj hEq => by
    dsimp only [φ] at hEq
    rw [← inducedNewId_origV_getD hi, ← inducedNewId_origV_getD hj, hEq]
  have hφ_adj : ∀ i j, i < (inducedSubgraph J U).n → j < (inducedSubgraph J U).n →
      (inducedSubgraph J U).adj.Adj i j → J.adj.Adj (φ i) (φ j) := fun i j hi hj hadj =>
    (inducedSubgraph_adj_iff hJ hi hj).mp hadj
  have hex_e : ∀ j : Fin (grid p p).m, ∃ idx : Fin J.m,
      ∃ a ∈ M₀.branchSet ((grid p p).edge j).1, ∃ b ∈ M₀.branchSet ((grid p p).edge j).2,
        Joins (J.edge idx) (φ a) (φ b) := by
    intro j
    obtain ⟨hm, a, ha, b, hb, hj⟩ := hM₀.2.2.2.2.2 j
    have hlt := grid_isValid p p _ (List.getElem_mem j.2)
    have hne := (grid_isSimple p p).2.1 _ (List.getElem_mem j.2)
    have hab : a ≠ b := fun h =>
      Set.disjoint_left.mp (hM₀.2.2.2.2.1 _ hlt.1 _ hlt.2 hne) ha (h ▸ hb)
    have hadj_J := hφ_adj a b (hM₀.2.2.1 _ hlt.1 a ha) (hM₀.2.2.1 _ hlt.2 b hb)
      ⟨hab, (inducedSubgraph J U).edge ⟨M₀.edge.getD j.1 0, hm⟩, List.getElem_mem hm, hj⟩
    obtain ⟨_, eJ, heJ, hjJ⟩ := hadj_J
    obtain ⟨idx, hidx, hget⟩ := List.mem_iff_getElem.mp heJ
    exact ⟨⟨idx, hidx⟩, a, ha, b, hb, by change Joins J.edges[idx] _ _; rw [hget]; exact hjJ⟩
  choose fIdx fa hfa fb hfb hfj using hex_e
  let M : MinorModel :=
    { branch := (List.range (grid p p).n).map fun x => (M₀.branch.getD x []).map φ
      edge := (List.finRange (grid p p).m).map fun j => (fIdx j).1 }
  have hbset : ∀ x < p * p, M.branchSet x = φ '' M₀.branchSet x := fun x hx => by
    ext v; change v ∈ M.branch.getD x [] ↔ _
    rw [List.getD_eq_getElem _ _ (by simp [M, grid, hx])]
    simp [M, MinorModel.branchSet]
  refine ⟨M, (hφ_mem u₀ hu₀_lt).2,
    ⟨(hφ_mem u₀ hu₀_lt).1, ⟨by simp [M], by simp [M], ?_, ?_, ?_, ?_⟩, ?_, ?_⟩, ?_⟩
  · intro x hx v hv
    rw [hbset x hx] at hv; obtain ⟨i, hi, rfl⟩ := hv
    exact (hφ_mem i (hM₀.2.2.1 x hx i hi)).1
  · intro x hx
    rw [hbset x hx]
    obtain ⟨⟨i₀, hi₀⟩⟩ := (hM₀.2.2.2.1 x hx).nonempty
    refine { nonempty := ⟨⟨φ i₀, i₀, hi₀, rfl⟩⟩, preconnected := ?_ }
    rintro ⟨_, a, ha, rfl⟩ ⟨_, b, hb, rfl⟩
    obtain ⟨w⟩ := (hM₀.2.2.2.1 x hx).preconnected ⟨a, ha⟩ ⟨b, hb⟩
    let emb : ((inducedSubgraph J U).adj.induce (M₀.branchSet x)) →g
        (J.adj.induce (φ '' M₀.branchSet x)) :=
      ⟨fun z => ⟨φ z.1, z.1, z.2, rfl⟩,
       fun {s t} hst => hφ_adj s.1 t.1 (hM₀.2.2.1 x hx s.1 s.2) (hM₀.2.2.1 x hx t.1 t.2) hst⟩
    exact ⟨w.map emb⟩
  · intro x hx y hy hxy
    rw [hbset x hx, hbset y hy, Set.disjoint_left]
    rintro _ ⟨i, hi, rfl⟩ ⟨j, hj, hji⟩
    exact Set.disjoint_left.mp (hM₀.2.2.2.2.1 x hx y hy hxy) hi
      ((hφ_inj j i (hM₀.2.2.1 y hy j hj) (hM₀.2.2.1 x hx i hi) hji) ▸ hj)
  · intro j
    have hlt : ((grid p p).edge j).1 < p * p ∧ ((grid p p).edge j).2 < p * p :=
      grid_isValid p p ((grid p p).edge j) (List.getElem_mem j.2)
    have hget : M.edge.getD j.1 0 = (fIdx j).1 := by
      dsimp only [M]
      rw [List.getD_eq_getElem _ _ (by simp [j.2]), List.getElem_map, List.getElem_finRange]
      rfl
    refine ⟨hget.symm ▸ (fIdx j).2, φ (fa j), by rw [hbset _ hlt.1]; exact ⟨fa j, hfa j, rfl⟩,
      φ (fb j), by rw [hbset _ hlt.2]; exact ⟨fb j, hfb j, rfl⟩, ?_⟩
    have hfin : (⟨M.edge.getD j.1 0, hget.symm ▸ (fIdx j).2⟩ : Fin J.m) = fIdx j := Fin.ext hget
    rw [hfin]; exact hfj j
  · intro x hx hmem
    rw [hbset x hx] at hmem
    obtain ⟨i, hi, hiEq⟩ := hmem
    have : i = u₀ := hφ_inj i u₀ (hM₀.2.2.1 x hx i hi) hu₀_lt hiEq
    exact hM₀_notu x hx (this ▸ hi)
  · intro x hx
    obtain ⟨v, hv, hadj⟩ := hM₀_adj x hx
    exact ⟨φ v, by rw [hbset x hx]; exact ⟨v, hv, rfl⟩,
      hφ_adj u₀ v hu₀_lt (hM₀.2.2.1 x hx v hv) hadj⟩
  · intro x hx v hv
    rw [hbset x hx] at hv; obtain ⟨i, hi, rfl⟩ := hv
    exact (hφ_mem i (hM₀.2.2.1 x hx i hi)).2

private lemma block_coord_lt {i r dr t L : ℕ} (hi : i < t) (hr : r < t) (hdr : dr < L) :
    i * (t * L) + r * L + dr < t * t * L := by
  have h1 : r * L + dr < t * L := by
    have : (r + 1) * L ≤ t * L := Nat.mul_le_mul_right L hr
    rw [Nat.add_mul, Nat.one_mul] at this
    wr_omega
  have h2 : (i + 1) * (t * L) ≤ t * (t * L) := Nat.mul_le_mul_right (t * L) hi
  rw [Nat.add_mul, Nat.one_mul] at h2
  rw [Nat.mul_assoc]
  wr_omega

/-- From a top-apex grid of side `p = t * t * L` (`L = max m (e + 1)`, `1 ≤ t`) in `J` where every
connected subset of `J - B` has size at most `e`, extract `t` pairwise vertex-disjoint `t × t`
grid minor models proving `IsBigGridApex J B t m u`. -/
theorem isBigGridApex_of_topApexGrid {J : Graph} {B : Finset ℕ} {t m e u : ℕ}
    {M : MinorModel}
    (ht : 1 ≤ t)
    (hcomp : ∀ C : Finset ℕ, C ⊆ Finset.range J.n \ B → J.IsConnectedSet (C : Set ℕ) → C.card ≤ e)
    (htop : IsTopApexGrid J (t * t * max m (e + 1)) u M) :
    IsBigGridApex J B t m u := by
  classical
  let L := max m (e + 1)
  have hL_pos : 0 < L := by dsimp only [L]; wr_omega
  have hmL : m ≤ L := le_max_left _ _
  have heL : e < L := by dsimp only [L]; wr_omega
  let p := t * t * L
  obtain ⟨hu_lt, hM, hM_notu, hM_adj⟩ := htop
  -- Helper: adjacent cells of `grid p p` have a `J`-edge between their branches!
  have hcell_join : ∀ x y : ℕ, (grid p p).adj.Adj x y →
      ∃ a ∈ M.branchSet x, ∃ b ∈ M.branchSet y, J.adj.Adj a b := by
    intro x y ⟨hne, e0, he0, hj⟩
    obtain ⟨j, hj_lt, rfl⟩ := List.mem_iff_getElem.mp he0
    obtain ⟨hm, a, ha, b, hb, hjoin⟩ := hM.2.2.2.2.2 ⟨j, hj_lt⟩
    change a ∈ M.branchSet ((grid p p).edges[j]'hj_lt).1 at ha
    change b ∈ M.branchSet ((grid p p).edges[j]'hj_lt).2 at hb
    have hlt := grid_isValid p p _ (List.getElem_mem hj_lt)
    have hne_e := (grid_isSimple p p).2.1 _ (List.getElem_mem hj_lt)
    have hab : a ≠ b := fun h =>
      Set.disjoint_left.mp (hM.2.2.2.2.1 _ hlt.1 _ hlt.2 hne_e) ha (h ▸ hb)
    have hJab : J.adj.Adj a b := ⟨hab, J.edge ⟨M.edge.getD j 0, hm⟩, List.getElem_mem hm, hjoin⟩
    rcases hj with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact ⟨a, h1 ▸ ha, b, h2 ▸ hb, hJab⟩
    · exact ⟨b, h2 ▸ hb, a, h1 ▸ ha, hJab.symm⟩
  -- For any `grid p p`-connected set `S ⊆ Finset.range (p * p)`, the union of `M.branchSet x`
  -- (`x ∈ S`) is `J`-connected!
  have hbiUnion_conn : ∀ (S : Finset ℕ), (∀ x ∈ S, x < p * p) →
      ((grid p p).adj.induce (S : Set ℕ)).Connected →
      J.IsConnectedSet ((S.biUnion fun x => (M.branch.getD x []).toFinset : Finset ℕ) : Set ℕ) := by
    intro S hSlt hSconn
    let U := S.biUnion fun x => (M.branch.getD x []).toFinset
    have hmem_U : ∀ x ∈ S, ∀ v ∈ M.branchSet x, v ∈ U := fun x hx v hv =>
      Finset.mem_biUnion.mpr ⟨x, hx, List.mem_toFinset.mpr hv⟩
    obtain ⟨⟨x₀, hx₀⟩⟩ := hSconn.nonempty
    obtain ⟨⟨v₀, hv₀⟩⟩ := (hM.2.2.2.1 x₀ (hSlt x₀ hx₀)).nonempty
    have hsame : ∀ x (hx : x ∈ S) a (ha : a ∈ M.branchSet x) b (hb : b ∈ M.branchSet x),
        (J.adj.induce (U : Set ℕ)).Reachable ⟨a, hmem_U x hx a ha⟩ ⟨b, hmem_U x hx b hb⟩ := by
      intro x hx a ha b hb
      obtain ⟨w⟩ := (hM.2.2.2.1 x (hSlt x hx)).preconnected ⟨a, ha⟩ ⟨b, hb⟩
      let emb : (J.adj.induce (M.branchSet x)) →g (J.adj.induce (U : Set ℕ)) :=
        ⟨fun z => ⟨z.1, hmem_U x hx z.1 z.2⟩, fun h => h⟩
      exact ⟨w.map emb⟩
    refine { nonempty := ⟨⟨v₀, hmem_U x₀ hx₀ v₀ hv₀⟩⟩, preconnected := ?_ }
    intro ⟨a, ha⟩ ⟨b, hb⟩
    obtain ⟨xa, hxaS, hax⟩ := Finset.mem_biUnion.mp ha
    obtain ⟨xb, hxbS, hbx⟩ := Finset.mem_biUnion.mp hb
    obtain ⟨w⟩ := hSconn.preconnected ⟨xa, hxaS⟩ ⟨xb, hxbS⟩
    suffices ∀ {s₁ s₂ : (S : Set ℕ)} (_ : ((grid p p).adj.induce (S : Set ℕ)).Walk s₁ s₂)
        (vs₁ : ℕ) (hs₁ : vs₁ ∈ M.branchSet s₁.1) (vs₂ : ℕ) (hs₂ : vs₂ ∈ M.branchSet s₂.1),
        (J.adj.induce (U : Set ℕ)).Reachable
          ⟨vs₁, hmem_U s₁.1 s₁.2 vs₁ hs₁⟩ ⟨vs₂, hmem_U s₂.1 s₂.2 vs₂ hs₂⟩ from
      this w a (List.mem_toFinset.mp hax) b (List.mem_toFinset.mp hbx)
    intro s₁ s₂ w
    induction w with
    | @nil s => intro v1 h1 v2 h2; exact hsame s.1 s.2 v1 h1 v2 h2
    | @cons s₁ s₂ _ h12 _ ih =>
      intro v1 h1 v2 h2
      obtain ⟨p1, hp1, p2, hp2, hp12⟩ := hcell_join s₁.1 s₂.1 h12
      have hstep : (J.adj.induce (U : Set ℕ)).Adj ⟨p1, hmem_U s₁.1 s₁.2 p1 hp1⟩
          ⟨p2, hmem_U s₂.1 s₂.2 p2 hp2⟩ := hp12
      exact (hsame s₁.1 s₁.2 v1 h1 p1 hp1).trans
        ((SimpleGraph.Adj.reachable hstep).trans (ih p2 hp2 v2 h2))
  -- Block `cells i x` (`i : Fin t`, `x < t * t`) is the `L × L` square at
  -- `(i * t * L + (x / t) * L, i * t * L + (x % t) * L)`.
  let cells (i : Fin t) (x : ℕ) : Finset ℕ :=
    (Finset.range L ×ˢ Finset.range L).image fun q =>
      gridVertex p (i.1 * (t * L) + (x / t) * L + q.1) (i.1 * (t * L) + (x % t) * L + q.2)
  have hcells_lt : ∀ (i : Fin t) (x : ℕ), x < t * t → ∀ z ∈ cells i x, z < p * p := by
    intro i x hx z hz
    obtain ⟨⟨dr, dc⟩, hq, rfl⟩ := Finset.mem_image.mp hz
    obtain ⟨hdr, hdc⟩ := Finset.mem_product.mp hq
    rw [Finset.mem_range] at hdr hdc
    exact gridVertex_lt (block_coord_lt i.2 (Nat.div_lt_of_lt_mul hx) hdr)
      (block_coord_lt i.2 (Nat.mod_lt x (by wr_omega)) hdc)
  have hcells_disj : ∀ (i₁ i₂ : Fin t) (x₁ x₂ : ℕ), x₁ < t * t → x₂ < t * t →
      (i₁ ≠ i₂ ∨ x₁ ≠ x₂) → Disjoint (cells i₁ x₁) (cells i₂ x₂) := by
    intro i₁ i₂ x₁ x₂ hx₁ hx₂ hne
    rw [Finset.disjoint_left]
    intro z hz1 hz2
    obtain ⟨⟨dr1, dc1⟩, hq1, rfl⟩ := Finset.mem_image.mp hz1
    obtain ⟨⟨dr2, dc2⟩, hq2, hEq⟩ := Finset.mem_image.mp hz2
    obtain ⟨hdr1, hdc1⟩ := Finset.mem_product.mp hq1
    obtain ⟨hdr2, hdc2⟩ := Finset.mem_product.mp hq2
    rw [Finset.mem_range] at hdr1 hdc1 hdr2 hdc2
    have hr1 : x₁ / t < t := Nat.div_lt_of_lt_mul hx₁
    have hc1 : x₁ % t < t := Nat.mod_lt x₁ (by wr_omega)
    have hr2 : x₂ / t < t := Nat.div_lt_of_lt_mul hx₂
    have hc2 : x₂ % t < t := Nat.mod_lt x₂ (by wr_omega)
    have hcol1 : i₁.1 * (t * L) + (x₁ % t) * L + dc1 < p := block_coord_lt i₁.2 hc1 hdc1
    have hcol2 : i₂.1 * (t * L) + (x₂ % t) * L + dc2 < p := block_coord_lt i₂.2 hc2 hdc2
    have ⟨hrowEq, hcolEq⟩ := gridVertex_inj hcol2 hcol1 hEq
    have htL_pos : 0 < t * L := Nat.mul_pos (by wr_omega) hL_pos
    have hrem1 : (x₁ / t) * L + dr1 < t * L := by
      have : (x₁ / t + 1) * L ≤ t * L := Nat.mul_le_mul_right L hr1
      rw [Nat.add_mul, Nat.one_mul] at this; wr_omega
    have hrem2 : (x₂ / t) * L + dr2 < t * L := by
      have : (x₂ / t + 1) * L ≤ t * L := Nat.mul_le_mul_right L hr2
      rw [Nat.add_mul, Nat.one_mul] at this; wr_omega
    have hi_eq : i₁ = i₂ := Fin.ext (by
      have h1 : (i₁.1 * (t * L) + ((x₁ / t) * L + dr1)) / (t * L) = i₁.1 := by
        rw [Nat.mul_comm, Nat.mul_add_div htL_pos, Nat.div_eq_of_lt hrem1, Nat.add_zero]
      have h2 : (i₂.1 * (t * L) + ((x₂ / t) * L + dr2)) / (t * L) = i₂.1 := by
        rw [Nat.mul_comm, Nat.mul_add_div htL_pos, Nat.div_eq_of_lt hrem2, Nat.add_zero]
      have h3 : i₂.1 * (t * L) + ((x₂ / t) * L + dr2) = i₁.1 * (t * L) + ((x₁ / t) * L + dr1) := by wr_omega
      rw [← h1, ← h2, h3])
    subst hi_eq
    have hqr : x₁ / t = x₂ / t := by
      have h1 : ((x₁ / t) * L + dr1) / L = x₁ / t := by
        rw [Nat.mul_comm, Nat.mul_add_div hL_pos, Nat.div_eq_of_lt hdr1, Nat.add_zero]
      have h2 : ((x₂ / t) * L + dr2) / L = x₂ / t := by
        rw [Nat.mul_comm, Nat.mul_add_div hL_pos, Nat.div_eq_of_lt hdr2, Nat.add_zero]
      have h3 : (x₂ / t) * L + dr2 = (x₁ / t) * L + dr1 := by wr_omega
      rw [← h1, ← h2, h3]
    have hqc : x₁ % t = x₂ % t := by
      have h1 : ((x₁ % t) * L + dc1) / L = x₁ % t := by
        rw [Nat.mul_comm, Nat.mul_add_div hL_pos, Nat.div_eq_of_lt hdc1, Nat.add_zero]
      have h2 : ((x₂ % t) * L + dc2) / L = x₂ % t := by
        rw [Nat.mul_comm, Nat.mul_add_div hL_pos, Nat.div_eq_of_lt hdc2, Nat.add_zero]
      have h3 : (x₂ % t) * L + dc2 = (x₁ % t) * L + dc1 := by wr_omega
      rw [← h1, ← h2, h3]
    have hx_eq : x₁ = x₂ := by
      have d1 := Nat.div_add_mod x₁ t; have d2 := Nat.div_add_mod x₂ t
      rw [hqr, hqc] at d1; wr_omega
    rcases hne with h | h
    · exact h rfl
    · exact h hx_eq
  -- Each `cells i x` is connected in `grid p p`!
  have hcells_conn : ∀ (i : Fin t) (x : ℕ), x < t * t →
      ((grid p p).adj.induce (cells i x : Set ℕ)).Connected := by
    intro i x hx
    let r0 := i.1 * (t * L) + (x / t) * L
    let c0 := i.1 * (t * L) + (x % t) * L
    have hr0_lt : ∀ dr < L, r0 + dr < p := fun dr hdr =>
      block_coord_lt i.2 (Nat.div_lt_of_lt_mul hx) hdr
    have hc0_lt : ∀ dc < L, c0 + dc < p := fun dc hdc =>
      block_coord_lt i.2 (Nat.mod_lt x (by wr_omega)) hdc
    have hmem : ∀ dr < L, ∀ dc < L, gridVertex p (r0 + dr) (c0 + dc) ∈ cells i x := fun dr hdr dc hdc =>
      Finset.mem_image.mpr ⟨(dr, dc), Finset.mem_product.mpr ⟨Finset.mem_range.mpr hdr, Finset.mem_range.mpr hdc⟩, rfl⟩
    refine { nonempty := ⟨⟨gridVertex p (r0 + 0) (c0 + 0), hmem 0 hL_pos 0 hL_pos⟩⟩, preconnected := ?_ }
    have hto0 : ∀ dr (hdr : dr < L) dc (hdc : dc < L),
        ((grid p p).adj.induce (cells i x : Set ℕ)).Reachable
          ⟨gridVertex p (r0 + dr) (c0 + dc), hmem dr hdr dc hdc⟩
          ⟨gridVertex p (r0 + 0) (c0 + 0), hmem 0 hL_pos 0 hL_pos⟩ := by
      intro dr
      induction dr with
      | zero =>
        intro _ dc
        induction dc with
        | zero => intro _; exact .refl _
        | succ dc ih =>
          intro hdc
          have hadj : (grid p p).adj.Adj (gridVertex p (r0 + 0) (c0 + dc))
              (gridVertex p (r0 + 0) (c0 + (dc + 1))) := by
            have h1 := grid_adj_horiz (r := p) (c := p) (i := r0 + 0) (j := c0 + dc)
              (hr0_lt 0 hL_pos) (by have := hc0_lt (dc + 1) hdc; wr_omega)
            simpa [Nat.add_assoc] using h1
          have hstep : ((grid p p).adj.induce (cells i x : Set ℕ)).Adj
              ⟨gridVertex p (r0 + 0) (c0 + (dc + 1)), hmem 0 hL_pos (dc + 1) hdc⟩
              ⟨gridVertex p (r0 + 0) (c0 + dc), hmem 0 hL_pos dc (by wr_omega)⟩ := hadj.symm
          exact (SimpleGraph.Adj.reachable hstep).trans (ih (by wr_omega))
      | succ dr ih =>
        intro hdr dc hdc
        have hadj : (grid p p).adj.Adj (gridVertex p (r0 + dr) (c0 + dc))
            (gridVertex p (r0 + (dr + 1)) (c0 + dc)) := by
          have h1 := grid_adj_vert (r := p) (c := p) (i := r0 + dr) (j := c0 + dc)
            (by have := hr0_lt (dr + 1) hdr; wr_omega) (hc0_lt dc hdc)
          simpa [Nat.add_assoc] using h1
        have hstep : ((grid p p).adj.induce (cells i x : Set ℕ)).Adj
            ⟨gridVertex p (r0 + (dr + 1)) (c0 + dc), hmem (dr + 1) hdr dc hdc⟩
            ⟨gridVertex p (r0 + dr) (c0 + dc), hmem dr (by wr_omega) dc hdc⟩ := hadj.symm
        exact (SimpleGraph.Adj.reachable hstep).trans (ih (by wr_omega) dc hdc)
    rintro ⟨_, hz1⟩ ⟨_, hz2⟩
    obtain ⟨⟨dr1, dc1⟩, hq1, rfl⟩ := Finset.mem_image.mp hz1
    obtain ⟨⟨dr2, dc2⟩, hq2, rfl⟩ := Finset.mem_image.mp hz2
    obtain ⟨hdr1, hdc1⟩ := Finset.mem_product.mp hq1
    obtain ⟨hdr2, hdc2⟩ := Finset.mem_product.mp hq2
    rw [Finset.mem_range] at hdr1 hdc1 hdr2 hdc2
    exact (hto0 dr1 hdr1 dc1 hdc1).trans (hto0 dr2 hdr2 dc2 hdc2).symm
  -- Build branch sets `Br i x` and models `Mi i` for each `i : Fin t`!
  let Br (i : Fin t) (x : ℕ) : Finset ℕ :=
    (cells i x).biUnion fun z => (M.branch.getD z []).toFinset
  have hBr_edge : ∀ (i : Fin t) (j : Fin (grid t t).m),
      ∃ idx : Fin J.m, ∃ a ∈ Br i ((grid t t).edge j).1, ∃ b ∈ Br i ((grid t t).edge j).2,
        Joins (J.edge idx) a b := by
    intro i j
    have he := List.getElem_mem j.2
    have hlt := grid_isValid t t _ he
    simp only [grid, List.mem_append, List.mem_flatMap, List.mem_map, List.mem_range] at he
    have hex_adj : ∃ z1 ∈ cells i ((grid t t).edge j).1, ∃ z2 ∈ cells i ((grid t t).edge j).2,
        (grid p p).adj.Adj z1 z2 := by
      rcases he with ⟨r, hr, c, hc, hEq⟩ | ⟨r, hr, c, hc, hEq⟩
      · have he1 : ((grid t t).edge j).1 = r * t + c := congrArg Prod.fst hEq.symm
        have he2 : ((grid t t).edge j).2 = r * t + (c + 1) := congrArg Prod.snd hEq.symm
        have h1 : ((grid t t).edge j).1 / t = r ∧ ((grid t t).edge j).1 % t = c := by
          rw [he1, Nat.mul_comm]
          exact ⟨by rw [Nat.mul_add_div (by wr_omega), Nat.div_eq_of_lt (by wr_omega), Nat.add_zero],
                 by rw [Nat.mul_add_mod, Nat.mod_eq_of_lt (by wr_omega)]⟩
        have h2 : ((grid t t).edge j).2 / t = r ∧ ((grid t t).edge j).2 % t = c + 1 := by
          rw [he2, Nat.mul_comm]
          exact ⟨by rw [Nat.mul_add_div (by wr_omega), Nat.div_eq_of_lt (by wr_omega), Nat.add_zero],
                 by rw [Nat.mul_add_mod, Nat.mod_eq_of_lt (by wr_omega)]⟩
        refine ⟨gridVertex p (i.1 * (t * L) + r * L + 0) (i.1 * (t * L) + c * L + (L - 1)),
          Finset.mem_image.mpr ⟨(0, L - 1), Finset.mem_product.mpr ⟨Finset.mem_range.mpr hL_pos,
            Finset.mem_range.mpr (by wr_omega)⟩, by rw [h1.1, h1.2]⟩,
          gridVertex p (i.1 * (t * L) + r * L + 0) (i.1 * (t * L) + (c + 1) * L + 0),
          Finset.mem_image.mpr ⟨(0, 0), Finset.mem_product.mpr ⟨Finset.mem_range.mpr hL_pos,
            Finset.mem_range.mpr hL_pos⟩, by rw [h2.1, h2.2]⟩, ?_⟩
        have hcol_eq : i.1 * (t * L) + c * L + (L - 1) + 1 = i.1 * (t * L) + (c + 1) * L + 0 := by
          have : (c + 1) * L = c * L + L := Nat.succ_mul c L; wr_omega
        have hr_lt : i.1 * (t * L) + r * L + 0 < p := block_coord_lt i.2 hr hL_pos
        have hc_lt : i.1 * (t * L) + c * L + (L - 1) + 1 < p := by
          rw [hcol_eq]; exact block_coord_lt i.2 (by wr_omega) hL_pos
        rw [← hcol_eq]; exact grid_adj_horiz hr_lt hc_lt
      · have he1 : ((grid t t).edge j).1 = r * t + c := congrArg Prod.fst hEq.symm
        have he2 : ((grid t t).edge j).2 = (r + 1) * t + c := congrArg Prod.snd hEq.symm
        have h1 : ((grid t t).edge j).1 / t = r ∧ ((grid t t).edge j).1 % t = c := by
          rw [he1, Nat.mul_comm]
          exact ⟨by rw [Nat.mul_add_div (by wr_omega), Nat.div_eq_of_lt (by wr_omega), Nat.add_zero],
                 by rw [Nat.mul_add_mod, Nat.mod_eq_of_lt (by wr_omega)]⟩
        have h2 : ((grid t t).edge j).2 / t = r + 1 ∧ ((grid t t).edge j).2 % t = c := by
          rw [he2, Nat.mul_comm]
          exact ⟨by rw [Nat.mul_add_div (by wr_omega), Nat.div_eq_of_lt (by wr_omega), Nat.add_zero],
                 by rw [Nat.mul_add_mod, Nat.mod_eq_of_lt (by wr_omega)]⟩
        refine ⟨gridVertex p (i.1 * (t * L) + r * L + (L - 1)) (i.1 * (t * L) + c * L + 0),
          Finset.mem_image.mpr ⟨(L - 1, 0), Finset.mem_product.mpr ⟨Finset.mem_range.mpr (by wr_omega),
            Finset.mem_range.mpr hL_pos⟩, by rw [h1.1, h1.2]⟩,
          gridVertex p (i.1 * (t * L) + (r + 1) * L + 0) (i.1 * (t * L) + c * L + 0),
          Finset.mem_image.mpr ⟨(0, 0), Finset.mem_product.mpr ⟨Finset.mem_range.mpr hL_pos,
            Finset.mem_range.mpr hL_pos⟩, by rw [h2.1, h2.2]⟩, ?_⟩
        have hrow_eq : i.1 * (t * L) + r * L + (L - 1) + 1 = i.1 * (t * L) + (r + 1) * L + 0 := by
          have : (r + 1) * L = r * L + L := Nat.succ_mul r L; wr_omega
        have hr_lt : i.1 * (t * L) + r * L + (L - 1) + 1 < p := by
          rw [hrow_eq]; exact block_coord_lt i.2 (by wr_omega) hL_pos
        have hc_lt : i.1 * (t * L) + c * L + 0 < p := block_coord_lt i.2 hc hL_pos
        rw [← hrow_eq]; exact grid_adj_vert hr_lt hc_lt
    obtain ⟨z1, hz1, z2, hz2, hadj⟩ := hex_adj
    obtain ⟨a, ha, b, hb, hJab⟩ := hcell_join z1 z2 hadj
    obtain ⟨_, eJ, heJ, hjJ⟩ := hJab
    obtain ⟨idx, hidx, hget⟩ := List.mem_iff_getElem.mp heJ
    exact ⟨⟨idx, hidx⟩, a, Finset.mem_biUnion.mpr ⟨z1, hz1, List.mem_toFinset.mpr ha⟩,
      b, Finset.mem_biUnion.mpr ⟨z2, hz2, List.mem_toFinset.mpr hb⟩,
      by change Joins J.edges[idx] a b; rw [hget]; exact hjJ⟩
  choose fIdx fa hfa fb hfb hfj using hBr_edge
  let Mi (i : Fin t) : MinorModel :=
    { branch := (List.range (t * t)).map fun x => (Br i x).toList
      edge := (List.finRange (grid t t).m).map fun j => (fIdx i j).1 }
  have hMi_bset : ∀ (i : Fin t) (x : ℕ), x < t * t → (Mi i).branchSet x = (Br i x : Set ℕ) := by
    intro i x hx
    ext v; change v ∈ (Mi i).branch.getD x [] ↔ v ∈ Br i x
    rw [List.getD_eq_getElem _ _ (by simp [Mi, hx])]; simp [Mi]
  have hMi_finset : ∀ (i : Fin t) (x : ℕ), x < t * t → ((Mi i).branch.getD x []).toFinset = Br i x := by
    intro i x hx
    ext v
    rw [List.mem_toFinset]
    change v ∈ (Mi i).branchSet x ↔ v ∈ Br i x
    rw [hMi_bset i x hx]
    rfl
  have hBr_disj : ∀ (i₁ i₂ : Fin t) (x₁ x₂ : ℕ), x₁ < t * t → x₂ < t * t →
      (i₁ ≠ i₂ ∨ x₁ ≠ x₂) → Disjoint (Br i₁ x₁) (Br i₂ x₂) := by
    intro i₁ i₂ x₁ x₂ hx₁ hx₂ hne
    rw [Finset.disjoint_left]
    intro v hv1 hv2
    obtain ⟨z1, hz1, hvz1⟩ := Finset.mem_biUnion.mp hv1
    obtain ⟨z2, hz2, hvz2⟩ := Finset.mem_biUnion.mp hv2
    have hz_ne : z1 ≠ z2 := fun h =>
      Finset.disjoint_left.mp (hcells_disj i₁ i₂ x₁ x₂ hx₁ hx₂ hne) hz1 (h ▸ hz2)
    exact Set.disjoint_left.mp
      (hM.2.2.2.2.1 z1 (hcells_lt i₁ x₁ hx₁ z1 hz1) z2 (hcells_lt i₂ x₂ hx₂ z2 hz2) hz_ne)
      (List.mem_toFinset.mp hvz1) (List.mem_toFinset.mp hvz2)
  refine ⟨hu_lt, Mi, ?_, ?_, ?_, ?_, ?_⟩
  · intro i
    refine ⟨by simp [Mi, grid], by simp [Mi], ?_, ?_, ?_, ?_⟩
    · intro x hx v hv
      rw [hMi_bset i x hx] at hv
      obtain ⟨z, hz, hvz⟩ := Finset.mem_biUnion.mp hv
      exact hM.2.2.1 z (hcells_lt i x hx z hz) v (List.mem_toFinset.mp hvz)
    · intro x hx
      rw [hMi_bset i x hx]
      exact hbiUnion_conn (cells i x) (hcells_lt i x hx) (hcells_conn i x hx)
    · intro x hx y hy hxy
      rw [hMi_bset i x hx, hMi_bset i y hy, Finset.disjoint_coe]
      exact hBr_disj i i x y hx hy (Or.inr hxy)
    · intro j
      have hlt : ((grid t t).edge j).1 < t * t ∧ ((grid t t).edge j).2 < t * t :=
        grid_isValid t t ((grid t t).edge j) (List.getElem_mem j.2)
      have hget : (Mi i).edge.getD j.1 0 = (fIdx i j).1 := by
        dsimp only [Mi]
        rw [List.getD_eq_getElem _ _ (by simp [j.2]), List.getElem_map, List.getElem_finRange]
        rfl
      refine ⟨hget.symm ▸ (fIdx i j).2, fa i j, by rw [hMi_bset i _ hlt.1]; exact hfa i j,
        fb i j, by rw [hMi_bset i _ hlt.2]; exact hfb i j, ?_⟩
      have hfin : (⟨(Mi i).edge.getD j.1 0, hget.symm ▸ (fIdx i j).2⟩ : Fin J.m) = fIdx i j :=
        Fin.ext hget
      rw [hfin]; exact hfj i j
  · intro i x hx hu_mem
    rw [hMi_bset i x hx] at hu_mem
    obtain ⟨z, hz, huz⟩ := Finset.mem_biUnion.mp hu_mem
    exact hM_notu z (hcells_lt i x hx z hz) (List.mem_toFinset.mp huz)
  · intro i₁ i₂ hne x₁ hx₁ x₂ hx₂
    rw [hMi_bset i₁ x₁ hx₁, hMi_bset i₂ x₂ hx₂, Finset.disjoint_coe]
    exact hBr_disj i₁ i₂ x₁ x₂ hx₁ hx₂ (Or.inl hne)
  · -- Each `Br i x` contains `m` disjoint connected rows of length `L > e`, each hitting `B`!
    intro i x hx
    rw [hMi_finset i x hx]
    let r0 := i.1 * (t * L) + (x / t) * L
    let c0 := i.1 * (t * L) + (x % t) * L
    have hr0_lt : ∀ dr < L, r0 + dr < p := fun dr hdr =>
      block_coord_lt i.2 (Nat.div_lt_of_lt_mul hx) hdr
    have hc0_lt : ∀ dc < L, c0 + dc < p := fun dc hdc =>
      block_coord_lt i.2 (Nat.mod_lt x (by wr_omega)) hdc
    let rowCells (dr : Fin m) : Finset ℕ :=
      (Finset.range L).image fun dc => gridVertex p (r0 + dr.1) (c0 + dc)
    let rowVerts (dr : Fin m) : Finset ℕ :=
      (rowCells dr).biUnion fun z => (M.branch.getD z []).toFinset
    have hrow_hit_B : ∀ dr : Fin m, ∃ b ∈ rowVerts dr, b ∈ B := by
      intro dr
      have hdrL : dr.1 < L := lt_of_lt_of_le dr.2 hmL
      have hrc_lt : ∀ z ∈ rowCells dr, z < p * p := fun z hz => by
        obtain ⟨dc, hdc, rfl⟩ := Finset.mem_image.mp hz
        exact gridVertex_lt (hr0_lt dr.1 hdrL) (hc0_lt dc (Finset.mem_range.mp hdc))
      have hrc_conn : ((grid p p).adj.induce (rowCells dr : Set ℕ)).Connected := by
        have hmem : ∀ dc < L, gridVertex p (r0 + dr.1) (c0 + dc) ∈ rowCells dr := fun dc hdc =>
          Finset.mem_image.mpr ⟨dc, Finset.mem_range.mpr hdc, rfl⟩
        refine { nonempty := ⟨⟨gridVertex p (r0 + dr.1) (c0 + 0), hmem 0 hL_pos⟩⟩, preconnected := ?_ }
        have hto0 : ∀ dc (hdc : dc < L),
            ((grid p p).adj.induce (rowCells dr : Set ℕ)).Reachable
              ⟨gridVertex p (r0 + dr.1) (c0 + dc), hmem dc hdc⟩
              ⟨gridVertex p (r0 + dr.1) (c0 + 0), hmem 0 hL_pos⟩ := by
          intro dc
          induction dc with
          | zero => intro _; exact .refl _
          | succ dc ih =>
            intro hdc
            have hadj : (grid p p).adj.Adj (gridVertex p (r0 + dr.1) (c0 + dc))
                (gridVertex p (r0 + dr.1) (c0 + (dc + 1))) := by
              have h1 := grid_adj_horiz (r := p) (c := p) (i := r0 + dr.1) (j := c0 + dc)
                (hr0_lt dr.1 hdrL) (by have := hc0_lt (dc + 1) hdc; wr_omega)
              simpa [Nat.add_assoc] using h1
            have hstep : ((grid p p).adj.induce (rowCells dr : Set ℕ)).Adj
                ⟨gridVertex p (r0 + dr.1) (c0 + (dc + 1)), hmem (dc + 1) hdc⟩
                ⟨gridVertex p (r0 + dr.1) (c0 + dc), hmem dc (by wr_omega)⟩ := hadj.symm
            exact (SimpleGraph.Adj.reachable hstep).trans (ih (by wr_omega))
        rintro ⟨_, h1⟩ ⟨_, h2⟩
        obtain ⟨dc1, hdc1, rfl⟩ := Finset.mem_image.mp h1
        obtain ⟨dc2, hdc2, rfl⟩ := Finset.mem_image.mp h2
        exact (hto0 dc1 (Finset.mem_range.mp hdc1)).trans (hto0 dc2 (Finset.mem_range.mp hdc2)).symm
      have hrv_conn : J.IsConnectedSet (rowVerts dr : Set ℕ) :=
        hbiUnion_conn (rowCells dr) hrc_lt hrc_conn
      have hrv_card : L ≤ (rowVerts dr).card := by
        have hpick : ∀ dc : Fin L, ∃ v ∈ rowVerts dr, v ∈ M.branchSet (gridVertex p (r0 + dr.1) (c0 + dc.1)) := by
          intro dc
          have hz : gridVertex p (r0 + dr.1) (c0 + dc.1) ∈ rowCells dr :=
            Finset.mem_image.mpr ⟨dc.1, Finset.mem_range.mpr dc.2, rfl⟩
          obtain ⟨⟨v, hv⟩⟩ := (hM.2.2.2.1 _ (hrc_lt _ hz)).nonempty
          exact ⟨v, Finset.mem_biUnion.mpr ⟨_, hz, List.mem_toFinset.mpr hv⟩, hv⟩
        choose fv hfvR hfvM using hpick
        have hinj : Function.Injective (fun dc : Fin L => (⟨fv dc, hfvR dc⟩ : rowVerts dr)) := by
          intro d1 d2 hEq
          by_contra hne
          have hz_ne : gridVertex p (r0 + dr.1) (c0 + d1.1) ≠ gridVertex p (r0 + dr.1) (c0 + d2.1) := fun h => by
            have := (gridVertex_inj (hc0_lt d1.1 d1.2) (hc0_lt d2.1 d2.2) h).2
            exact hne (Fin.ext (by wr_omega))
          have hfv_eq : fv d1 = fv d2 := congrArg Subtype.val hEq
          exact Set.disjoint_left.mp
            (hM.2.2.2.2.1 _ (gridVertex_lt (hr0_lt dr.1 hdrL) (hc0_lt d1.1 d1.2))
              _ (gridVertex_lt (hr0_lt dr.1 hdrL) (hc0_lt d2.1 d2.2)) hz_ne)
            (hfvM d1) (hfv_eq ▸ hfvM d2)
        have := Fintype.card_le_of_injective _ hinj
        simpa using this
      by_contra hnoB
      push Not at hnoB
      have hsub : rowVerts dr ⊆ Finset.range J.n \ B := by
        intro v hv
        obtain ⟨z, hz, hvz⟩ := Finset.mem_biUnion.mp hv
        exact Finset.mem_sdiff.mpr ⟨Finset.mem_range.mpr (hM.2.2.1 z (hrc_lt z hz) v (List.mem_toFinset.mp hvz)), hnoB v hv⟩
      have hle := hcomp (rowVerts dr) hsub hrv_conn
      wr_omega
    choose fb hfbR hfbB using hrow_hit_B
    have hfb_in : ∀ dr : Fin m, fb dr ∈ B ∩ Br i x := by
      intro dr
      refine Finset.mem_inter.mpr ⟨hfbB dr, ?_⟩
      obtain ⟨z, hz, hvz⟩ := Finset.mem_biUnion.mp (hfbR dr)
      obtain ⟨dc, hdc, rfl⟩ := Finset.mem_image.mp hz
      exact Finset.mem_biUnion.mpr ⟨_, Finset.mem_image.mpr ⟨(dr.1, dc),
        Finset.mem_product.mpr ⟨Finset.mem_range.mpr (lt_of_lt_of_le dr.2 hmL), hdc⟩, rfl⟩, hvz⟩
    have hinj : Function.Injective (fun dr : Fin m => (⟨fb dr, hfb_in dr⟩ : (B ∩ Br i x : Finset ℕ))) := by
      intro dr1 dr2 hEq
      by_contra hne
      obtain ⟨z1, hz1, hv1⟩ := Finset.mem_biUnion.mp (hfbR dr1)
      obtain ⟨z2, hz2, hv2⟩ := Finset.mem_biUnion.mp (hfbR dr2)
      obtain ⟨dc1, hdc1, rfl⟩ := Finset.mem_image.mp hz1
      obtain ⟨dc2, hdc2, rfl⟩ := Finset.mem_image.mp hz2
      have hz_ne : gridVertex p (r0 + dr1.1) (c0 + dc1) ≠ gridVertex p (r0 + dr2.1) (c0 + dc2) := fun h => by
        have := (gridVertex_inj (hc0_lt dc1 (Finset.mem_range.mp hdc1))
          (hc0_lt dc2 (Finset.mem_range.mp hdc2)) h).1
        exact hne (Fin.ext (by wr_omega))
      have hfb_eq : fb dr1 = fb dr2 := congrArg Subtype.val hEq
      exact Set.disjoint_left.mp
        (hM.2.2.2.2.1 _ (gridVertex_lt (hr0_lt dr1.1 (lt_of_lt_of_le dr1.2 hmL)) (hc0_lt dc1 (Finset.mem_range.mp hdc1)))
          _ (gridVertex_lt (hr0_lt dr2.1 (lt_of_lt_of_le dr2.2 hmL)) (hc0_lt dc2 (Finset.mem_range.mp hdc2))) hz_ne)
        (List.mem_toFinset.mp hv1) (hfb_eq ▸ List.mem_toFinset.mp hv2)
    have hcard := Fintype.card_le_of_injective _ hinj
    simpa using hcard
  · intro i x hx
    let z0 := gridVertex p (i.1 * (t * L) + (x / t) * L + 0) (i.1 * (t * L) + (x % t) * L + 0)
    have hz0 : z0 ∈ cells i x := Finset.mem_image.mpr ⟨(0, 0),
      Finset.mem_product.mpr ⟨Finset.mem_range.mpr hL_pos, Finset.mem_range.mpr hL_pos⟩, rfl⟩
    obtain ⟨v, hv, hadj⟩ := hM_adj z0 (hcells_lt i x hx z0 hz0)
    exact ⟨v, by rw [hMi_bset i x hx]; exact Finset.mem_biUnion.mpr ⟨z0, hz0, List.mem_toFinset.mpr hv⟩, hadj⟩

/-! ## Section 4: Minimal clique prefix (`first_clique_prefix_excludes_succ`) -/

/-- **The rows-or-clique step of Lemma 14.1, Part 4 (Minimal clique prefix excludes `K_{h+1}`)**
(Section 14, unconditional): If `k ≤ G.n` is minimal such that
`G_k = inducedSubgraph G (Finset.range k)` contains a `K_h`-minor, then `G_k` excludes `K_{h+1}` as
a minor. -/
public theorem first_clique_prefix_excludes_succ {G : Graph} {h k : ℕ}
    (hG : G.IsValid) (hk : k ≤ G.n)
    (hmin_k : (completeGraph h).HasMinor (inducedSubgraph G (Finset.range k)))
    (hleast : ∀ k' < k, ¬ (completeGraph h).HasMinor (inducedSubgraph G (Finset.range k'))) :
    ¬ (completeGraph (h + 1)).HasMinor (inducedSubgraph G (Finset.range k)) := by
  classical
  rintro ⟨M, hM⟩
  -- For `k = 0`, `G_0` has 0 vertices, impossible for `K_{h+1}` (`h + 1 ≥ 1`).
  cases k with
  | zero =>
    have h0n : (inducedSubgraph G (Finset.range 0)).n = 0 := by
      have hcard : (inducedOrigV G (Finset.range 0)).length = 0 := by
        by_contra hne
        have hlt : 0 < (inducedSubgraph G (Finset.range 0)).n := Nat.pos_of_ne_zero hne
        have := (inducedOrigV_getD_mem hlt).2
        simp at this
      exact hcard
    obtain ⟨⟨v, hv⟩⟩ := (hM.2.2.2.1 0 (by simp [completeGraph])).nonempty
    have := hM.2.2.1 0 (by simp [completeGraph]) v hv
    wr_omega
  | succ k' =>
    -- Identify the vertex `lastV` in `G_{k'+1}` corresponding to original vertex `k' < G.n`.
    have hk'_lt : k' < G.n := by wr_omega
    let lastV := inducedNewId (Finset.range (k' + 1)) k'
    -- Pick a branch index `drop : Fin (h + 1)` to omit: the unique branch containing `lastV`
    -- if one exists, otherwise `h`.
    let drop : Fin (h + 1) :=
      if hex : ∃ x : Fin (h + 1), lastV ∈ M.branchSet x.1 then hex.choose else ⟨h, Nat.lt_succ_self h⟩
    have hdrop_avoid : ∀ x : Fin (h + 1), x ≠ drop → lastV ∉ M.branchSet x.1 := by
      intro x hx hmem
      dsimp only [drop] at hx
      split_ifs at hx with hex
      · exact Set.disjoint_left.mp
          (hM.2.2.2.2.1 x.1 x.2 hex.choose.1 hex.choose.2 (Fin.val_ne_of_ne hx))
          hmem hex.choose_spec
      · exact hex ⟨x, hmem⟩
    -- Map `i : Fin h` to `idx i : Fin (h + 1)` skipping `drop`.
    let idx : Fin h → Fin (h + 1) := fun i =>
      if hlt : i.1 < drop.1 then ⟨i.1, Nat.lt_succ_of_lt i.2⟩ else ⟨i.1 + 1, Nat.succ_lt_succ i.2⟩
    have hidx_ne_drop : ∀ i, idx i ≠ drop := fun i hEq => by
      dsimp only [idx] at hEq
      split_ifs at hEq with hlt
      · have hval := congrArg Fin.val hEq; dsimp only at hval; wr_omega
      · have hval := congrArg Fin.val hEq; dsimp only at hval; wr_omega
    have hidx_inj : Function.Injective idx := fun i j hEq => by
      dsimp only [idx] at hEq
      split_ifs at hEq with hi hj hj
      · have hval := congrArg Fin.val hEq; dsimp only at hval; exact Fin.ext hval
      · have hval := congrArg Fin.val hEq; dsimp only at hval; wr_omega
      · have hval := congrArg Fin.val hEq; dsimp only at hval; wr_omega
      · have hval := congrArg Fin.val hEq; dsimp only at hval; exact Fin.ext (by wr_omega)
    -- Map every vertex `v < G_{k'+1}.n` with `v ≠ lastV` to `G_{k'}` via
    -- `ψ v := inducedNewId (Finset.range k') (inducedOrigV G (Finset.range (k'+1))).getD v 0`.
    let G1 := inducedSubgraph G (Finset.range (k' + 1))
    let G0 := inducedSubgraph G (Finset.range k')
    let orig1 (v : ℕ) : ℕ := (inducedOrigV G (Finset.range (k' + 1))).getD v 0
    let ψ (v : ℕ) : ℕ := inducedNewId (Finset.range k') (orig1 v)
    have horig_mem_k' : ∀ v (hv : v < G1.n), v ≠ lastV → orig1 v < G.n ∧ orig1 v ∈ Finset.range k' := by
      intro v hv hne
      obtain ⟨hG_lt, hmem⟩ := inducedOrigV_getD_mem hv
      refine ⟨hG_lt, Finset.mem_range.mpr ?_⟩
      have hlt1 : orig1 v < k' + 1 := Finset.mem_range.mp hmem
      have hne_orig : orig1 v ≠ k' := fun h => by
        have h2 := inducedNewId_origV_getD hv
        dsimp only [orig1] at h
        rw [h] at h2
        exact hne h2.symm
      wr_omega
    have hψ_lt : ∀ v < G1.n, v ≠ lastV → ψ v < G0.n := fun v hv hne =>
      inducedNewId_lt (horig_mem_k' v hv hne).1 (horig_mem_k' v hv hne).2
    have hψ_inj : ∀ u v, u < G1.n → v < G1.n → u ≠ lastV → v ≠ lastV → ψ u = ψ v → u = v := by
      intro u v hu hv hnu hnv hEq
      obtain ⟨huG, hu0⟩ := horig_mem_k' u hu hnu
      obtain ⟨hvG, hv0⟩ := horig_mem_k' v hv hnv
      have horig : orig1 u = orig1 v := by
        have h1 := inducedOrigV_getD_newId huG hu0
        have h2 := inducedOrigV_getD_newId hvG hv0
        change (inducedOrigV G (Finset.range k')).getD (ψ u) 0 = orig1 u at h1
        change (inducedOrigV G (Finset.range k')).getD (ψ v) 0 = orig1 v at h2
        rw [← h1, ← h2, hEq]
      dsimp only [orig1] at horig
      rw [← inducedNewId_origV_getD hu, ← inducedNewId_origV_getD hv, horig]
    have hψ_adj : ∀ u v, u < G1.n → v < G1.n → u ≠ lastV → v ≠ lastV →
        G1.adj.Adj u v → G0.adj.Adj (ψ u) (ψ v) := by
      intro u v hu hv hnu hnv hadj
      obtain ⟨huG, hu0⟩ := horig_mem_k' u hu hnu
      obtain ⟨hvG, hv0⟩ := horig_mem_k' v hv hnv
      exact (inducedSubgraph_adj_newId_iff hG huG hvG hu0 hv0).mpr
        ((inducedSubgraph_adj_iff hG hu hv).mp hadj)
    -- Build `K_h`-minor model in `G0`, contradicting `hleast k' (Nat.lt_succ_self k')`!
    have hex_e : ∀ j : Fin (completeGraph h).m, ∃ e0 : Fin G0.m,
        ∃ a ∈ M.branchSet (idx ⟨((completeGraph h).edge j).1, (completeGraph_isValid h _ (List.getElem_mem j.2)).1⟩).1,
        ∃ b ∈ M.branchSet (idx ⟨((completeGraph h).edge j).2, (completeGraph_isValid h _ (List.getElem_mem j.2)).2⟩).1,
          Joins (G0.edge e0) (ψ a) (ψ b) := by
      intro j
      have hlt := completeGraph_isValid h _ (List.getElem_mem j.2)
      let u1 := idx ⟨((completeGraph h).edge j).1, hlt.1⟩
      let u2 := idx ⟨((completeGraph h).edge j).2, hlt.2⟩
      have hne_u : u1 ≠ u2 := fun hEq =>
        (completeGraph_isSimple h).2.1 _ (List.getElem_mem j.2) (congrArg Fin.val (hidx_inj hEq))
      have he_mem : (min u1.1 u2.1, max u1.1 u2.1) ∈ (completeGraph (h + 1)).edges :=
        mem_completeGraph_edges_iff.mpr ⟨by wr_omega, by wr_omega⟩
      obtain ⟨j1, hj1, hEq1⟩ := List.mem_iff_getElem.mp he_mem
      obtain ⟨hm1, a, ha, b, hb, hj1'⟩ := hM.2.2.2.2.2 ⟨j1, hj1⟩
      change a ∈ M.branchSet ((completeGraph (h + 1)).edges[j1]'hj1).1 at ha
      change b ∈ M.branchSet ((completeGraph (h + 1)).edges[j1]'hj1).2 at hb
      rw [hEq1] at ha hb
      have hab : a ≠ b := fun h =>
        Set.disjoint_left.mp (hM.2.2.2.2.1 _ (by simp [completeGraph]; wr_omega)
          _ (by simp [completeGraph]; wr_omega) (by wr_omega)) ha (h ▸ hb)
      have hG1_ab : G1.adj.Adj a b := ⟨hab, G1.edge ⟨M.edge.getD j1 0, hm1⟩, List.getElem_mem hm1, hj1'⟩
      rcases le_or_gt u1.1 u2.1 with hle | hgt
      · have hm_eq : min u1.1 u2.1 = u1.1 ∧ max u1.1 u2.1 = u2.1 := ⟨Nat.min_eq_left hle, Nat.max_eq_right hle⟩
        rw [hm_eq.1] at ha; rw [hm_eq.2] at hb
        have hG0_ab := hψ_adj a b
          (hM.2.2.1 u1.1 u1.2 a ha)
          (hM.2.2.1 u2.1 u2.2 b hb)
          (fun h => hdrop_avoid u1 (hidx_ne_drop _) (h ▸ ha))
          (fun h => hdrop_avoid u2 (hidx_ne_drop _) (h ▸ hb)) hG1_ab
        obtain ⟨_, e0, he0, hj0⟩ := hG0_ab
        obtain ⟨eIdx, heIdx, hget⟩ := List.mem_iff_getElem.mp he0
        exact ⟨⟨eIdx, heIdx⟩, a, ha, b, hb, by change Joins G0.edges[eIdx] _ _; rw [hget]; exact hj0⟩
      · have hm_eq : min u1.1 u2.1 = u2.1 ∧ max u1.1 u2.1 = u1.1 :=
          ⟨Nat.min_eq_right (le_of_lt hgt), Nat.max_eq_left (le_of_lt hgt)⟩
        rw [hm_eq.1] at ha; rw [hm_eq.2] at hb
        have hG0_ba := hψ_adj b a
          (hM.2.2.1 u1.1 u1.2 b hb)
          (hM.2.2.1 u2.1 u2.2 a ha)
          (fun h => hdrop_avoid u1 (hidx_ne_drop _) (h ▸ hb))
          (fun h => hdrop_avoid u2 (hidx_ne_drop _) (h ▸ ha)) hG1_ab.symm
        obtain ⟨_, e0, he0, hj0⟩ := hG0_ba
        obtain ⟨eIdx, heIdx, hget⟩ := List.mem_iff_getElem.mp he0
        exact ⟨⟨eIdx, heIdx⟩, b, hb, a, ha, by change Joins G0.edges[eIdx] _ _; rw [hget]; exact hj0⟩
    choose fIdx fa hfa fb hfb hfj using hex_e
    let M0 : MinorModel :=
      { branch := (List.finRange h).map fun i => (M.branch.getD (idx i).1 []).map ψ
        edge := (List.finRange (completeGraph h).m).map fun j => (fIdx j).1 }
    have hM0_bset : ∀ (i : ℕ) (hi : i < h), M0.branchSet i = ψ '' M.branchSet (idx ⟨i, hi⟩).1 := by
      intro i hi
      ext v; change v ∈ M0.branch.getD i [] ↔ _
      rw [List.getD_eq_getElem _ _ (by simp [M0, hi]), List.getElem_map, List.getElem_finRange]
      simp [MinorModel.branchSet]
    apply hleast k' (Nat.lt_succ_self k')
    refine ⟨M0, by simp [M0, completeGraph], by simp [M0], ?_, ?_, ?_, ?_⟩
    · intro x hx v hv
      rw [hM0_bset x hx] at hv
      obtain ⟨w, hw, rfl⟩ := hv
      exact hψ_lt w (hM.2.2.1 _ (idx ⟨x, hx⟩).2 w hw)
        (fun h => hdrop_avoid _ (hidx_ne_drop _) (h ▸ hw))
    · intro x hx
      rw [hM0_bset x hx]
      have hconn1 := hM.2.2.2.1 (idx ⟨x, hx⟩).1 (idx ⟨x, hx⟩).2
      obtain ⟨⟨w₀, hw₀⟩⟩ := hconn1.nonempty
      refine { nonempty := ⟨⟨ψ w₀, w₀, hw₀, rfl⟩⟩, preconnected := ?_ }
      rintro ⟨_, a, ha, rfl⟩ ⟨_, b, hb, rfl⟩
      obtain ⟨w⟩ := hconn1.preconnected ⟨a, ha⟩ ⟨b, hb⟩
      let emb : (G1.adj.induce (M.branchSet (idx ⟨x, hx⟩).1)) →g
          (G0.adj.induce (ψ '' M.branchSet (idx ⟨x, hx⟩).1)) :=
        ⟨fun z => ⟨ψ z.1, z.1, z.2, rfl⟩,
         fun {s t} hst => hψ_adj s.1 t.1
           (hM.2.2.1 _ (idx ⟨x, hx⟩).2 s.1 s.2)
           (hM.2.2.1 _ (idx ⟨x, hx⟩).2 t.1 t.2)
           (fun h => hdrop_avoid _ (hidx_ne_drop _) (h ▸ s.2))
           (fun h => hdrop_avoid _ (hidx_ne_drop _) (h ▸ t.2)) hst⟩
      exact ⟨w.map emb⟩
    · intro x hx y hy hxy
      rw [hM0_bset x hx, hM0_bset y hy, Set.disjoint_left]
      rintro _ ⟨a, ha, rfl⟩ ⟨b, hb, hba⟩
      have hab := hψ_inj b a
        (hM.2.2.1 _ (idx ⟨y, hy⟩).2 b hb)
        (hM.2.2.1 _ (idx ⟨x, hx⟩).2 a ha)
        (fun h => hdrop_avoid _ (hidx_ne_drop _) (h ▸ hb))
        (fun h => hdrop_avoid _ (hidx_ne_drop _) (h ▸ ha)) hba
      have hne_idx : (idx ⟨x, hx⟩).1 ≠ (idx ⟨y, hy⟩).1 := fun h =>
        hxy (congrArg Fin.val (hidx_inj (Fin.ext h)))
      exact Set.disjoint_left.mp
        (hM.2.2.2.2.1 _ (idx ⟨x, hx⟩).2 _ (idx ⟨y, hy⟩).2 hne_idx) ha (hab ▸ hb)
    · intro j
      have hlt : ((completeGraph h).edge j).1 < h ∧ ((completeGraph h).edge j).2 < h :=
        completeGraph_isValid h _ (List.getElem_mem j.2)
      have hget : M0.edge.getD j.1 0 = (fIdx j).1 := by
        dsimp only [M0]
        rw [List.getD_eq_getElem _ _ (by simp [j.2]), List.getElem_map, List.getElem_finRange]
        rfl
      refine ⟨hget.symm ▸ (fIdx j).2, ψ (fa j), by rw [hM0_bset _ hlt.1]; exact ⟨fa j, hfa j, rfl⟩,
        ψ (fb j), by rw [hM0_bset _ hlt.2]; exact ⟨fb j, hfb j, rfl⟩, ?_⟩
      have hfin : (⟨M0.edge.getD j.1 0, hget.symm ▸ (fIdx j).2⟩ : Fin G0.m) = fIdx j := Fin.ext hget
      rw [hfin]; exact hfj j

end

end MinorDecomp
