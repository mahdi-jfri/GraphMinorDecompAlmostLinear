module

public import MinorDecomp.Folio.Exchange
public import MinorDecomp.Folio.GenericFolio
public import MinorDecomp.Folio.GenericFolioSpec
public import MinorDecomp.Folio.RowsOrCliqueDefs
public import MinorDecomp.Society.LinkedBag
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pigeonhole
import MinorDecomp.Wram.FastArithHook

/-!
# Clique branch grouping and well-linkedness for Lemma 14.1 (Section 14)

This file formalizes the clique-branch analysis in the proof of **Lemma 14.1 (`RootedMinor`)**
(Section 14) of M. Hajiaghayi and M. JafariRaviz, *Graph Minor Decomposition
in Almost-Linear Time* (version of November 27, 2026):

1. **`a = 0` base case (`isWellLinkedClique_empty`)**: when `X = ∅`, every `K_h`-model in `G` is
   vacuously well-linked to `∅`, so for `h = max 2 d` (`≥ 3 · 0 + d`), `[KPS, Lemma 8.1]` gives
   `IsGenericFolio G ∅ d`.
2. **Every clique branch meets the context (`every_branch_meets_ctx_of_clique_gt_e`)**: in an
   assembly `J` of pieces `P_J i` of order at most `e` glued to a context `C`, every branch of any
   `K_h`-model with `h > e` must intersect `C.verts`.
3. **Grouping `a` branches at a time (`groupCliqueModel`, `groupCliqueModel_isModel`,
   `groupCliqueModel_inter_ctx_card`)**: grouping consecutive blocks of `a ≥ 1`
   branches of a `K_h`-model (`h ≥ a * g`) yields a `K_g`-model `M_grp` in `J`; if every original
   branch meets `U`, each grouped branch contains at least `a` distinct vertices of `U`.
4. **Transferring linkages by Lemma 14.2 (`hasDisjointPaths_transfer_of_terminalFolio`)**: if
   `S ⊆ C.verts` and `X ⊆ C.verts` and two assemblies `G, J` share `C` and have pieces with equal
   terminal folios, then `G.HasDisjointPaths S X k → J.HasDisjointPaths S X k`.
5. **Well-linkedness (`groupedClique_isWellLinked`)**: combining
   `IsLinkedBag G X U a` and Lemma 14.2, any `K_h`-model in `J` with
   `h ≥ max 2 (max (e + 1) (a * (3 * a + d)))` yields
   `IsWellLinkedClique J X (3 * a + d) (groupCliqueModel a (3 * a + d) M)`.
-/

@[expose] public section

namespace MinorDecomp

/-! ## Section 1: Base case `a = 0` (`X = ∅`) -/

/-- When `X = ∅`, every `K_h`-minor model in `G` is vacuously well-linked to `∅`. -/
theorem isWellLinkedClique_empty {G : Graph} {h : ℕ} {M : MinorModel}
    (hM : M.IsModel (completeGraph h) G) :
    IsWellLinkedClique G ∅ h M :=
  ⟨hM, fun _ _ _ _ _ hlt _ => by simp at hlt⟩

/-! ## Section 2: Every branch of a `K_h`-model with `h > e` meets the context `U` -/

/-- Helper: in an assembly `A : Assembly J C ports P`, if a vertex `x = A.emb k p` lies outside
`C.verts` and `J.adj.Adj x y`, then `y` lies in the image of `A.emb k` on `Finset.range (P k).graph.n`. -/
private lemma adj_of_private_mem_piece_image {ι : Type} {J : Graph} {C : Context}
    {ports : ι → Finset ℕ} {P : ∀ i : ι, Piece (ports i)}
    (A : Assembly J C ports P) {k : ι} {p : ℕ} (hp : p < (P k).graph.n)
    (hnot : A.emb k p ∉ C.verts) {y : ℕ} (hadj : J.adj.Adj (A.emb k p) y) :
    ∃ q < (P k).graph.n, A.emb k q = y := by
  rcases (A.adj_iff (A.emb k p) y).mp hadj with hc | ⟨i, u, hu, v, hv, _, hux, hvy⟩
  · exact absurd (C.adj_verts _ _ hc).1 hnot
  · by_cases hik : i = k
    · subst hik; exact ⟨v, hv, hvy⟩
    · exfalso
      have hu_not : A.emb i u ∉ C.verts := hux.symm ▸ hnot
      exact hu_not (A.private_disjoint i k hik u hu p hp hux)

/-- **Lemma 14.1:** in an assembly `J` of pieces of order at most `e` glued to
context `C`, if `e < h` and `M` is a `K_h`-model in `J`, then every branch of `M` intersects
`C.verts`. -/
theorem every_branch_meets_ctx_of_clique_gt_e {ι : Type} {J : Graph} {C : Context}
    {ports : ι → Finset ℕ} {P : ∀ i : ι, Piece (ports i)}
    (A : Assembly J C ports P) {e h : ℕ}
    (he : ∀ i, (P i).graph.n ≤ e) (hlth : e < h)
    {M : MinorModel} (hM : M.IsModel (completeGraph h) J) :
    ∀ u < h, ∃ v ∈ M.branchSet u, v ∈ C.verts := by
  intro u hu
  by_contra hmiss
  push Not at hmiss
  -- Pick a vertex `x₀ ∈ M.branchSet u`; since `x₀ ∉ C.verts`, it is private to some piece `k`.
  obtain ⟨⟨x₀, hx₀⟩⟩ := (hM.2.2.2.1 u hu).nonempty
  have hx₀_lt : x₀ < J.n := hM.2.2.1 u hu x₀ hx₀
  have hx₀_not : x₀ ∉ C.verts := hmiss x₀ hx₀
  rcases A.vert_cover x₀ hx₀_lt with hctx | ⟨k, p₀, hp₀, hp₀_eq⟩
  · exact hx₀_not hctx
  -- Every vertex `x ∈ M.branchSet u` lies in the image of `A.emb k` (walk along the connected
  -- branch `M.branchSet u` starting from `x₀`, staying outside `C.verts`).
  have hall_u : ∀ x ∈ M.branchSet u, ∃ p < (P k).graph.n, A.emb k p = x := by
    intro x hx
    obtain ⟨w⟩ := (hM.2.2.2.1 u hu).preconnected ⟨x₀, hx₀⟩ ⟨x, hx⟩
    suffices hwalk : ∀ (a b : M.branchSet u)
        (wp : (J.adj.induce (M.branchSet u)).Walk a b),
        (∃ p < (P k).graph.n, A.emb k p = a.1) →
        ∃ q < (P k).graph.n, A.emb k q = b.1 by
      exact hwalk ⟨x₀, hx₀⟩ ⟨x, hx⟩ w ⟨p₀, hp₀, hp₀_eq⟩
    intro a b wp
    induction wp with
    | nil => exact id
    | @cons a c b hac _ ih =>
      rintro ⟨pa, hpa, hpa_eq⟩
      have hnot_a : A.emb k pa ∉ C.verts := hpa_eq.symm ▸ hmiss a.1 a.2
      exact ih (adj_of_private_mem_piece_image A hpa hnot_a (hpa_eq.symm ▸ hac))
  -- For every branch `v < h`, exhibit a vertex `y_v ∈ M.branchSet v` in `A.emb k '' range (P k).n`.
  have hhit : ∀ v : Fin h, ∃ p : Fin (P k).graph.n, A.emb k p.1 ∈ M.branchSet v.1 := by
    intro v
    by_cases hvu : v.1 = u
    · rw [hvu]; exact ⟨⟨p₀, hp₀⟩, hp₀_eq.symm ▸ hx₀⟩
    · have hlt_edge : completeGraphEdgeIdx h (min v.1 u) (max v.1 u) < (completeGraph h).m :=
        completeGraphEdgeIdx_lt (h := h) (u := min v.1 u) (v := max v.1 u) (by wr_omega) (by wr_omega)
      have hedge_eq := completeGraph_edge_at_idx (h := h) (u := min v.1 u) (v := max v.1 u)
        (by wr_omega) (by wr_omega)
      obtain ⟨hjm, a, ha, b, hb, hjoin⟩ := hM.2.2.2.2.2 ⟨completeGraphEdgeIdx h (min v.1 u) (max v.1 u), hlt_edge⟩
      change a ∈ M.branchSet ((completeGraph h).edges[completeGraphEdgeIdx h (min v.1 u) (max v.1 u)]'hlt_edge).1 at ha
      change b ∈ M.branchSet ((completeGraph h).edges[completeGraphEdgeIdx h (min v.1 u) (max v.1 u)]'hlt_edge).2 at hb
      rw [hedge_eq] at ha hb
      have hne_ab : a ≠ b := by
        intro hab; subst hab
        by_cases hle : v.1 ≤ u
        · rw [min_eq_left hle, max_eq_right hle] at ha hb
          exact Set.disjoint_left.mp (hM.2.2.2.2.1 v.1 v.2 u hu hvu) ha hb
        · rw [min_eq_right (by wr_omega), max_eq_left (by wr_omega)] at ha hb
          exact Set.disjoint_left.mp (hM.2.2.2.2.1 u hu v.1 v.2 (Ne.symm hvu)) ha hb
      have hadj_ab : J.adj.Adj a b := ⟨hne_ab, J.edge ⟨M.edge.getD _ 0, hjm⟩, List.getElem_mem hjm, hjoin⟩
      by_cases hle : v.1 ≤ u
      · rw [min_eq_left hle, max_eq_right hle] at ha hb
        obtain ⟨pb, hpb, hpb_eq⟩ := hall_u b hb
        obtain ⟨pa, hpa, hpa_eq⟩ := adj_of_private_mem_piece_image A hpb
          (hpb_eq.symm ▸ hmiss b hb) (hpb_eq.symm ▸ SimpleGraph.adj_symm J.adj hadj_ab)
        exact ⟨⟨pa, hpa⟩, hpa_eq.symm ▸ ha⟩
      · rw [min_eq_right (by wr_omega), max_eq_left (by wr_omega)] at ha hb
        obtain ⟨pa, hpa, hpa_eq⟩ := hall_u a ha
        obtain ⟨pb, hpb, hpb_eq⟩ := adj_of_private_mem_piece_image A hpa
          (hpa_eq.symm ▸ hmiss a ha) (hpa_eq.symm ▸ hadj_ab)
        exact ⟨⟨pb, hpb⟩, hpb_eq.symm ▸ hb⟩
  choose f hf using hhit
  have hinj : Function.Injective f := by
    intro v₁ v₂ hEq
    by_contra hne
    have hval : (f v₁).1 = (f v₂).1 := congrArg Fin.val hEq
    exact Set.disjoint_left.mp (hM.2.2.2.2.1 v₁.1 v₁.2 v₂.1 v₂.2 (fun h => hne (Fin.ext h)))
      (hf v₁) (hval ▸ hf v₂)
  have hcard : h ≤ (P k).graph.n := by
    have := Fintype.card_le_of_injective f hinj
    simpa using this
  have := he k
  wr_omega

/-! ## Section 3: Grouping `a` branches at a time into `M_grp` -/

/-- Group consecutive blocks of `a` branches of a `K_h`-model `M` into `g` branches, keeping the
joining edge between the first sub-branch `p.1 * a` of group `p.1` and `p.2 * a` of group `p.2`
(Lemma 14.1). -/
def groupCliqueModel (h a g : ℕ) (M : MinorModel) : MinorModel where
  branch := (List.range g).map fun q =>
    ((List.range a).map fun r => M.branch.getD (q * a + r) []).flatten
  edge := (completeGraph g).edges.map fun p =>
    M.edge.getD (completeGraphEdgeIdx h (p.1 * a) (p.2 * a)) 0

theorem groupCliqueModel_branchSet {h a g : ℕ} {M : MinorModel} {q : ℕ} (hq : q < g) {v : ℕ} :
    v ∈ (groupCliqueModel h a g M).branchSet q ↔
      ∃ r < a, v ∈ M.branchSet (q * a + r) := by
  unfold MinorModel.branchSet groupCliqueModel
  simp only [Set.mem_ofPred_eq]
  rw [List.getD_eq_getElem _ _ (by simp [hq]), List.getElem_map, List.getElem_range]
  simp only [List.mem_flatten, List.mem_map, List.mem_range]
  constructor
  · rintro ⟨l, ⟨r, hr, rfl⟩, hv⟩; exact ⟨r, hr, hv⟩
  · rintro ⟨r, hr, hv⟩; exact ⟨M.branch.getD (q * a + r) [], ⟨r, hr, rfl⟩, hv⟩

/-- Grouping `a ≥ 1` branches at a time of a `K_h`-model (`g * a ≤ h`) produces a valid
`K_g`-model in `J`. -/
theorem groupCliqueModel_isModel {J : Graph} {h a g : ℕ} (ha : 1 ≤ a) (hga : g * a ≤ h)
    {M : MinorModel} (hM : M.IsModel (completeGraph h) J) :
    (groupCliqueModel h a g M).IsModel (completeGraph g) J := by
  have hidx_lt : ∀ q < g, ∀ r < a, q * a + r < h := fun q hq r hr => by
    have : (q + 1) * a ≤ g * a := Nat.mul_le_mul_right a (by wr_omega)
    rw [Nat.add_mul, Nat.one_mul] at this; wr_omega
  refine ⟨by simp [groupCliqueModel, completeGraph],
    by simp [groupCliqueModel, Graph.m], ?_, ?_, ?_, ?_⟩
  · intro q hq v hv
    obtain ⟨r, hr, hvr⟩ := (groupCliqueModel_branchSet hq).mp hv
    exact hM.2.2.1 (q * a + r) (hidx_lt q hq r hr) v hvr
  · intro q hq
    -- Nonempty from `r = 0`; any two vertices in sub-branches `r₁, r₂` connect via the `K_h`
    -- joining edge between `q * a + r₁` and `q * a + r₂`.
    obtain ⟨⟨v₀, hv₀⟩⟩ := (hM.2.2.2.1 (q * a + 0) (hidx_lt q hq 0 (by wr_omega))).nonempty
    have hv₀' : v₀ ∈ (groupCliqueModel h a g M).branchSet q :=
      (groupCliqueModel_branchSet hq).mpr ⟨0, by wr_omega, hv₀⟩
    have : Nonempty ((groupCliqueModel h a g M).branchSet q) := ⟨⟨v₀, hv₀'⟩⟩
    have hsub_reach : ∀ (r : ℕ) (hr : r < a) (x y : M.branchSet (q * a + r)),
        (J.adj.induce ((groupCliqueModel h a g M).branchSet q)).Reachable
          ⟨x.1, (groupCliqueModel_branchSet hq).mpr ⟨r, hr, x.2⟩⟩
          ⟨y.1, (groupCliqueModel_branchSet hq).mpr ⟨r, hr, y.2⟩⟩ := by
      intro r hr x y
      obtain ⟨w⟩ := (hM.2.2.2.1 (q * a + r) (hidx_lt q hq r hr)).preconnected x y
      induction w with
      | nil => exact SimpleGraph.Reachable.refl _
      | @cons p z _ hpz _ ih =>
        have hadj : (J.adj.induce ((groupCliqueModel h a g M).branchSet q)).Adj
            ⟨p.1, (groupCliqueModel_branchSet hq).mpr ⟨r, hr, p.2⟩⟩
            ⟨z.1, (groupCliqueModel_branchSet hq).mpr ⟨r, hr, z.2⟩⟩ := hpz
        exact SimpleGraph.Reachable.trans (SimpleGraph.Adj.reachable hadj) ih
    refine ⟨fun ⟨x, hx⟩ ⟨y, hy⟩ => ?_⟩
    obtain ⟨r₁, hr₁, hxr₁⟩ := (groupCliqueModel_branchSet hq).mp hx
    obtain ⟨r₂, hr₂, hyr₂⟩ := (groupCliqueModel_branchSet hq).mp hy
    by_cases hreq : r₁ = r₂
    · subst hreq; exact hsub_reach r₁ hr₁ ⟨x, hxr₁⟩ ⟨y, hyr₂⟩
    · let u₁ := min (q * a + r₁) (q * a + r₂)
      let u₂ := max (q * a + r₁) (q * a + r₂)
      have hu12 : u₁ < u₂ := by wr_omega
      have hu2h : u₂ < h := by
        have := hidx_lt q hq r₁ hr₁; have := hidx_lt q hq r₂ hr₂; wr_omega
      have hlt_e : completeGraphEdgeIdx h u₁ u₂ < (completeGraph h).m :=
        completeGraphEdgeIdx_lt hu12 hu2h
      have hedge := completeGraph_edge_at_idx hu12 hu2h
      obtain ⟨hjm, s, hs, t, ht, hjoin⟩ := hM.2.2.2.2.2 ⟨completeGraphEdgeIdx h u₁ u₂, hlt_e⟩
      change s ∈ M.branchSet ((completeGraph h).edges[completeGraphEdgeIdx h u₁ u₂]'hlt_e).1 at hs
      change t ∈ M.branchSet ((completeGraph h).edges[completeGraphEdgeIdx h u₁ u₂]'hlt_e).2 at ht
      rw [hedge] at hs ht
      have hu1h : u₁ < h := by wr_omega
      have hne_st : s ≠ t := fun hst =>
        Set.disjoint_left.mp (hM.2.2.2.2.1 u₁ hu1h u₂ hu2h (by wr_omega)) hs (hst ▸ ht)
      have hadj_st : J.adj.Adj s t := ⟨hne_st, J.edge ⟨M.edge.getD _ 0, hjm⟩, List.getElem_mem hjm, hjoin⟩
      by_cases hle : r₁ ≤ r₂
      · have hs1 : s ∈ M.branchSet (q * a + r₁) := by simpa [u₁, show q * a + r₁ ≤ q * a + r₂ by wr_omega] using hs
        have ht2 : t ∈ M.branchSet (q * a + r₂) := by simpa [u₂, show q * a + r₁ ≤ q * a + r₂ by wr_omega] using ht
        have hstep : (J.adj.induce ((groupCliqueModel h a g M).branchSet q)).Adj
            ⟨s, (groupCliqueModel_branchSet hq).mpr ⟨r₁, hr₁, hs1⟩⟩
            ⟨t, (groupCliqueModel_branchSet hq).mpr ⟨r₂, hr₂, ht2⟩⟩ := hadj_st
        exact (hsub_reach r₁ hr₁ ⟨x, hxr₁⟩ ⟨s, hs1⟩).trans
          ((SimpleGraph.Adj.reachable hstep).trans (hsub_reach r₂ hr₂ ⟨t, ht2⟩ ⟨y, hyr₂⟩))
      · have hs2 : s ∈ M.branchSet (q * a + r₂) := by simpa [u₁, show q * a + r₂ ≤ q * a + r₁ by wr_omega] using hs
        have ht1 : t ∈ M.branchSet (q * a + r₁) := by simpa [u₂, show q * a + r₂ ≤ q * a + r₁ by wr_omega] using ht
        have hstep : (J.adj.induce ((groupCliqueModel h a g M).branchSet q)).Adj
            ⟨t, (groupCliqueModel_branchSet hq).mpr ⟨r₁, hr₁, ht1⟩⟩
            ⟨s, (groupCliqueModel_branchSet hq).mpr ⟨r₂, hr₂, hs2⟩⟩ := SimpleGraph.adj_symm J.adj hadj_st
        exact (hsub_reach r₁ hr₁ ⟨x, hxr₁⟩ ⟨t, ht1⟩).trans
          ((SimpleGraph.Adj.reachable hstep).trans (hsub_reach r₂ hr₂ ⟨s, hs2⟩ ⟨y, hyr₂⟩))
  · intro q₁ hq₁ q₂ hq₂ hne
    rw [Set.disjoint_left]
    intro v hv₁ hv₂
    obtain ⟨r₁, hr₁, h1⟩ := (groupCliqueModel_branchSet hq₁).mp hv₁
    obtain ⟨r₂, hr₂, h2⟩ := (groupCliqueModel_branchSet hq₂).mp hv₂
    have hneq : q₁ * a + r₁ ≠ q₂ * a + r₂ := by
      intro heq
      have hdiv : (q₁ * a + r₁) / a = (q₂ * a + r₂) / a := congrArg (· / a) heq
      rw [Nat.mul_comm q₁ a, Nat.mul_comm q₂ a,
        Nat.mul_add_div (by wr_omega), Nat.mul_add_div (by wr_omega),
        Nat.div_eq_of_lt hr₁, Nat.div_eq_of_lt hr₂] at hdiv
      wr_omega
    exact Set.disjoint_left.mp (hM.2.2.2.2.1 _ (hidx_lt q₁ hq₁ r₁ hr₁) _ (hidx_lt q₂ hq₂ r₂ hr₂) hneq) h1 h2
  · intro j
    have he_mem : (completeGraph g).edge j ∈ (completeGraph g).edges := List.getElem_mem j.2
    have hlt := mem_completeGraph_edges_iff.mp he_mem
    have h1lt : ((completeGraph g).edge j).1 * a < ((completeGraph g).edge j).2 * a :=
      Nat.mul_lt_mul_of_pos_right hlt.1 (by wr_omega)
    have h2lt : ((completeGraph g).edge j).2 * a < h := by
      have := hidx_lt ((completeGraph g).edge j).2 hlt.2 0 (by wr_omega); wr_omega
    have hlt_h : completeGraphEdgeIdx h (((completeGraph g).edge j).1 * a) (((completeGraph g).edge j).2 * a) <
        (completeGraph h).m :=
      completeGraphEdgeIdx_lt h1lt h2lt
    have hedge_h := completeGraph_edge_at_idx h1lt h2lt
    obtain ⟨hjm, s, hs, t, ht, hjoin⟩ :=
      hM.2.2.2.2.2 ⟨completeGraphEdgeIdx h (((completeGraph g).edge j).1 * a) (((completeGraph g).edge j).2 * a), hlt_h⟩
    change s ∈ M.branchSet ((completeGraph h).edges[completeGraphEdgeIdx h (((completeGraph g).edge j).1 * a) (((completeGraph g).edge j).2 * a)]'hlt_h).1 at hs
    change t ∈ M.branchSet ((completeGraph h).edges[completeGraphEdgeIdx h (((completeGraph g).edge j).1 * a) (((completeGraph g).edge j).2 * a)]'hlt_h).2 at ht
    rw [hedge_h] at hs ht
    have hget_e : (groupCliqueModel h a g M).edge.getD j.1 0 =
        M.edge.getD (completeGraphEdgeIdx h (((completeGraph g).edge j).1 * a) (((completeGraph g).edge j).2 * a)) 0 := by
      unfold groupCliqueModel
      rw [List.getD_eq_getElem _ _ (by simp [Graph.m]; exact j.2), List.getElem_map]
      rfl
    refine ⟨hget_e.symm ▸ hjm,
      s, (groupCliqueModel_branchSet (by wr_omega)).mpr ⟨0, by wr_omega, by simpa using hs⟩,
      t, (groupCliqueModel_branchSet hlt.2).mpr ⟨0, by wr_omega, by simpa using ht⟩, ?_⟩
    convert hjoin using 2
    exact Fin.ext hget_e

/-- If every branch of `M` meets `U`, then every grouped branch `q < g` of `groupCliqueModel`
contains at least `a` distinct vertices of `U` (Lemma 14.1). -/
theorem groupCliqueModel_inter_ctx_card {J : Graph} {h a g : ℕ} (_ha : 1 ≤ a) (hga : g * a ≤ h)
    {M : MinorModel} (hM : M.IsModel (completeGraph h) J)
    {U : Finset ℕ} (hmeet : ∀ u < h, ∃ v ∈ M.branchSet u, v ∈ U)
    {q : ℕ} (hq : q < g) :
    ∃ S : Finset ℕ, S ⊆ U ∧ (∀ v ∈ S, v ∈ (groupCliqueModel h a g M).branchSet q) ∧ S.card = a := by
  have hidx_lt : ∀ r < a, q * a + r < h := fun r hr => by
    have : (q + 1) * a ≤ g * a := Nat.mul_le_mul_right a (by wr_omega)
    rw [Nat.add_mul, Nat.one_mul] at this; wr_omega
  have hex : ∀ r : Fin a, ∃ v ∈ M.branchSet (q * a + r.1), v ∈ U :=
    fun r => hmeet (q * a + r.1) (hidx_lt r.1 r.2)
  choose f hfM hfU using hex
  have hinj : Function.Injective f := by
    intro r₁ r₂ hEq
    by_contra hne
    have hneq : q * a + r₁.1 ≠ q * a + r₂.1 := fun h => hne (Fin.ext (by wr_omega))
    exact Set.disjoint_left.mp (hM.2.2.2.2.1 _ (hidx_lt r₁.1 r₁.2) _ (hidx_lt r₂.1 r₂.2) hneq)
      (hfM r₁) (hEq ▸ hfM r₂)
  refine ⟨Finset.univ.image f, ?_, ?_, ?_⟩
  · intro v hv
    obtain ⟨r, _, rfl⟩ := Finset.mem_image.mp hv
    exact hfU r
  · intro v hv
    obtain ⟨r, _, rfl⟩ := Finset.mem_image.mp hv
    exact (groupCliqueModel_branchSet hq).mpr ⟨r.1, r.2, hfM r⟩
  · rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]

/-! ## Section 4: Transferring disjoint paths across Lemma 14.2 exchange -/

/-- Every walk's support is connected in the induced subgraph on its support. -/
private lemma walk_support_connected {G : Graph} {u w : ℕ} (wk : G.adj.Walk u w) :
    (G.adj.induce (wk.support.toFinset : Set ℕ)).Connected := by
  have hreach_start : ∀ {a b : ℕ} (wp : G.adj.Walk a b) {T : Finset ℕ}
      (hsub : ∀ z ∈ wp.support, z ∈ T) (x : ℕ) (hx : x ∈ wp.support),
      (G.adj.induce (T : Set ℕ)).Reachable
        ⟨a, hsub a (SimpleGraph.Walk.start_mem_support wp)⟩ ⟨x, hsub x hx⟩ := by
    intro a b wp
    induction wp with
    | nil =>
      intro T hsub x hx
      simp only [SimpleGraph.Walk.support_nil, List.mem_singleton] at hx
      subst hx; exact SimpleGraph.Reachable.refl _
    | @cons p q _ hpq _ ih =>
      intro T hsub x hx
      rcases List.mem_cons.mp hx with rfl | hx'
      · exact SimpleGraph.Reachable.refl _
      · have hstep : (G.adj.induce (T : Set ℕ)).Adj
            ⟨p, hsub p (by simp)⟩ ⟨q, hsub q (by simp)⟩ := hpq
        exact (SimpleGraph.Adj.reachable hstep).trans
          (ih (fun z hz => hsub z (List.mem_cons_of_mem p hz)) x hx')
  exact @SimpleGraph.Connected.mk _ _
    (fun ⟨x, hx⟩ ⟨y, hy⟩ =>
      (hreach_start wk (fun z hz => List.mem_toFinset.mpr hz) x (List.mem_toFinset.mp hx)).symm.trans
        (hreach_start wk (fun z hz => List.mem_toFinset.mpr hz) y (List.mem_toFinset.mp hy)))
    ⟨⟨u, List.mem_toFinset.mpr (SimpleGraph.Walk.start_mem_support wk)⟩⟩

/-- **Lemma 14.1:** if two assemblies `G, J` share a context `C` and have pieces
with equal realized terminal partitions, then any `k` vertex-disjoint `(S, X)`-paths in `G` with
`S ⊆ C.verts` and `X ⊆ C.verts` transfer to `k` vertex-disjoint `(S, X)`-paths in `J`. -/
theorem hasDisjointPaths_transfer_of_terminalFolio {ι : Type} {G J : Graph} {C : Context}
    {ports : ι → Finset ℕ} {P_G P_J : ∀ i : ι, Piece (ports i)}
    (A_G : Assembly G C ports P_G) (A_J : Assembly J C ports P_J)
    (hG : G.IsValid)
    (hterm : ∀ i, (P_G i).terminalFolio = (P_J i).terminalFolio)
    {S X : Finset ℕ} (hS : S ⊆ C.verts) (hX : X ⊆ C.verts) {k : ℕ}
    (hpaths : G.HasDisjointPaths S X k) :
    J.HasDisjointPaths S X k := by
  classical
  obtain ⟨P, hPdisj⟩ := hpaths
  let Z : Finset ℕ := S ∪ X
  have hZ : Z ⊆ C.verts := Finset.union_subset hS hX
  -- Form the edgeless detail-0 terminal-partition row `R_link` on `Z = S ∪ X` with `k` branches,
  -- where branch `i` has label `(P i).walk.support.toFinset ∩ Z`.
  let R_link : Row Z :=
    { n := k
      graph := ⊥
      label := fun i => (P i).walk.support.toFinset ∩ Z
      label_subset := fun _ => Finset.inter_subset_right
      label_disjoint := fun i j hij => by
        rw [Finset.disjoint_left]
        intro v hvi hvj
        exact hPdisj i j hij v
          (List.mem_toFinset.mp (Finset.mem_inter.mp hvi).1)
          (List.mem_toFinset.mp (Finset.mem_inter.mp hvj).1) }
  have hR_tp : R_link.IsTerminalPartition := by
    refine ⟨rfl, ?_⟩
    unfold Row.detail
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro i _
    apply Finset.Nonempty.ne_empty
    exact ⟨(P i).start, Finset.mem_inter.mpr
      ⟨List.mem_toFinset.mpr (SimpleGraph.Walk.start_mem_support (P i).walk),
        Finset.mem_union_left X (P i).start_mem⟩⟩
  -- The `k` disjoint paths directly give a `RowModel G R_link`.
  have hmod_G : R_link.HasModel G := by
    refine ⟨RowModel.mkOfAdj (fun i => (P i).walk.support.toFinset) ?_ ?_ ?_ (fun _ => rfl) (fun _ _ h => False.elim h)⟩
    · intro i v hv
      have hlt_all : ∀ {u w : ℕ} (wk : G.adj.Walk u w), u < G.n → ∀ z ∈ wk.support, z < G.n := by
        intro u w wk
        induction wk with
        | nil => intro hu z hz; simp at hz; exact hz ▸ hu
        | @cons x y _ hxy _ ih =>
          intro _ z hz
          rcases List.mem_cons.mp hz with rfl | hz'
          · exact (hG.adj_lt hxy).1
          · exact ih (hG.adj_lt hxy).2 z hz'
      exact hlt_all (P i).walk (A_G.ctx_lt _ (hS (P i).start_mem)) v (List.mem_toFinset.mp hv)
    · intro i
      exact walk_support_connected (P i).walk
    · intro i j hij
      rw [Finset.disjoint_left]
      intro v hvi hvj
      exact hPdisj i j hij v (List.mem_toFinset.mp hvi) (List.mem_toFinset.mp hvj)
  -- By Lemma 14.2 (`lemma_14_2_terminal`), `R_link` has a model `N` in `J`.
  have htf := lemma_14_2_terminal A_G A_J hZ hterm
  obtain ⟨N⟩ := (terminalFolio_eq_iff.mp htf R_link hR_tp).mp hmod_G
  -- Extract a simple path in `J` from `(P i).start ∈ S` to `(P i).finish ∈ X` inside `N.branch i`.
  have hex_path : ∀ i : Fin k, ∃ q : J.XYPath S X, ∀ v ∈ q.walk.support, v ∈ N.branch i := by
    intro i
    have hs_mem : (P i).start ∈ N.branch i := by
      have hl : (P i).start ∈ R_link.label i := Finset.mem_inter.mpr
        ⟨List.mem_toFinset.mpr (SimpleGraph.Walk.start_mem_support _), Finset.mem_union_left X (P i).start_mem⟩
      exact (Finset.mem_inter.mp ((N.branch_inter_names i).symm ▸ hl)).1
    have ht_mem : (P i).finish ∈ N.branch i := by
      have hl : (P i).finish ∈ R_link.label i := Finset.mem_inter.mpr
        ⟨List.mem_toFinset.mpr (SimpleGraph.Walk.end_mem_support _), Finset.mem_union_right S (P i).finish_mem⟩
      exact (Finset.mem_inter.mp ((N.branch_inter_names i).symm ▸ hl)).1
    obtain ⟨w⟩ := (N.branch_connected i).preconnected ⟨(P i).start, hs_mem⟩ ⟨(P i).finish, ht_mem⟩
    let wJ : J.adj.Walk (P i).start (P i).finish :=
      w.map (SimpleGraph.Embedding.induce (N.branch i : Set ℕ)).toHom
    have hwJ_sub : ∀ v ∈ wJ.support, v ∈ N.branch i := by
      intro v hv
      have hsupp : wJ.support = w.support.map Subtype.val := SimpleGraph.Walk.support_map _ w
      rw [hsupp, List.mem_map] at hv
      obtain ⟨z, _, rfl⟩ := hv; exact z.2
    refine ⟨⟨(P i).start, (P i).finish, (P i).start_mem, (P i).finish_mem, wJ.toPath.1, wJ.toPath.2⟩,
      fun v hv => hwJ_sub v (wJ.support_toPath_subset_support hv)⟩
  choose Q hQsub using hex_path
  refine ⟨Q, fun i j hij v hvi hvj => ?_⟩
  exact Finset.disjoint_left.mp (N.branch_disjoint i j hij) (hQsub i v hvi) (hQsub j v hvj)

/-! ## Section 5: Well-linkedness of the grouped clique and generic folio -/

/-- **Main clique-grouping theorem of Lemma 14.1:**
in the recursion step on `a = |X| ≥ 1`, given a linked bag `U` (`IsLinkedBag G X U a`), assemblies
`G, J` sharing context `C` (`C.verts = U`) whose pieces have equal terminal folios and `J`'s pieces
have order `≤ e`, any `K_h`-model `M` in `J` with `h > e` and `h ≥ a * (3 * a + d)` groups into a
well-linked `K_{3a + d}`-model `groupCliqueModel h a (3 * a + d) M` in `J`. -/
theorem groupedClique_isWellLinked {ι : Type} {G J : Graph} {C : Context}
    {ports : ι → Finset ℕ} {P_G P_J : ∀ i : ι, Piece (ports i)}
    (A_G : Assembly G C ports P_G) (A_J : Assembly J C ports P_J)
    (hG : G.IsValid) (hJ : J.IsValid)
    (hterm : ∀ i, (P_G i).terminalFolio = (P_J i).terminalFolio)
    {X : Finset ℕ} {d e h : ℕ}
    (ha : 1 ≤ X.card)
    (hlinked : IsLinkedBag G X C.verts X.card)
    (he : ∀ i, (P_J i).graph.n ≤ e) (hlth : e < h)
    (hge : (3 * X.card + d) * X.card ≤ h)
    {M : MinorModel} (hM : M.IsModel (completeGraph h) J) :
    IsWellLinkedClique J X (3 * X.card + d) (groupCliqueModel h X.card (3 * X.card + d) M) := by
  refine ⟨groupCliqueModel_isModel ha hge hM, fun q hq A B hsep hord hXA hdisj => ?_⟩
  have hmeet := every_branch_meets_ctx_of_clique_gt_e A_J he hlth hM
  obtain ⟨S, hSU, hSbr, hScard⟩ := groupCliqueModel_inter_ctx_card ha hge hM hmeet hq
  -- By the linked-bag guarantee, `S ⊆ U = C.verts` links disjointly to `X` in `G` (`|S| = |X|`),
  -- hence also in `J` by Lemma 14.2 exchange (`hasDisjointPaths_transfer_of_terminalFolio`).
  have hpaths_G : G.HasDisjointPaths S X X.card := by
    have := hlinked.2.2.2 S hSU (by wr_omega); rwa [hScard] at this
  have hpaths_J : J.HasDisjointPaths S X X.card :=
    hasDisjointPaths_transfer_of_terminalFolio A_G A_J hG hterm hSU hlinked.1 hpaths_G
  -- Since `S` lies in grouped branch `q` which is disjoint from `A`, we have `S ⊆ B`.
  have hSB : S ⊆ B := by
    intro v hv
    have hv_lt : v < J.n := A_J.ctx_lt v (hSU hv)
    have hv_u : v ∈ A ∪ B := by rw [hsep.1]; exact Finset.mem_range.mpr hv_lt
    rcases Finset.mem_union.mp hv_u with hvA | hvB
    · exact absurd hvA (Set.disjoint_left.mp hdisj (hSbr v hv))
    · exact hvB
  -- Thus `A ∩ B` is an `(S, X)`-separator in `J`, forcing `X.card ≤ (A ∩ B).card`, contradiction.
  have hsep_SX : J.IsSeparator S X (A ∩ B) := by
    have h := hsep.symm.isSeparator hJ hSB hXA
    rwa [Finset.inter_comm] at h
  have hle := Graph.card_le_of_disjointPaths_and_separator hpaths_J hsep_SX
  wr_omega

end MinorDecomp
