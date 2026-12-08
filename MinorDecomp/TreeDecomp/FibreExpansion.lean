module

public import MinorDecomp.TreeDecomp.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Max
import MinorDecomp.Wram.FastArithHook

/-!
# Expanding indexed bags and attaching private graphs (Section 11)

This file formalizes and proves:

1. **Lemma 11.3** (in its subgraph form `lemma_11_3_on`), "Expanding indexed bags"
   from Section 11 of M. Hajiaghayi and M. JafariRaviz, *Graph Minor Decomposition in
   Almost-Linear Time* (version of November 27, 2026):
   given a tree decomposition of an index graph `J` and sets `φ(x) ⊆ V(G)` for `x ∈ V(J)` such that
   each vertex of `G` has nonempty connected support in `J` and each edge of `G` has its ends at
   equal or adjacent indices, replacing each bag `B` by `⋃_{x ∈ B} φ(x)` gives a tree decomposition
   of `G` in which each bag has at most `|B| · max_x |φ(x)|` vertices. Following Section 4, for the
   empty graph (`G.n = 0`) the construction returns the single empty bag `TreeDecomp.empty`.

2. **Attaching private graphs** (`attach_private`), from the paragraph following Lemma 11.3, also
   used in Lemma 9.2: given a base tree decomposition on `R ⊆ V(G)` and private graphs with pairwise
   disjoint interiors `P_i` disjoint from `R`, boundaries `T_i ⊆ R`, and no edges leaving `P_i`
   outside `P_i ∪ T_i`, each with a local decomposition having `T_i` in one bag and a base bag
   containing `T_i`, joining those pairs of bags gives a tree decomposition of the whole graph `G`.
   For the empty graph (`G.n = 0`) the construction returns `TreeDecomp.empty`.
-/

@[expose] public section

namespace MinorDecomp

/-! ## Lemma 11.3: Expanding indexed bags -/

/-- The maximum size `max_{x < J.n} |φ(x)|` of a fibre over the vertices of `J`. -/
def maxFibre (J : Graph) (φ : ℕ → Finset ℕ) : ℕ :=
  (Finset.range J.n).sup fun x => (φ x).card

lemma card_le_maxFibre {J : Graph} {φ : ℕ → Finset ℕ} {x : ℕ} (hx : x < J.n) :
    (φ x).card ≤ maxFibre J φ :=
  Finset.le_sup (f := fun x => (φ x).card) (Finset.mem_range.mpr hx)

/-- Replace each bag `B` of `DJ` by `⋃_{x ∈ B} φ(x)`, keeping the same tree edges. -/
noncomputable def expandFibresRaw (DJ : TreeDecomp) (φ : ℕ → Finset ℕ) : TreeDecomp where
  bags := DJ.bags.map fun B => (B.toFinset.biUnion φ).toList
  treeEdges := DJ.treeEdges

@[simp] lemma expandFibresRaw_k (DJ : TreeDecomp) (φ : ℕ → Finset ℕ) :
    (expandFibresRaw DJ φ).k = DJ.k := by
  simp [expandFibresRaw, TreeDecomp.k]

lemma expandFibresRaw_bag (DJ : TreeDecomp) (φ : ℕ → Finset ℕ) {t : ℕ} (ht : t < DJ.k) :
    (expandFibresRaw DJ φ).bag t = (DJ.bag t).biUnion φ := by
  simp only [expandFibresRaw, TreeDecomp.bag, List.getD_eq_getElem?_getD, List.getElem?_map]
  have hlt : t < DJ.bags.length := ht
  rw [List.getElem?_eq_getElem hlt]
  simp

/-- Expand fibres of `DJ` on vertex set `V`, using `TreeDecomp.empty` when `V = ∅` (Section 4:
"For the empty graph use a single empty bag"). -/
noncomputable def expandFibresOn (V : Finset ℕ) (DJ : TreeDecomp) (φ : ℕ → Finset ℕ) : TreeDecomp :=
  if V = ∅ then TreeDecomp.empty else expandFibresRaw DJ φ

/-- The tree isomorphism between `(expandFibresRaw DJ φ).tree` and `DJ.tree`. -/
private noncomputable def expandFibresRawIso (DJ : TreeDecomp) (φ : ℕ → Finset ℕ) :
    (expandFibresRaw DJ φ).tree ≃g DJ.tree where
  toEquiv := finCongr (expandFibresRaw_k DJ φ)
  map_rel_iff' := by
    intro a b
    simp [TreeDecomp.tree, expandFibresRaw, Fin.ext_iff, finCongr]
    rfl

/-- Helper for Lemma 11.3: along any walk in the induced support of `v` in `J`, any bag containing
the start index reaches any bag containing the end index inside the expanded occurrence set of `v`.
This formalizes the first sentence of the paper's proof: "Adjacent indices have intersecting
occurrence subtrees, so their union over a connected support is connected." -/
private lemma reachable_expanded_of_walk
    {J : Graph} {DJ : TreeDecomp} {φ : ℕ → Finset ℕ} {v : ℕ}
    (hDJ : DJ.IsTreeDecomposition J)
    {x y : {x : ℕ | x < J.n ∧ v ∈ φ x}}
    (p : (J.adj.induce {x : ℕ | x < J.n ∧ v ∈ φ x}).Walk x y)
    {t₁ t₂ : Fin DJ.k} (ht₁ : x.1 ∈ DJ.bag t₁) (ht₂ : y.1 ∈ DJ.bag t₂) :
    let T := {t : Fin DJ.k | v ∈ (DJ.bag t).biUnion φ}
    (DJ.tree.induce T).Reachable
      ⟨t₁, Finset.mem_biUnion.mpr ⟨x.1, ht₁, x.2.2⟩⟩
      ⟨t₂, Finset.mem_biUnion.mpr ⟨y.1, ht₂, y.2.2⟩⟩ := by
  intro T
  induction p generalizing t₁ with
  | @nil x =>
    have hx : x.1 < J.n := x.2.1
    have hxv : v ∈ φ x.1 := x.2.2
    have hconn := hDJ.2.2.2.2.2.2.2 x.1 hx
    have hreach := hconn.preconnected ⟨t₁, ht₁⟩ ⟨t₂, ht₂⟩
    let inc : (DJ.tree.induce {t : Fin DJ.k | x.1 ∈ DJ.bag t}) →g (DJ.tree.induce T) :=
      ⟨fun z => ⟨z.1, Finset.mem_biUnion.mpr ⟨x.1, z.2, hxv⟩⟩, fun h => h⟩
    exact hreach.map inc
  | @cons a b c hadj q ih =>
    have ha : a.1 < J.n := a.2.1
    have hav : v ∈ φ a.1 := a.2.2
    -- Adjacent indices in `J` share an edge of `J`, hence share a bag of `DJ`.
    have hadj' : J.adj.Adj a.1 b.1 := hadj
    rcases hadj'.2 with ⟨e, he, hj⟩
    obtain ⟨tMid, htMid1, htMid2⟩ := hDJ.2.2.2.2.2.2.1 e he
    have hmid_a : a.1 ∈ DJ.bag tMid := by
      rcases hj with ⟨h1, _⟩ | ⟨_, h2⟩ <;> simp_all
    have hmid_b : b.1 ∈ DJ.bag tMid := by
      rcases hj with ⟨_, h2⟩ | ⟨h1, _⟩ <;> simp_all
    -- Connect `t₁` to `tMid` inside the occurrence subtree of `a`.
    have hconn_a := hDJ.2.2.2.2.2.2.2 a.1 ha
    let inc_a : (DJ.tree.induce {t : Fin DJ.k | a.1 ∈ DJ.bag t}) →g (DJ.tree.induce T) :=
      ⟨fun z => ⟨z.1, Finset.mem_biUnion.mpr ⟨a.1, z.2, hav⟩⟩, fun h => h⟩
    have hstep : (DJ.tree.induce T).Reachable
        ⟨t₁, Finset.mem_biUnion.mpr ⟨a.1, ht₁, hav⟩⟩
        ⟨tMid, Finset.mem_biUnion.mpr ⟨a.1, hmid_a, hav⟩⟩ :=
      (hconn_a.preconnected ⟨t₁, ht₁⟩ ⟨tMid, hmid_a⟩).map inc_a
    exact hstep.trans (ih hmid_b ht₂)

/-- **Lemma 11.3** (Expanding indexed bags, Section 11), subgraph version on an
arbitrary vertex set `V : Finset ℕ` and edge list `E : List (ℕ × ℕ)`.

For the empty vertex set (`V = ∅`), `expandFibresOn` returns `TreeDecomp.empty` (Section 4:
"For the empty graph use a single empty bag"). -/
theorem lemma_11_3_on
    {J : Graph} {V : Finset ℕ} {E : List (ℕ × ℕ)} {DJ : TreeDecomp} {φ : ℕ → Finset ℕ}
    (hDJ : DJ.IsTreeDecomposition J)
    (hφ_sub : ∀ x < J.n, ∀ v ∈ φ x, v ∈ V)
    (hφ_conn : ∀ v ∈ V, J.IsConnectedSet {x | x < J.n ∧ v ∈ φ x})
    (hφ_edge : ∀ e ∈ E, ∃ x < J.n, ∃ y < J.n,
      e.1 ∈ φ x ∧ e.2 ∈ φ y ∧ (x = y ∨ J.adj.Adj x y)) :
    let D := expandFibresOn V DJ φ
    D.IsTreeDecompositionOn V E ∧
    (V = ∅ → D = TreeDecomp.empty) ∧
    (V ≠ ∅ → D.k = DJ.k ∧ D.treeEdges = DJ.treeEdges ∧
      ∀ t : Fin DJ.k, D.bag t.1 = (DJ.bag t.1).biUnion φ ∧
        (D.bag t.1).card ≤ (DJ.bag t.1).card * maxFibre J φ) ∧
    (∀ t : Fin D.k, ∃ s : Fin DJ.k, D.bag t.1 = (DJ.bag s.1).biUnion φ ∧
      (D.bag t.1).card ≤ (DJ.bag s.1).card * maxFibre J φ) ∧
    (∀ s : Fin DJ.k, ∃ t : Fin D.k, (DJ.bag s.1).biUnion φ = D.bag t.1) := by
  have hDJk_pos : 0 < DJ.k := TreeDecomp.k_pos_of_isTree hDJ.2.2.1
  have hcard_le : ∀ s : Fin DJ.k, ((DJ.bag s.1).biUnion φ).card ≤
      (DJ.bag s.1).card * maxFibre J φ := fun s => by
    calc ((DJ.bag s.1).biUnion φ).card
        ≤ ∑ x ∈ DJ.bag s.1, (φ x).card := Finset.card_biUnion_le
      _ ≤ ∑ _x ∈ DJ.bag s.1, maxFibre J φ := by
          apply Finset.sum_le_sum
          intro x hx
          exact card_le_maxFibre (hDJ.2.2.2.2.1 s x hx)
      _ = (DJ.bag s.1).card * maxFibre J φ := by simp
  dsimp only
  by_cases hV : V = ∅
  · subst hV
    have hE : E = [] := by
      cases E with
      | nil => rfl
      | cons e es =>
        obtain ⟨x, hx, _, _, he1, _, _⟩ := hφ_edge e (List.mem_cons_self ..)
        exact absurd (hφ_sub x hx e.1 he1) (by simp)
    have hbiUnion_empty : ∀ s : Fin DJ.k, (DJ.bag s.1).biUnion φ = ∅ := fun s => by
      ext v
      simp only [Finset.mem_biUnion, Finset.notMem_empty, iff_false, not_exists, not_and]
      intro x hx hv
      have := hφ_sub x (hDJ.2.2.2.2.1 s x hx) v hv
      simp at this
    have hEq : expandFibresOn ∅ DJ φ = TreeDecomp.empty := by simp [expandFibresOn]
    generalize expandFibresOn ∅ DJ φ = D at hEq ⊢
    subst hEq
    refine ⟨TreeDecomp.empty_isTreeDecompositionOn hE, fun _ => rfl, fun h => absurd rfl h, ?_, ?_⟩
    · intro t
      refine ⟨⟨0, hDJk_pos⟩, ?_, ?_⟩
      · rw [TreeDecomp.empty_bag, hbiUnion_empty ⟨0, hDJk_pos⟩]
      · rw [TreeDecomp.empty_bag]; simp
    · intro s
      refine ⟨⟨0, by simp⟩, ?_⟩
      rw [TreeDecomp.empty_bag, hbiUnion_empty s]
  · have hEq : expandFibresOn V DJ φ = expandFibresRaw DJ φ := by simp [expandFibresOn, hV]
    generalize expandFibresOn V DJ φ = D at hEq ⊢
    subst hEq
    have hDk : (expandFibresRaw DJ φ).k = DJ.k := expandFibresRaw_k DJ φ
    have hDbag : ∀ t : Fin DJ.k, (expandFibresRaw DJ φ).bag t.1 = (DJ.bag t.1).biUnion φ :=
      fun t => expandFibresRaw_bag DJ φ t.2
    have hDbag' : ∀ t : Fin (expandFibresRaw DJ φ).k,
        (expandFibresRaw DJ φ).bag t.1 = (DJ.bag t.1).biUnion φ :=
      fun t => expandFibresRaw_bag DJ φ (hDk ▸ t.2)
    have hDisTree : (expandFibresRaw DJ φ).tree.IsTree :=
      (expandFibresRawIso DJ φ).isTree_iff.mpr hDJ.2.2.1
    have hTD : (expandFibresRaw DJ φ).IsTreeDecompositionOn V E := by
      refine ⟨⟨?_, ?_, hDisTree, ?_, ?_, ?_, ?_⟩, fun h => absurd h hV⟩
      · intro e he
        rw [hDk]
        exact hDJ.1 e he
      · exact hDJ.2.1
      · intro t v hv
        rw [hDbag' t, Finset.mem_biUnion] at hv
        rcases hv with ⟨x, hx, hxv⟩
        exact hφ_sub x (hDJ.2.2.2.2.1 ⟨t.1, hDk ▸ t.2⟩ x hx) v hxv
      · intro v hv
        obtain ⟨⟨x, hx, hxv⟩⟩ := (hφ_conn v hv).nonempty
        obtain ⟨t, ht⟩ := hDJ.2.2.2.2.2.1 x hx
        refine ⟨⟨t.1, hDk.symm ▸ t.2⟩, ?_⟩
        rw [hDbag t]
        exact Finset.mem_biUnion.mpr ⟨x, ht, hxv⟩
      · -- Each edge witness lies in one bag.
        intro e he
        obtain ⟨x, hx, y, hy, he1, he2, hxy⟩ := hφ_edge e he
        rcases hxy with rfl | hadj
        · obtain ⟨t, ht⟩ := hDJ.2.2.2.2.2.1 x hx
          refine ⟨⟨t.1, hDk.symm ▸ t.2⟩, ?_, ?_⟩
          · rw [hDbag t]; exact Finset.mem_biUnion.mpr ⟨x, ht, he1⟩
          · rw [hDbag t]; exact Finset.mem_biUnion.mpr ⟨x, ht, he2⟩
        · rcases hadj.2 with ⟨e', he', hj⟩
          obtain ⟨t, ht1, ht2⟩ := hDJ.2.2.2.2.2.2.1 e' he'
          have htx : x ∈ DJ.bag t := by rcases hj with ⟨h1, _⟩ | ⟨_, h2⟩ <;> simp_all
          have hty : y ∈ DJ.bag t := by rcases hj with ⟨_, h2⟩ | ⟨h1, _⟩ <;> simp_all
          refine ⟨⟨t.1, hDk.symm ▸ t.2⟩, ?_, ?_⟩
          · rw [hDbag t]; exact Finset.mem_biUnion.mpr ⟨x, htx, he1⟩
          · rw [hDbag t]; exact Finset.mem_biUnion.mpr ⟨y, hty, he2⟩
      · -- Connected occurrence subtrees.
        intro v hv
        have hconn_v := hφ_conn v hv
        obtain ⟨⟨x₀, hx₀, hx₀v⟩⟩ := hconn_v.nonempty
        obtain ⟨t₀, ht₀⟩ := hDJ.2.2.2.2.2.1 x₀ hx₀
        have ht₀_mem : v ∈ (expandFibresRaw DJ φ).bag t₀.1 := by
          rw [hDbag t₀]; exact Finset.mem_biUnion.mpr ⟨x₀, ht₀, hx₀v⟩
        have : Nonempty {t : Fin (expandFibresRaw DJ φ).k | v ∈ (expandFibresRaw DJ φ).bag t} :=
          ⟨⟨⟨t₀.1, hDk.symm ▸ t₀.2⟩, ht₀_mem⟩⟩
        refine ⟨?_⟩
        intro ⟨t₁, ht₁⟩ ⟨t₂, ht₂⟩
        have ht₁' : v ∈ (DJ.bag t₁.1).biUnion φ := by rw [← hDbag' t₁]; exact ht₁
        have ht₂' : v ∈ (DJ.bag t₂.1).biUnion φ := by rw [← hDbag' t₂]; exact ht₂
        rcases Finset.mem_biUnion.mp ht₁' with ⟨x₁, htx₁, hx₁v⟩
        rcases Finset.mem_biUnion.mp ht₂' with ⟨x₂, htx₂, hx₂v⟩
        let t₁' : Fin DJ.k := ⟨t₁.1, hDk ▸ t₁.2⟩
        let t₂' : Fin DJ.k := ⟨t₂.1, hDk ▸ t₂.2⟩
        have hx₁ : x₁ < J.n := hDJ.2.2.2.2.1 t₁' x₁ htx₁
        have hx₂ : x₂ < J.n := hDJ.2.2.2.2.1 t₂' x₂ htx₂
        obtain ⟨p⟩ := hconn_v.preconnected ⟨x₁, hx₁, hx₁v⟩ ⟨x₂, hx₂, hx₂v⟩
        have hreach := reachable_expanded_of_walk hDJ p (t₁ := t₁') (t₂ := t₂') htx₁ htx₂
        let castHom :
            (DJ.tree.induce {t : Fin DJ.k | v ∈ (DJ.bag t).biUnion φ}) →g
            ((expandFibresRaw DJ φ).tree.induce
              {t : Fin (expandFibresRaw DJ φ).k | v ∈ (expandFibresRaw DJ φ).bag t}) :=
          ⟨fun z => ⟨⟨z.1.1, hDk.symm ▸ z.1.2⟩, by
              show v ∈ (expandFibresRaw DJ φ).bag z.1.1; rw [hDbag z.1]; exact z.2⟩,
           fun {a b} h => (expandFibresRawIso DJ φ).symm.map_rel_iff.mpr h⟩
        exact hreach.map castHom
    refine ⟨hTD, fun h => absurd h hV, fun _ => ⟨hDk, rfl, fun t => ⟨hDbag t, ?_⟩⟩, ?_, ?_⟩
    · rw [hDbag t]; exact hcard_le t
    · intro t
      exact ⟨⟨t.1, hDk ▸ t.2⟩, hDbag' t, by rw [hDbag' t]; exact hcard_le ⟨t.1, hDk ▸ t.2⟩⟩
    · intro s
      exact ⟨⟨s.1, hDk.symm ▸ s.2⟩, (hDbag s).symm⟩

/-! ## Attaching private graphs (Section 11) -/

/-- A private graph to attach to a base tree decomposition (Section 11; used in
Lemma 9.2).

How this reads the paper:
* **Private graph**: the subgraph induced on `interior ∪ boundary` (in Lemma 9.2, `J[P_i ∪ T_i]`,
  possibly with a clique on `T_i` added).
* **Interior**: the vertex set `interior` (`P_i` in Lemma 9.2) private to this attachment, disjoint
  from the base vertex set `R` and pairwise disjoint across all attachments.
* **Boundary**: the vertex set `boundary` (`T_i = N_J(P_i) ⊆ D_i` in Lemma 9.2), contained in the
  base vertex set `R`. Every edge of `G` with an end in `interior` has its other end in
  `interior ∪ boundary` (so there are no edges between distinct interiors and no edges from an
  interior to `R \ boundary`).
* `decomp` is the local tree decomposition of the private graph with `boundary` contained in
  `decomp.bag localBag`, and `baseBag` is a bag of the base decomposition containing `boundary`. -/
structure PrivateAttachment where
  /-- The interior vertices `P_i` of the private graph. -/
  interior : Finset ℕ
  /-- The boundary vertices `T_i` of the private graph. -/
  boundary : Finset ℕ
  /-- The local tree decomposition of the private graph on `interior ∪ boundary`. -/
  decomp : TreeDecomp
  /-- Node index of a bag of `decomp` containing `boundary`. -/
  localBag : ℕ
  /-- Node index of a bag of the base decomposition containing `boundary`. -/
  baseBag : ℕ

/-- Attach a list of private decompositions one by one to a base decomposition `D₀`. Each node of
`D₀` retains its original index `0, …, D₀.k - 1`. -/
def attachPrivateRaw (D₀ : TreeDecomp) (atts : List PrivateAttachment) : TreeDecomp :=
  atts.foldl (fun D a => TreeDecomp.attachOne D a.decomp a.baseBag a.localBag) D₀

/-- Attach private graphs to `D₀` for graph `G`, returning `TreeDecomp.empty` when `G.n = 0`
(Section 4: "For the empty graph use a single empty bag"). -/
def attachPrivate (G : Graph) (D₀ : TreeDecomp) (atts : List PrivateAttachment) : TreeDecomp :=
  if G.n = 0 then TreeDecomp.empty else attachPrivateRaw D₀ atts

/-- Single-step lemma: attaching one private decomposition `D₂` on `P ∪ T` to a decomposition `D₁`
on `V₁` along a single edge joining `u : Fin D₁.k` to `v : Fin D₂.k` (where `T` lies in both bags
and `P` is disjoint from `V₁`) yields a valid decomposition on `V₁ ∪ P` covering `E₁ ++ E₂`. -/
private lemma attachOne_isTreeDecompositionOnRaw
    {V₁ P T : Finset ℕ} {E₁ E₂ : List (ℕ × ℕ)} {D₁ D₂ : TreeDecomp}
    (hD₁ : D₁.IsTreeDecompositionOnRaw V₁ E₁)
    (hD₂ : D₂.IsTreeDecompositionOnRaw (P ∪ T) E₂)
    (hP_disj : Disjoint P V₁)
    (hT_sub : T ⊆ V₁)
    (u : Fin D₁.k) (v : Fin D₂.k)
    (hTu : T ⊆ D₁.bag u.1) (hTv : T ⊆ D₂.bag v.1) :
    let D := TreeDecomp.attachOne D₁ D₂ u.1 v.1
    D.IsTreeDecompositionOnRaw (V₁ ∪ P) (E₁ ++ E₂) ∧
    (∀ s t : Fin D.k, D.tree.Adj s t →
      (∃ s' t' : Fin D₁.k, D₁.tree.Adj s' t' ∧
        D.bag s.1 ∩ D.bag t.1 = D₁.bag s'.1 ∩ D₁.bag t'.1) ∨
      (∃ s' t' : Fin D₂.k, D₂.tree.Adj s' t' ∧
        D.bag s.1 ∩ D.bag t.1 = D₂.bag s'.1 ∩ D₂.bag t'.1) ∨
      D.bag s.1 ∩ D.bag t.1 = T) := by
  let D := TreeDecomp.attachOne D₁ D₂ u.1 v.1
  have hvalid := TreeDecomp.attachOne_treeEdges_valid hD₁.1 hD₂.1 u v
  have hnodup := TreeDecomp.attachOne_treeEdges_nodup hD₁.1 hD₂.1 hD₁.2.1 hD₂.2.1 u v
  have hisTree := TreeDecomp.attachOne_isTree hD₁.1 hD₂.1 hD₁.2.2.1 hD₂.2.2.1 u v
  have hjoin_adhesion : D₁.bag u.1 ∩ D₂.bag v.1 = T := by
    ext x
    simp only [Finset.mem_inter]
    constructor
    · rintro ⟨hx1, hx2⟩
      have hxV₁ : x ∈ V₁ := hD₁.2.2.2.1 u x hx1
      have hxPT : x ∈ P ∪ T := hD₂.2.2.2.1 v x hx2
      rcases Finset.mem_union.mp hxPT with hxP | hxT
      · exact absurd hxV₁ (Finset.disjoint_left.mp hP_disj hxP)
      · exact hxT
    · intro hxT
      exact ⟨hTu hxT, hTv hxT⟩
  have hTD : D.IsTreeDecompositionOnRaw (V₁ ∪ P) (E₁ ++ E₂) := by
    refine ⟨hvalid, hnodup, hisTree, ?_, ?_, ?_, ?_⟩
    · -- Bag vertices lie in `V₁ ∪ P`.
      intro t x hx
      by_cases ht : t.1 < D₁.k
      · rw [TreeDecomp.attachOne_bag_left D₁ D₂ u.1 v.1 ht] at hx
        exact Finset.mem_union_left P (hD₁.2.2.2.1 ⟨t.1, ht⟩ x hx)
      · have hge : D₁.k ≤ t.1 := Nat.le_of_not_lt ht
        rw [TreeDecomp.attachOne_bag_right D₁ D₂ u.1 v.1 hge] at hx
        have hlt : t.1 - D₁.k < D₂.k := TreeDecomp.attachOne_sub_lt t hge
        have hxPT := hD₂.2.2.2.1 ⟨t.1 - D₁.k, hlt⟩ x hx
        rcases Finset.mem_union.mp hxPT with hxP | hxT
        · exact Finset.mem_union_right V₁ hxP
        · exact Finset.mem_union_left P (hT_sub hxT)
    · -- Every vertex in `V₁ ∪ P` appears in some bag.
      intro x hx
      rcases Finset.mem_union.mp hx with hx1 | hxP
      · obtain ⟨t, ht⟩ := hD₁.2.2.2.2.1 x hx1
        refine ⟨TreeDecomp.attachLeft D₁ D₂ u.1 v.1 t, ?_⟩
        show x ∈ (TreeDecomp.attachOne D₁ D₂ u.1 v.1).bag t.1
        rw [TreeDecomp.attachOne_bag_left D₁ D₂ u.1 v.1 t.2]
        exact ht
      · obtain ⟨t, ht⟩ := hD₂.2.2.2.2.1 x (Finset.mem_union_left T hxP)
        refine ⟨TreeDecomp.attachRight D₁ D₂ u.1 v.1 t, ?_⟩
        show x ∈ (TreeDecomp.attachOne D₁ D₂ u.1 v.1).bag (t.1 + D₁.k)
        rw [TreeDecomp.attachOne_bag_right D₁ D₂ u.1 v.1 (by omega)]
        simpa using ht
    · -- Every edge in `E₁ ++ E₂` is covered.
      intro e he
      rcases List.mem_append.mp he with he1 | he2
      · obtain ⟨t, ht1, ht2⟩ := hD₁.2.2.2.2.2.1 e he1
        refine ⟨TreeDecomp.attachLeft D₁ D₂ u.1 v.1 t, ?_, ?_⟩
        · show e.1 ∈ (TreeDecomp.attachOne D₁ D₂ u.1 v.1).bag t.1
          rw [TreeDecomp.attachOne_bag_left D₁ D₂ u.1 v.1 t.2]; exact ht1
        · show e.2 ∈ (TreeDecomp.attachOne D₁ D₂ u.1 v.1).bag t.1
          rw [TreeDecomp.attachOne_bag_left D₁ D₂ u.1 v.1 t.2]; exact ht2
      · obtain ⟨t, ht1, ht2⟩ := hD₂.2.2.2.2.2.1 e he2
        refine ⟨TreeDecomp.attachRight D₁ D₂ u.1 v.1 t, ?_, ?_⟩
        · show e.1 ∈ (TreeDecomp.attachOne D₁ D₂ u.1 v.1).bag (t.1 + D₁.k)
          rw [TreeDecomp.attachOne_bag_right D₁ D₂ u.1 v.1 (by omega)]; simpa using ht1
        · show e.2 ∈ (TreeDecomp.attachOne D₁ D₂ u.1 v.1).bag (t.1 + D₁.k)
          rw [TreeDecomp.attachOne_bag_right D₁ D₂ u.1 v.1 (by omega)]; simpa using ht2
    · -- Connected occurrence subtrees.
      intro x hx
      let O := {t : Fin D.k | x ∈ D.bag t}
      let fL : (D₁.tree.induce {t : Fin D₁.k | x ∈ D₁.bag t}) →g (D.tree.induce O) :=
        ⟨fun z => ⟨TreeDecomp.attachLeft D₁ D₂ u.1 v.1 z.1, by
            show x ∈ (TreeDecomp.attachOne D₁ D₂ u.1 v.1).bag z.1.1
            rw [TreeDecomp.attachOne_bag_left D₁ D₂ u.1 v.1 z.1.2]; exact z.2⟩,
         fun h => TreeDecomp.attachOne_adj_left h⟩
      let fR : (D₂.tree.induce {t : Fin D₂.k | x ∈ D₂.bag t}) →g (D.tree.induce O) :=
        ⟨fun z => ⟨TreeDecomp.attachRight D₁ D₂ u.1 v.1 z.1, by
            show x ∈ (TreeDecomp.attachOne D₁ D₂ u.1 v.1).bag (z.1.1 + D₁.k)
            rw [TreeDecomp.attachOne_bag_right D₁ D₂ u.1 v.1 (by omega), Nat.add_sub_cancel]
            exact z.2⟩,
         fun h => TreeDecomp.attachOne_adj_right h⟩
      by_cases hxT : x ∈ T
      · -- Boundary vertex: connected across the join edge `(u, v)`.
        have huO : x ∈ D.bag (TreeDecomp.attachLeft D₁ D₂ u.1 v.1 u).1 := by
          show x ∈ (TreeDecomp.attachOne D₁ D₂ u.1 v.1).bag u.1
          rw [TreeDecomp.attachOne_bag_left D₁ D₂ u.1 v.1 u.2]; exact hTu hxT
        have hvO : x ∈ D.bag (TreeDecomp.attachRight D₁ D₂ u.1 v.1 v).1 := by
          show x ∈ (TreeDecomp.attachOne D₁ D₂ u.1 v.1).bag (v.1 + D₁.k)
          rw [TreeDecomp.attachOne_bag_right D₁ D₂ u.1 v.1 (by omega)]; simpa using hTv hxT
        have hconn₁ := hD₁.2.2.2.2.2.2 x (hT_sub hxT)
        have hconn₂ := hD₂.2.2.2.2.2.2 x (Finset.mem_union_right P hxT)
        let uO : O := ⟨TreeDecomp.attachLeft D₁ D₂ u.1 v.1 u, huO⟩
        let vO : O := ⟨TreeDecomp.attachRight D₁ D₂ u.1 v.1 v, hvO⟩
        have huv : (D.tree.induce O).Adj uO vO := TreeDecomp.attachOne_adj_join u v
        have htoU : ∀ z : O, (D.tree.induce O).Reachable z uO := fun ⟨t, ht⟩ => by
          by_cases hlt : t.1 < D₁.k
          · have ht₁ : x ∈ D₁.bag t.1 := by
              have ht' : x ∈ (TreeDecomp.attachOne D₁ D₂ u.1 v.1).bag t.1 := ht
              rw [TreeDecomp.attachOne_bag_left D₁ D₂ u.1 v.1 hlt] at ht'; exact ht'
            exact (hconn₁.preconnected ⟨⟨t.1, hlt⟩, ht₁⟩ ⟨u, hTu hxT⟩).map fL
          · have hge : D₁.k ≤ t.1 := Nat.le_of_not_lt hlt
            have hlt₂ : t.1 - D₁.k < D₂.k := TreeDecomp.attachOne_sub_lt t hge
            have ht₂ : x ∈ D₂.bag (t.1 - D₁.k) := by
              have ht' : x ∈ (TreeDecomp.attachOne D₁ D₂ u.1 v.1).bag t.1 := ht
              rw [TreeDecomp.attachOne_bag_right D₁ D₂ u.1 v.1 hge] at ht'; exact ht'
            have hr := (hconn₂.preconnected ⟨⟨t.1 - D₁.k, hlt₂⟩, ht₂⟩ ⟨v, hTv hxT⟩).map fR
            have hzEq : fR ⟨⟨t.1 - D₁.k, hlt₂⟩, ht₂⟩ = ⟨t, ht⟩ := by
              apply Subtype.ext; apply Fin.ext; simp [fR, TreeDecomp.attachRight]; omega
            rw [hzEq] at hr
            exact hr.trans (SimpleGraph.Adj.reachable huv.symm)
        have : Nonempty O := ⟨uO⟩
        exact ⟨fun a b => (htoU a).trans (htoU b).symm⟩
      · rcases Finset.mem_union.mp hx with hx1 | hxP
        · -- Non-boundary base vertex: appears only in `D₁`.
          have hx_not_P : x ∉ P := Finset.disjoint_right.mp hP_disj hx1
          have hconn₁ := hD₁.2.2.2.2.2.2 x hx1
          obtain ⟨⟨t₀, ht₀⟩⟩ := hconn₁.nonempty
          have : Nonempty O := ⟨fL ⟨t₀, ht₀⟩⟩
          refine ⟨?_⟩
          intro ⟨t₁, ht₁⟩ ⟨t₂, ht₂⟩
          have hlt₁ : t₁.1 < D₁.k := by
            by_contra hge
            have hge' := Nat.le_of_not_lt hge
            have ht₁' : x ∈ (TreeDecomp.attachOne D₁ D₂ u.1 v.1).bag t₁.1 := ht₁
            rw [TreeDecomp.attachOne_bag_right D₁ D₂ u.1 v.1 hge'] at ht₁'
            have hlt' : t₁.1 - D₁.k < D₂.k := TreeDecomp.attachOne_sub_lt t₁ hge'
            rcases Finset.mem_union.mp (hD₂.2.2.2.1 ⟨t₁.1 - D₁.k, hlt'⟩ x ht₁') with hP | hT
            · exact hx_not_P hP
            · exact hxT hT
          have hlt₂ : t₂.1 < D₁.k := by
            by_contra hge
            have hge' := Nat.le_of_not_lt hge
            have ht₂' : x ∈ (TreeDecomp.attachOne D₁ D₂ u.1 v.1).bag t₂.1 := ht₂
            rw [TreeDecomp.attachOne_bag_right D₁ D₂ u.1 v.1 hge'] at ht₂'
            have hlt' : t₂.1 - D₁.k < D₂.k := TreeDecomp.attachOne_sub_lt t₂ hge'
            rcases Finset.mem_union.mp (hD₂.2.2.2.1 ⟨t₂.1 - D₁.k, hlt'⟩ x ht₂') with hP | hT
            · exact hx_not_P hP
            · exact hxT hT
          have ht₁' : x ∈ D₁.bag t₁.1 := by
            have h : x ∈ (TreeDecomp.attachOne D₁ D₂ u.1 v.1).bag t₁.1 := ht₁
            rw [TreeDecomp.attachOne_bag_left D₁ D₂ u.1 v.1 hlt₁] at h; exact h
          have ht₂' : x ∈ D₁.bag t₂.1 := by
            have h : x ∈ (TreeDecomp.attachOne D₁ D₂ u.1 v.1).bag t₂.1 := ht₂
            rw [TreeDecomp.attachOne_bag_left D₁ D₂ u.1 v.1 hlt₂] at h; exact h
          exact (hconn₁.preconnected ⟨⟨t₁.1, hlt₁⟩, ht₁'⟩ ⟨⟨t₂.1, hlt₂⟩, ht₂'⟩).map fL
        · -- Interior vertex: appears only in `D₂`.
          have hx_not_V₁ : x ∉ V₁ := Finset.disjoint_left.mp hP_disj hxP
          have hconn₂ := hD₂.2.2.2.2.2.2 x (Finset.mem_union_left T hxP)
          obtain ⟨⟨t₀, ht₀⟩⟩ := hconn₂.nonempty
          have : Nonempty O := ⟨fR ⟨t₀, ht₀⟩⟩
          refine ⟨?_⟩
          intro ⟨t₁, ht₁⟩ ⟨t₂, ht₂⟩
          have hge₁ : D₁.k ≤ t₁.1 := by
            by_contra hlt
            have hlt' := Nat.lt_of_not_ge hlt
            have h : x ∈ (TreeDecomp.attachOne D₁ D₂ u.1 v.1).bag t₁.1 := ht₁
            rw [TreeDecomp.attachOne_bag_left D₁ D₂ u.1 v.1 hlt'] at h
            exact hx_not_V₁ (hD₁.2.2.2.1 ⟨t₁.1, hlt'⟩ x h)
          have hge₂ : D₁.k ≤ t₂.1 := by
            by_contra hlt
            have hlt' := Nat.lt_of_not_ge hlt
            have h : x ∈ (TreeDecomp.attachOne D₁ D₂ u.1 v.1).bag t₂.1 := ht₂
            rw [TreeDecomp.attachOne_bag_left D₁ D₂ u.1 v.1 hlt'] at h
            exact hx_not_V₁ (hD₁.2.2.2.1 ⟨t₂.1, hlt'⟩ x h)
          have hlt₁ : t₁.1 - D₁.k < D₂.k := TreeDecomp.attachOne_sub_lt t₁ hge₁
          have hlt₂ : t₂.1 - D₁.k < D₂.k := TreeDecomp.attachOne_sub_lt t₂ hge₂
          have ht₁' : x ∈ D₂.bag (t₁.1 - D₁.k) := by
            have h : x ∈ (TreeDecomp.attachOne D₁ D₂ u.1 v.1).bag t₁.1 := ht₁
            rw [TreeDecomp.attachOne_bag_right D₁ D₂ u.1 v.1 hge₁] at h; exact h
          have ht₂' : x ∈ D₂.bag (t₂.1 - D₁.k) := by
            have h : x ∈ (TreeDecomp.attachOne D₁ D₂ u.1 v.1).bag t₂.1 := ht₂
            rw [TreeDecomp.attachOne_bag_right D₁ D₂ u.1 v.1 hge₂] at h; exact h
          have hr := (hconn₂.preconnected ⟨⟨t₁.1 - D₁.k, hlt₁⟩, ht₁'⟩
            ⟨⟨t₂.1 - D₁.k, hlt₂⟩, ht₂'⟩).map fR
          have h1 : fR ⟨⟨t₁.1 - D₁.k, hlt₁⟩, ht₁'⟩ = ⟨t₁, ht₁⟩ := by
            apply Subtype.ext; apply Fin.ext; simp [fR, TreeDecomp.attachRight]; omega
          have h2 : fR ⟨⟨t₂.1 - D₁.k, hlt₂⟩, ht₂'⟩ = ⟨t₂, ht₂⟩ := by
            apply Subtype.ext; apply Fin.ext; simp [fR, TreeDecomp.attachRight]; omega
          rw [h1, h2] at hr
          exact hr
  refine ⟨hTD, ?_⟩
  -- Adhesions of `D` are adhesions of `D₁`, adhesions of `D₂`, or `T`.
  intro s t hadj
  rw [TreeDecomp.attachOne_adj_iff hD₁.1 hD₂.1 u v] at hadj
  rcases hadj with ⟨hs, ht, h⟩ | ⟨hs, ht, h⟩ | ⟨hs, ht⟩ | ⟨hs, ht⟩
  · left
    refine ⟨⟨s.1, hs⟩, ⟨t.1, ht⟩, h, ?_⟩
    rw [TreeDecomp.attachOne_bag_left D₁ D₂ u.1 v.1 hs,
        TreeDecomp.attachOne_bag_left D₁ D₂ u.1 v.1 ht]
  · right; left
    refine ⟨⟨s.1 - D₁.k, TreeDecomp.attachOne_sub_lt s hs⟩,
            ⟨t.1 - D₁.k, TreeDecomp.attachOne_sub_lt t ht⟩, h, ?_⟩
    rw [TreeDecomp.attachOne_bag_right D₁ D₂ u.1 v.1 hs,
        TreeDecomp.attachOne_bag_right D₁ D₂ u.1 v.1 ht]
  · right; right
    rw [hs, ht, TreeDecomp.attachOne_bag_left D₁ D₂ u.1 v.1 u.2,
        TreeDecomp.attachOne_bag_right D₁ D₂ u.1 v.1 (by omega)]
    simpa using hjoin_adhesion
  · right; right
    rw [hs, ht, TreeDecomp.attachOne_bag_right D₁ D₂ u.1 v.1 (by omega),
        TreeDecomp.attachOne_bag_left D₁ D₂ u.1 v.1 u.2, Finset.inter_comm]
    simpa using hjoin_adhesion

/-- Inductive helper for `attachPrivateRaw`: attaching a list of private decompositions to `D_cur`
whose first `D₀.k` bags match `D₀`. -/
private lemma attachPrivateRaw_induct
    {G : Graph} {R : Finset ℕ} {D₀ : TreeDecomp}
    (atts : List PrivateAttachment)
    {Vcur : Finset ℕ} {Ecur : List (ℕ × ℕ)} {Dcur : TreeDecomp}
    (hDcur : Dcur.IsTreeDecompositionOnRaw Vcur Ecur)
    (hR_sub : R ⊆ Vcur)
    (hD₀k : D₀.k ≤ Dcur.k)
    (hD₀_bags : ∀ t < D₀.k, Dcur.bag t = D₀.bag t)
    (h_int_disj_cur : ∀ a ∈ atts, Disjoint a.interior Vcur)
    (h_int_disj : atts.Pairwise fun a b => Disjoint a.interior b.interior)
    (h_bnd_sub : ∀ a ∈ atts, a.boundary ⊆ R)
    (h_local : ∀ a ∈ atts, a.decomp.IsTreeDecompositionOn
      (a.interior ∪ a.boundary) (TreeDecomp.edgesIn G (a.interior ∪ a.boundary)))
    (h_localBag : ∀ a ∈ atts, a.localBag < a.decomp.k ∧ a.boundary ⊆ a.decomp.bag a.localBag)
    (h_baseBag : ∀ a ∈ atts, a.baseBag < D₀.k ∧ a.boundary ⊆ D₀.bag a.baseBag) :
    let D := attachPrivateRaw Dcur atts
    let Vall := Vcur ∪ atts.foldl (fun acc a => acc ∪ a.interior) ∅
    let Eall := Ecur ++ atts.flatMap (fun a => TreeDecomp.edgesIn G (a.interior ∪ a.boundary))
    D.IsTreeDecompositionOnRaw Vall Eall ∧
    (∀ t : Fin D.k,
      (∃ s : Fin Dcur.k, D.bag t.1 = Dcur.bag s.1) ∨
      (∃ a ∈ atts, ∃ s : Fin a.decomp.k, D.bag t.1 = a.decomp.bag s.1)) ∧
    (∀ s t : Fin D.k, D.tree.Adj s t →
      (∃ s' t' : Fin Dcur.k, Dcur.tree.Adj s' t' ∧
        D.bag s.1 ∩ D.bag t.1 = Dcur.bag s'.1 ∩ Dcur.bag t'.1) ∨
      (∃ a ∈ atts, ∃ s' t' : Fin a.decomp.k, a.decomp.tree.Adj s' t' ∧
        D.bag s.1 ∩ D.bag t.1 = a.decomp.bag s'.1 ∩ a.decomp.bag t'.1) ∨
      (∃ a ∈ atts, D.bag s.1 ∩ D.bag t.1 = a.boundary)) := by
  induction atts generalizing Vcur Ecur Dcur with
  | nil =>
    simp only [attachPrivateRaw, List.foldl_nil, Finset.union_empty, List.flatMap_nil,
      List.append_nil]
    refine ⟨hDcur, fun t => Or.inl ⟨t, rfl⟩, fun s t h => Or.inl ⟨s, t, h, rfl⟩⟩
  | cons a rest ih =>
    have ha_disj_cur := h_int_disj_cur a (List.mem_cons_self ..)
    have ha_bnd := h_bnd_sub a (List.mem_cons_self ..)
    have ha_loc := h_local a (List.mem_cons_self ..)
    have ha_locBag := h_localBag a (List.mem_cons_self ..)
    have ha_baseBag := h_baseBag a (List.mem_cons_self ..)
    rw [List.pairwise_cons] at h_int_disj
    rcases h_int_disj with ⟨ha_disj_rest, hrest_disj⟩
    let u : Fin Dcur.k := ⟨a.baseBag, lt_of_lt_of_le ha_baseBag.1 hD₀k⟩
    let v : Fin a.decomp.k := ⟨a.localBag, ha_locBag.1⟩
    have hTu : a.boundary ⊆ Dcur.bag u.1 := by
      rw [hD₀_bags a.baseBag ha_baseBag.1]; exact ha_baseBag.2
    have hstep := attachOne_isTreeDecompositionOnRaw hDcur ha_loc.1 ha_disj_cur
      (ha_bnd.trans hR_sub) u v hTu ha_locBag.2
    let Dnext := TreeDecomp.attachOne Dcur a.decomp a.baseBag a.localBag
    have hfold_union : ∀ (s : Finset ℕ) (l : List PrivateAttachment),
        l.foldl (fun acc b => acc ∪ b.interior) s =
        s ∪ l.foldl (fun acc b => acc ∪ b.interior) ∅ := by
      intro s l
      induction l generalizing s with
      | nil => simp
      | cons b bs ih' =>
        simp only [List.foldl_cons, Finset.empty_union]
        rw [ih' (s ∪ b.interior), ih' b.interior, Finset.union_assoc]
    have hres := ih (Vcur := Vcur ∪ a.interior)
      (Ecur := Ecur ++ TreeDecomp.edgesIn G (a.interior ∪ a.boundary))
      (Dcur := Dnext)
      hstep.1
      (hR_sub.trans Finset.subset_union_left)
      (by rw [TreeDecomp.attachOne_k]; omega)
      (fun t ht => by
        rw [TreeDecomp.attachOne_bag_left Dcur a.decomp a.baseBag a.localBag (lt_of_lt_of_le ht hD₀k)]
        exact hD₀_bags t ht)
      (fun b hb => Finset.disjoint_union_right.mpr
        ⟨h_int_disj_cur b (List.mem_cons_of_mem a hb), (ha_disj_rest b hb).symm⟩)
      hrest_disj
      (fun b hb => h_bnd_sub b (List.mem_cons_of_mem a hb))
      (fun b hb => h_local b (List.mem_cons_of_mem a hb))
      (fun b hb => h_localBag b (List.mem_cons_of_mem a hb))
      (fun b hb => h_baseBag b (List.mem_cons_of_mem a hb))
    rcases hres with ⟨hTD, hbags, hadh⟩
    have hVeq : Vcur ∪ (a :: rest).foldl (fun acc b => acc ∪ b.interior) ∅ =
        (Vcur ∪ a.interior) ∪ rest.foldl (fun acc b => acc ∪ b.interior) ∅ := by
      simp only [List.foldl_cons, Finset.empty_union]
      rw [hfold_union a.interior rest, Finset.union_assoc]
    have hEeq : Ecur ++ (a :: rest).flatMap (fun b => TreeDecomp.edgesIn G (b.interior ∪ b.boundary)) =
        (Ecur ++ TreeDecomp.edgesIn G (a.interior ∪ a.boundary)) ++
          rest.flatMap (fun b => TreeDecomp.edgesIn G (b.interior ∪ b.boundary)) := by
      simp [List.append_assoc]
    dsimp only
    refine ⟨?_, ?_, ?_⟩
    · rw [hVeq, hEeq]
      exact hTD
    · intro t
      rcases hbags t with ⟨s, hs⟩ | ⟨b, hb, s, hs⟩
      · by_cases hlt : s.1 < Dcur.k
        · left
          refine ⟨⟨s.1, hlt⟩, ?_⟩
          rw [show (attachPrivateRaw Dcur (a :: rest)).bag t.1 = Dnext.bag s.1 from hs]
          exact TreeDecomp.attachOne_bag_left Dcur a.decomp a.baseBag a.localBag hlt
        · right
          have hge : Dcur.k ≤ s.1 := Nat.le_of_not_lt hlt
          have hlt2 : s.1 - Dcur.k < a.decomp.k := TreeDecomp.attachOne_sub_lt s hge
          refine ⟨a, List.mem_cons_self .., ⟨s.1 - Dcur.k, hlt2⟩, ?_⟩
          rw [show (attachPrivateRaw Dcur (a :: rest)).bag t.1 = Dnext.bag s.1 from hs]
          exact TreeDecomp.attachOne_bag_right Dcur a.decomp a.baseBag a.localBag hge
      · exact Or.inr ⟨b, List.mem_cons_of_mem a hb, s, hs⟩
    · intro s t hst
      rcases hadh s t hst with ⟨s', t', hadj', heq'⟩ | ⟨b, hb, s', t', hadj', heq'⟩ | ⟨b, hb, heq'⟩
      · rcases hstep.2 s' t' hadj' with
            ⟨s'', t'', hadj'', heq''⟩ | ⟨s'', t'', hadj'', heq''⟩ | heq''
        · exact Or.inl ⟨s'', t'', hadj'', heq'.trans heq''⟩
        · exact Or.inr (Or.inl ⟨a, List.mem_cons_self .., s'', t'', hadj'', heq'.trans heq''⟩)
        · exact Or.inr (Or.inr ⟨a, List.mem_cons_self .., heq'.trans heq''⟩)
      · exact Or.inr (Or.inl ⟨b, List.mem_cons_of_mem a hb, s', t', hadj', heq'⟩)
      · exact Or.inr (Or.inr ⟨b, List.mem_cons_of_mem a hb, heq'⟩)

/-- **Attaching private graphs** (Section 11; used in Lemma 9.2).

Given a base tree decomposition `D₀` of the induced subgraph of `G` on `R ⊆ V(G)` and a list of
private graphs (`PrivateAttachment`) such that:
* the interiors `P_i` are pairwise disjoint and disjoint from `R`, and together with `R` cover `V(G)`;
* each boundary `T_i` is contained in `R`;
* every edge of `G` with an end in `P_i` has its other end in `P_i ∪ T_i` (no edges between distinct
  private interiors and no edges from an interior to `R \ T_i`);
* each private graph has a local tree decomposition on `P_i ∪ T_i` with `T_i` inside `localBag`,
  and a base bag `baseBag` of `D₀` containing `T_i`,

joining each `localBag` to its `baseBag` produces a tree decomposition `D` of the whole graph `G`
whose bags are those of `D₀` and the local decompositions (or a single empty bag when `G.n = 0`,
per Section 4), and whose adhesions are those of `D₀`, those of the local decompositions, and the
boundaries `T_i`. -/
theorem attach_private
    {G : Graph} {R : Finset ℕ} {D₀ : TreeDecomp} {atts : List PrivateAttachment}
    (hG : G.IsValid)
    (hD₀ : D₀.IsTreeDecompositionOn R (TreeDecomp.edgesIn G R))
    (hR_sub : ∀ v ∈ R, v < G.n)
    (h_cover : ∀ v < G.n, v ∈ R ∨ ∃ a ∈ atts, v ∈ a.interior)
    (h_int_sub : ∀ a ∈ atts, ∀ v ∈ a.interior, v < G.n)
    (h_int_disj_base : ∀ a ∈ atts, Disjoint a.interior R)
    (h_int_disj : atts.Pairwise fun a b => Disjoint a.interior b.interior)
    (h_bnd_sub : ∀ a ∈ atts, a.boundary ⊆ R)
    (h_no_cross : ∀ a ∈ atts, ∀ e ∈ G.edges,
      (e.1 ∈ a.interior → e.2 ∈ a.interior ∪ a.boundary) ∧
      (e.2 ∈ a.interior → e.1 ∈ a.interior ∪ a.boundary))
    (h_local : ∀ a ∈ atts, a.decomp.IsTreeDecompositionOn
      (a.interior ∪ a.boundary) (TreeDecomp.edgesIn G (a.interior ∪ a.boundary)))
    (h_localBag : ∀ a ∈ atts, a.localBag < a.decomp.k ∧ a.boundary ⊆ a.decomp.bag a.localBag)
    (h_baseBag : ∀ a ∈ atts, a.baseBag < D₀.k ∧ a.boundary ⊆ D₀.bag a.baseBag) :
    let D := attachPrivate G D₀ atts
    D.IsTreeDecomposition G ∧
    (G.n = 0 → D = TreeDecomp.empty) ∧
    (∀ t : Fin D.k, D.bag t.1 = ∅ ∨
      (∃ s : Fin D₀.k, D.bag t.1 = D₀.bag s.1) ∨
      (∃ a ∈ atts, ∃ s : Fin a.decomp.k, D.bag t.1 = a.decomp.bag s.1)) ∧
    (∀ s t : Fin D.k, D.tree.Adj s t →
      (∃ s' t' : Fin D₀.k, D₀.tree.Adj s' t' ∧
        D.bag s.1 ∩ D.bag t.1 = D₀.bag s'.1 ∩ D₀.bag t'.1) ∨
      (∃ a ∈ atts, ∃ s' t' : Fin a.decomp.k, a.decomp.tree.Adj s' t' ∧
        D.bag s.1 ∩ D.bag t.1 = a.decomp.bag s'.1 ∩ a.decomp.bag t'.1) ∨
      (∃ a ∈ atts, D.bag s.1 ∩ D.bag t.1 = a.boundary)) := by
  dsimp only
  by_cases hn : G.n = 0
  · have hE : G.edges = [] := by
      cases h : G.edges with
      | nil => rfl
      | cons e es =>
        have := (hG e (h ▸ List.mem_cons_self ..)).1
        omega
    have hEq : attachPrivate G D₀ atts = TreeDecomp.empty := by simp [attachPrivate, hn]
    generalize attachPrivate G D₀ atts = D at hEq ⊢
    subst hEq
    refine ⟨TreeDecomp.empty_isTreeDecomposition hn hE, fun _ => rfl,
      fun t => Or.inl (TreeDecomp.empty_bag t.1), ?_⟩
    intro s t hadj
    exfalso
    rcases hadj with ⟨_, e, he, _⟩
    simp [TreeDecomp.empty] at he
  · have hEq : attachPrivate G D₀ atts = attachPrivateRaw D₀ atts := by simp [attachPrivate, hn]
    generalize attachPrivate G D₀ atts = D at hEq ⊢
    subst hEq
    have hraw := attachPrivateRaw_induct atts hD₀.1 (Finset.Subset.refl R) (le_refl _)
      (fun _ _ => rfl) h_int_disj_base h_int_disj h_bnd_sub h_local h_localBag h_baseBag
    rcases hraw with ⟨hTDraw, hbags, hadh⟩
    have hmem_foldl : ∀ (s : Finset ℕ) (l : List PrivateAttachment) (v : ℕ),
        v ∈ l.foldl (fun acc a => acc ∪ a.interior) s ↔ v ∈ s ∨ ∃ a ∈ l, v ∈ a.interior := by
      intro s l v
      induction l generalizing s with
      | nil => simp
      | cons a rest ih =>
        simp only [List.foldl_cons, List.mem_cons]
        rw [ih (s ∪ a.interior), Finset.mem_union]
        constructor
        · rintro ((hs | ha) | ⟨b, hb, hvb⟩)
          · exact Or.inl hs
          · exact Or.inr ⟨a, Or.inl rfl, ha⟩
          · exact Or.inr ⟨b, Or.inr hb, hvb⟩
        · rintro (hs | ⟨b, rfl | hb, hvb⟩)
          · exact Or.inl (Or.inl hs)
          · exact Or.inl (Or.inr hvb)
          · exact Or.inr ⟨b, hb, hvb⟩
    have hVall : R ∪ atts.foldl (fun acc a => acc ∪ a.interior) ∅ = Finset.range G.n := by
      ext v
      simp only [Finset.mem_union, hmem_foldl, Finset.notMem_empty, false_or, Finset.mem_range]
      constructor
      · rintro (hv | ⟨a, ha, hv⟩)
        · exact hR_sub v hv
        · exact h_int_sub a ha v hv
      · exact h_cover v
    have hTD : (attachPrivateRaw D₀ atts).IsTreeDecomposition G := by
      apply TreeDecomp.isTreeDecompositionOn_iff_isTreeDecomposition.mp
      refine ⟨⟨hTDraw.1, hTDraw.2.1, hTDraw.2.2.1, ?_, ?_, ?_, ?_⟩, ?_⟩
      · intro t v hv; rw [← hVall]; exact hTDraw.2.2.2.1 t v hv
      · intro v hv; rw [← hVall] at hv; exact hTDraw.2.2.2.2.1 v hv
      · -- Every edge of `G` belongs to `edgesIn G R` or to `edgesIn G (a.interior ∪ a.boundary)`.
        intro e he
        obtain ⟨h1, h2⟩ := hG e he
        have he_in : e ∈ TreeDecomp.edgesIn G R ++
            atts.flatMap (fun a => TreeDecomp.edgesIn G (a.interior ∪ a.boundary)) := by
          rw [List.mem_append, List.mem_flatMap]
          rcases h_cover e.1 h1 with h1R | ⟨a, ha, h1a⟩
          · rcases h_cover e.2 h2 with h2R | ⟨a, ha, h2a⟩
            · left; exact TreeDecomp.mem_edgesIn.mpr ⟨he, h1R, h2R⟩
            · right
              refine ⟨a, ha, TreeDecomp.mem_edgesIn.mpr ⟨he, ?_, Finset.mem_union_left _ h2a⟩⟩
              exact (h_no_cross a ha e he).2 h2a
          · right
            refine ⟨a, ha, TreeDecomp.mem_edgesIn.mpr ⟨he, Finset.mem_union_left _ h1a, ?_⟩⟩
            exact (h_no_cross a ha e he).1 h1a
        exact hTDraw.2.2.2.2.2.1 e he_in
      · intro v hv; rw [← hVall] at hv; exact hTDraw.2.2.2.2.2.2 v hv
      · intro hrange
        have : G.n = 0 := by simpa using hrange
        exact absurd this hn
    refine ⟨hTD, fun h => absurd h hn, fun t => Or.inr (hbags t), hadh⟩

end MinorDecomp
