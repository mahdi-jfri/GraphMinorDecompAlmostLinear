module

public import MinorDecomp.Lean.SmallLeanHalf
public import MinorDecomp.Lean.SmallLeanStore
import MinorDecomp.Drivers.GrowCorrect
import MinorDecomp.Wram.FastArithHook

/-!
# The refined tree decomposition (Korhonen, Lemmas 15.25 and 15.26)

Korhonen's refinement of a tree decomposition `𝒯 = (T, bag)` along a
minimal non-`k`-lean-witness `(C₁, C₂, t₁, t₂)` with `S = C₁ ∩ C₂` has three steps.

1. The halves `𝒯¹`, `𝒯²` (`halfBag`): `T` rooted at `t₂` with the bags `bag¹`, and `T` rooted at
   `t₁` with the bags `bag²`.
2. The pre-refinement `𝒯'`: the two halves and a new node `r` with the bag `S`,
   joined to the roots `t₂` of `𝒯¹` and `t₁` of `𝒯²`.
3. Lemma 15.26 (`lem:leansimplifydecomp`) with the node `r`: contract the nodes whose bags lie in
   the bags of their parents, until `r` is the only node whose bag lies in `S`.

This file builds the result of step 3 directly. The nodes of `𝒯'` are numbered `0, …, K - 1`
(the half `𝒯¹`), `K, …, 2K - 1` (the half `𝒯²`) and `2K` (the node `r`), where `K = |V(T)|`.
The bags of `𝒯'` are `RfData.bag'`, and their depths below `r` are `RfData.depth`. A node is
kept (`RfData.Kept`) when it is `r` or its bag does not lie in `S`. Every bag that lies in `S`
lies in the bag of its parent (`S ⊆ bag¹(t₂)`, and the vertices of `S` go up toward the root), so
contracting all the other nodes is one instance of the process of Lemma 15.26. In the result, the
parent of a kept node is its nearest kept strict ancestor (`RfData.par`), and the kept nodes are
listed by depth (`RfData.ord`), so that each parent comes before its children. The result is
`RfData.out`.

The main results, for a minimal witness in the sense of Lemma 15.22 (`IsLocMinWit`):

* `RfData.out_isTreeDecomposition`: the result is a tree decomposition of `G` (Lemma 15.26).
  The vertices of `S` go up to `r` (`halfBag_up`), and inside a half the
  result keeps every edge of `T` between nodes that contain a given vertex (`out_conn_half`).
* `RfData.out_adhesion`: its adhesions have fewer than `k` vertices (Lemma 15.24).
* `RfData.out_leanPot_lt`: its potential `Φ` is smaller (Lemma 15.31).
* `refine_step_td` puts the three together for the witness of Lemma 15.22.
-/

@[expose] public section

open Finset

namespace MinorDecomp

/-! ## Paths in a tree -/

section TreePath

variable {V : Type*} {T : SimpleGraph V}

/-- In a tree, a node `b` with `dist(a, b) + dist(b, c) = dist(a, c)` lies on every path from `a`
to `c`: a shortest walk through `b` is a path, and the path is unique. -/
lemma mem_path_of_dist_add (hT : T.IsTree) {a b c : V} (h : T.dist a b + T.dist b c = T.dist a c)
    {P : T.Walk a c} (hP : P.IsPath) : b ∈ P.support := by
  obtain ⟨p, hp⟩ := (hT.connected a b).exists_walk_length_eq_dist
  obtain ⟨q, hq⟩ := (hT.connected b c).exists_walk_length_eq_dist
  have hpq : (p.append q).IsPath := (p.append q).isPath_of_length_eq_dist (by
    rw [SimpleGraph.Walk.length_append, hp, hq, h])
  have e : p.append q = P := (hT.existsUnique_path a c).unique hpq hP
  rw [← e, SimpleGraph.Walk.mem_support_append_iff]
  exact Or.inr q.start_mem_support

/-- In a tree, two nodes on a path from `a` at the same distance from `a` are equal. -/
lemma eq_of_mem_path_of_dist_eq (hT : T.IsTree) {a c b b' : V} {P : T.Walk a c} (hP : P.IsPath)
    (hb : b ∈ P.support) (hb' : b' ∈ P.support) (h : T.dist a b = T.dist a b') : b = b' := by
  classical
  have e1 := P.getVert_length_takeUntil hb
  have e2 := P.getVert_length_takeUntil hb'
  have l1 := path_length_eq_dist hT (hP.takeUntil hb)
  have l2 := path_length_eq_dist hT (hP.takeUntil hb')
  rw [← e1, ← e2, l1, l2, h]

/-- A vertex on a walk inside an induced subgraph lies in the induced set. -/
private lemma mem_of_mem_support_map_induce' {U : Set V} {a b : U} (w : (T.induce U).Walk a b)
    {z : V} (hz : z ∈ (w.map (SimpleGraph.Embedding.induce U).toHom).support) : z ∈ U := by
  induction w with
  | nil =>
    simp only [SimpleGraph.Walk.map_nil, SimpleGraph.Walk.support_nil, List.mem_singleton] at hz
    subst hz; exact Subtype.coe_prop _
  | cons _ _ ih =>
    simp only [SimpleGraph.Walk.map_cons, SimpleGraph.Walk.support_cons, List.mem_cons] at hz
    rcases hz with rfl | hz'
    · exact Subtype.coe_prop _
    · exact ih hz'

/-- In a tree, if `a` and `c` lie in a set `U` that induces a connected subgraph, then the path
from `a` to `c` lies in `U`. -/
lemma mem_of_mem_path_of_connected (hT : T.IsTree) {U : Set V}
    (hU : (T.induce U).Connected) {a c : V} (ha : a ∈ U) (hc : c ∈ U) {P : T.Walk a c}
    (hP : P.IsPath) {z : V} (hz : z ∈ P.support) : z ∈ U := by
  classical
  obtain ⟨w⟩ := hU.preconnected ⟨a, ha⟩ ⟨c, hc⟩
  obtain ⟨w', hw'⟩ : ∃ w' : T.Walk a c, w' = w.map (SimpleGraph.Embedding.induce U).toHom :=
    ⟨_, rfl⟩
  have hsub : ∀ y ∈ w'.support, y ∈ U := by
    intro y hy
    rw [hw'] at hy
    exact mem_of_mem_support_map_induce' w hy
  have e : w'.bypass = P := (hT.existsUnique_path a c).unique w'.bypass_isPath hP
  exact hsub z (w'.support_bypass_subset_support (e ▸ hz))

/-- In a tree rooted at `ρ`, let `t'` be the neighbour of `t` toward `ρ`. A node `j ≠ t` on the
path from `t` to `ρ` that is at least as far from `ρ` as `t'` is `t'`. -/
lemma eq_of_parent (hT : T.IsTree) {ρ t t' j : V} (hadj : T.Adj t t')
    (hcl : T.dist t' ρ < T.dist t ρ) (hj : T.dist t ρ = T.dist t j + T.dist j ρ) (hjt : j ≠ t)
    (hge : T.dist t' ρ ≤ T.dist j ρ) : j = t' := by
  have h1 : T.dist t t' = 1 := SimpleGraph.dist_eq_one_iff_adj.mpr hadj
  have h2 : T.dist t ρ = T.dist t' ρ + 1 := by
    have e1 : T.dist t ρ = T.dist ρ t := SimpleGraph.dist_comm
    have e2 : T.dist t' ρ = T.dist ρ t' := SimpleGraph.dist_comm
    rcases hT.dist_eq_dist_add_one_of_adj ρ hadj with h | h <;> wr_omega
  have hpos : 0 < T.dist t j :=
    SimpleGraph.Connected.pos_dist_of_ne hT.connected (Ne.symm hjt)
  obtain ⟨P, hP, -⟩ := hT.existsUnique_path t ρ
  have hjP := mem_path_of_dist_add hT hj.symm hP
  have ht'P := mem_path_of_dist_add hT (by wr_omega : T.dist t t' + T.dist t' ρ = T.dist t ρ) hP
  exact eq_of_mem_path_of_dist_eq hT hP hjP ht'P (by wr_omega)

end TreePath

/-- **Lemma 15.23**, the upward part: a vertex of `S` that lies in a half bag lies in the half
bags of all nodes on the way to the root. The nodes that contain it induce a connected subgraph
that contains the root (`halfBag_conn`, `sep_subset_halfBag_root`), so it contains the path. -/
lemma halfBag_up {G : Graph} {D : AbsTD G} {Ca Cb : Finset ℕ} (hsep : G.IsSeparation Ca Cb)
    {ρ i j : Fin D.k} {v : ℕ} (hvS : v ∈ Ca ∩ Cb) (hi : v ∈ halfBag D Ca Cb ρ i)
    (hij : D.tree.dist i ρ = D.tree.dist i j + D.tree.dist j ρ) : v ∈ halfBag D Ca Cb ρ j := by
  have hU := halfBag_conn D hsep ρ (Finset.mem_inter.mp hvS).1
  have hρ : v ∈ halfBag D Ca Cb ρ ρ := sep_subset_halfBag_root D Ca Cb ρ hvS
  obtain ⟨P, hP, -⟩ := D.isTree.existsUnique_path i ρ
  exact mem_of_mem_path_of_connected D.isTree hU (U := {t | v ∈ halfBag D Ca Cb ρ t}) hi hρ hP
    (mem_path_of_dist_add D.isTree hij.symm hP)


/-- **Lemma 15.24** for two nodes on a path: the half bags of two distinct nodes share fewer
than `h` vertices when every adhesion of `D` has fewer than `h`. A vertex in both lies in the
half bags of the whole path between them (`halfBag_conn`), so in the half bag of the first step
`q` of the path, and `halfBag_adhesion_le_loc` bounds the adhesion on the edge to `q`. -/
lemma halfBag_inter_card_lt {G : Graph} (hG : G.IsValid) {D : AbsTD G} {h : ℕ}
    {C₁ C₂ : Finset ℕ} {t₁ t₂ : Fin D.k} (hmin : IsLocMinWit D h C₁ C₂ t₁ t₂)
    (hadh : ∀ s t : Fin D.k, D.tree.Adj s t → (D.bag s ∩ D.bag t).card < h) {i j : Fin D.k}
    (hne : i ≠ j) : (halfBag D C₁ C₂ t₂ i ∩ halfBag D C₁ C₂ t₂ j).card < h := by
  obtain ⟨P, hP, -⟩ := D.isTree.existsUnique_path i j
  cases P with
  | nil => exact absurd rfl hne
  | @cons _ q _ hiq P' =>
    have hsub : halfBag D C₁ C₂ t₂ i ∩ halfBag D C₁ C₂ t₂ j ⊆
        halfBag D C₁ C₂ t₂ i ∩ halfBag D C₁ C₂ t₂ q := by
      intro v hv
      have hvi := (Finset.mem_inter.mp hv).1
      have hvj := (Finset.mem_inter.mp hv).2
      have hU := halfBag_conn D hmin.1.1 t₂ (halfBag_subset_C₁ D C₁ C₂ t₂ i hvi)
      have hq : q ∈ (SimpleGraph.Walk.cons hiq P').support := by simp
      exact Finset.mem_inter.mpr ⟨hvi, mem_of_mem_path_of_connected D.isTree hU
        (U := {t | v ∈ halfBag D C₁ C₂ t₂ t}) hvi hvj hP hq⟩
    exact lt_of_le_of_lt ((Finset.card_le_card hsub).trans
      (halfBag_adhesion_le_loc hG hmin hiq)) (hadh i q hiq)


/-- The data of a refinement: a tree decomposition `D` of `G` and two sets and two nodes, which
later form a minimal non-`k`-lean-witness. -/
structure RfData where
  /-- The graph. -/
  G : Graph
  /-- The tree decomposition. -/
  D : TreeDecomp
  hD : D.IsTreeDecomposition G
  /-- The first side of the separation. -/
  C₁ : Finset ℕ
  /-- The second side of the separation. -/
  C₂ : Finset ℕ
  /-- The first node. -/
  t₁ : Fin D.k
  /-- The second node. -/
  t₂ : Fin D.k

namespace RfData

variable (x : RfData)

/-- The decomposition as an `AbsTD`. -/
noncomputable abbrev A : AbsTD x.G := x.D.toAbs x.hD

/-- The separator `S = C₁ ∩ C₂`. -/
abbrev S : Finset ℕ := x.C₁ ∩ x.C₂

/-- The bags of the pre-refinement: `bag¹(t)` at `t < K`, `bag²(t)` at `K + t`, and `S` at
`2K`. -/
noncomputable def bag' (i : ℕ) : Finset ℕ :=
  if h : i < x.D.k then halfBag x.A x.C₁ x.C₂ x.t₂ ⟨i, h⟩
  else if h' : i < x.D.k + x.D.k then
    halfBag x.A x.C₂ x.C₁ x.t₁ ⟨i - x.D.k, by change i - x.D.k < x.D.k; wr_omega⟩
  else x.S

/-- The depth of a node of the pre-refinement below `r = 2K`. -/
noncomputable def depth (i : ℕ) : ℕ :=
  if i < x.D.k then x.D.tdist i x.t₂ + 1
  else if i < x.D.k + x.D.k then x.D.tdist (i - x.D.k) x.t₁ + 1 else 0

/-- `j` is a strict ancestor of `i` in the pre-refinement rooted at `r = 2K`: `j = r`, or both lie
in the same half and `j` lies on the path from `i` to the root of that half. -/
def Anc (j i : ℕ) : Prop :=
  (j = x.D.k + x.D.k ∧ i < x.D.k + x.D.k) ∨
  (i < x.D.k ∧ j < x.D.k ∧ j ≠ i ∧ x.D.tdist i x.t₂ = x.D.tdist i j + x.D.tdist j x.t₂) ∨
  (x.D.k ≤ i ∧ i < x.D.k + x.D.k ∧ x.D.k ≤ j ∧ j < x.D.k + x.D.k ∧ j ≠ i ∧
    x.D.tdist (i - x.D.k) x.t₁ = x.D.tdist (i - x.D.k) (j - x.D.k) + x.D.tdist (j - x.D.k) x.t₁)

/-- A node is kept when it is `r = 2K` or its bag does not lie in `S`. -/
def Kept (i : ℕ) : Prop := i = x.D.k + x.D.k ∨ ¬ x.bag' i ⊆ x.S

noncomputable instance (i : ℕ) : Decidable (x.Kept i) :=
  inferInstanceAs (Decidable (_ ∨ _))

/-- One step of a scan for a node with the property `P` of the greatest weight `g`. -/
def argmaxStep (P : ℕ → Prop) [DecidablePred P] (g : ℕ → ℕ) (b j : ℕ) : ℕ :=
  if P j ∧ g b < g j then j else b

open Classical in
/-- The parent of a kept node in the result: its kept strict ancestor of the greatest depth,
found by a scan over all nodes that starts from `r`. -/
noncomputable def par (i : ℕ) : ℕ :=
  (List.range (x.D.k + x.D.k + 1)).foldl
    (argmaxStep (fun j => x.Anc j i ∧ x.Kept j) x.depth) (x.D.k + x.D.k)

open Classical in
/-- The kept nodes, by depth: first `r`, then the nodes of depth `1`, and so on. -/
noncomputable def ord : List ℕ :=
  (List.range (x.D.k + 1)).flatMap fun d =>
    (List.range (x.D.k + x.D.k + 1)).filter fun i => x.Kept i ∧ x.depth i = d

/-- The bag of a node as a list: the vertices `v < |V(G)|` in it, in order. -/
noncomputable def bagL (i : ℕ) : List ℕ := (List.range x.G.n).filter (· ∈ x.bag' i)

/-- **The refinement**: the kept nodes in the order `ord`, with the bags
`bag'`, and an edge from each node but the first to its parent `par`. -/
noncomputable def out : TreeDecomp :=
  ⟨x.ord.map x.bagL, (x.ord.zipIdx.drop 1).map fun p => (x.ord.idxOf (x.par p.1), p.2)⟩

/-! ## The scan for the parent -/

/-- The scan keeps a node with the property `P` of the greatest weight, starting from `b₀`. -/
lemma foldl_argmax {P : ℕ → Prop} [DecidablePred P] (g : ℕ → ℕ) (L : List ℕ) (b₀ : ℕ) :
    (L.foldl (argmaxStep P g) b₀ = b₀ ∨ P (L.foldl (argmaxStep P g) b₀)) ∧
      g b₀ ≤ g (L.foldl (argmaxStep P g) b₀) ∧
      ∀ j ∈ L, P j → g j ≤ g (L.foldl (argmaxStep P g) b₀) := by
  induction L generalizing b₀ with
  | nil => exact ⟨Or.inl rfl, le_rfl, fun j hj => absurd hj List.not_mem_nil⟩
  | cons a L ih =>
    simp only [List.foldl_cons]
    by_cases ha : P a ∧ g b₀ < g a
    · have e : argmaxStep P g b₀ a = a := by unfold argmaxStep; exact ite_eq_left_iff.mpr (absurd ha)
      rw [e]
      obtain ⟨h1, h2, h3⟩ := ih a
      refine ⟨Or.inr (h1.elim (fun e => by rw [e]; exact ha.1) id), by wr_omega, fun j hj hP => ?_⟩
      rcases List.mem_cons.mp hj with rfl | hj
      · exact h2
      · exact h3 j hj hP
    · have e : argmaxStep P g b₀ a = b₀ := by unfold argmaxStep; exact ite_eq_right_iff.mpr (absurd · ha)
      rw [e]
      obtain ⟨h1, h2, h3⟩ := ih b₀
      refine ⟨h1, h2, fun j hj hP => ?_⟩
      rcases List.mem_cons.mp hj with rfl | hj
      · push Not at ha; exact (ha hP).trans h2
      · exact h3 j hj hP

lemma anc_lt {j i : ℕ} (h : x.Anc j i) : j < x.D.k + x.D.k + 1 := by
  rcases h with ⟨rfl, -⟩ | ⟨-, hj, -⟩ | ⟨-, -, -, hj, -⟩ <;> wr_omega

lemma anc_root {i : ℕ} (hi : i < x.D.k + x.D.k) : x.Anc (x.D.k + x.D.k) i := Or.inl ⟨rfl, hi⟩

lemma kept_root : x.Kept (x.D.k + x.D.k) := Or.inl rfl

/-- The parent of a node other than `r` is a kept strict ancestor, of the greatest depth. -/
lemma par_spec {i : ℕ} (hi : i < x.D.k + x.D.k) :
    x.Anc (x.par i) i ∧ x.Kept (x.par i) ∧
      ∀ j, x.Anc j i → x.Kept j → x.depth j ≤ x.depth (x.par i) := by
  classical
  obtain ⟨h1, -, h3⟩ := foldl_argmax (P := fun j => x.Anc j i ∧ x.Kept j) x.depth
    (List.range (x.D.k + x.D.k + 1)) (x.D.k + x.D.k)
  have e : x.par i = (List.range (x.D.k + x.D.k + 1)).foldl
      (argmaxStep (fun j => x.Anc j i ∧ x.Kept j) x.depth) (x.D.k + x.D.k) := by
    unfold par; congr
  rw [e]
  refine ⟨?_, ?_, fun j hj hk => h3 j (List.mem_range.mpr (x.anc_lt hj)) ⟨hj, hk⟩⟩
  · rcases h1 with h | h
    · rw [h]; exact x.anc_root hi
    · exact h.1
  · rcases h1 with h | h
    · rw [h]; exact x.kept_root
    · exact h.2

/-! ## Depths -/

lemma k_pos : 0 < x.D.k := by
  have := x.t₁.2; wr_omega

lemma depth_le (i : ℕ) : x.depth i ≤ x.D.k := by
  have hT := x.hD.2.2.1
  unfold depth
  have h1 := x.D.tdist_lt hT i x.t₂ x.k_pos
  have h2 := x.D.tdist_lt hT (i - x.D.k) x.t₁ x.k_pos
  split_ifs <;> wr_omega

lemma depth_eq_zero {i : ℕ} (hi : i < x.D.k + x.D.k + 1) : x.depth i = 0 ↔ i = x.D.k + x.D.k := by
  unfold depth
  split_ifs with h1 h2
  · simp only [false_iff]; wr_omega
  · simp only [false_iff]; wr_omega
  · simp only [true_iff]; wr_omega

/-- A strict ancestor has a smaller depth. -/
lemma depth_lt_of_anc {j i : ℕ} (h : x.Anc j i) : x.depth j < x.depth i := by
  have hT := x.hD.2.2.1
  rcases h with ⟨rfl, hi⟩ | ⟨hi, hj, hne, he⟩ | ⟨hi0, hi, hj0, hj, hne, he⟩
  · unfold depth; split_ifs <;> wr_omega
  · have hpos : 0 < x.D.tdist i j := by
      rw [show i = ((⟨i, hi⟩ : Fin x.D.k) : ℕ) from rfl, show j = ((⟨j, hj⟩ : Fin x.D.k) : ℕ) from rfl,
        TreeDecomp.tdist_fin]
      exact SimpleGraph.Connected.pos_dist_of_ne hT.connected (fun e => hne (congrArg Fin.val e).symm)
    unfold depth; simp only [hi, hj, ↓reduceIte]; wr_omega
  · have hpos : 0 < x.D.tdist (i - x.D.k) (j - x.D.k) := by
      rw [show i - x.D.k = ((⟨i - x.D.k, by wr_omega⟩ : Fin x.D.k) : ℕ) from rfl,
        show j - x.D.k = ((⟨j - x.D.k, by wr_omega⟩ : Fin x.D.k) : ℕ) from rfl, TreeDecomp.tdist_fin]
      exact SimpleGraph.Connected.pos_dist_of_ne hT.connected (fun e => hne (by
        have := congrArg Fin.val e; simp only at this; wr_omega))
    unfold depth
    simp only [show ¬ i < x.D.k by wr_omega, show ¬ j < x.D.k by wr_omega, hi, hj, ↓reduceIte]
    wr_omega

/-! ## The order of the kept nodes -/

lemma mem_ord {i : ℕ} : i ∈ x.ord ↔ i < x.D.k + x.D.k + 1 ∧ x.Kept i := by
  classical
  unfold ord
  simp only [List.mem_flatMap, List.mem_range, List.mem_filter, decide_eq_true_eq]
  constructor
  · rintro ⟨d, -, hi, hk, -⟩; exact ⟨hi, hk⟩
  · rintro ⟨hi, hk⟩
    exact ⟨x.depth i, by have := x.depth_le i; wr_omega, hi, hk, rfl⟩

lemma ord_nodup : x.ord.Nodup := by
  classical
  unfold ord
  rw [List.nodup_flatMap]
  refine ⟨fun d _ => (List.nodup_range).filter _, ?_⟩
  refine (List.nodup_range).pairwise_of_forall_ne fun a _ b _ hab => ?_
  simp only [Function.onFun, List.disjoint_left, List.mem_filter, decide_eq_true_eq]
  rintro i ⟨-, -, hia⟩ ⟨-, -, hib⟩
  exact hab (hia.symm.trans hib)

lemma ord_pairwise : x.ord.Pairwise fun a b => x.depth a ≤ x.depth b := by
  classical
  unfold ord
  rw [List.pairwise_flatMap]
  refine ⟨fun d _ => ?_, ?_⟩
  · rw [List.pairwise_filter]
    exact List.pairwise_of_forall fun a b ha hb => by
      simp only [decide_eq_true_eq] at ha hb; wr_omega
  · refine (List.pairwise_lt_range (n := x.D.k + 1)).imp fun {a b} hab => ?_
    intro i hi j hj
    simp only [List.mem_filter, decide_eq_true_eq] at hi hj
    wr_omega

lemma mem_ord_get (c : ℕ) (hc : c < x.ord.length) : x.ord[c] ∈ x.ord := List.getElem_mem hc

/-- A node of smaller depth comes earlier in `ord`. -/
lemma idxOf_lt_of_depth_lt {i j : ℕ} (hi : i ∈ x.ord) (hj : j ∈ x.ord)
    (h : x.depth i < x.depth j) : x.ord.idxOf i < x.ord.idxOf j := by
  have ha := List.idxOf_lt_length_of_mem hi
  have hb := List.idxOf_lt_length_of_mem hj
  by_contra hle
  push Not at hle
  rcases Nat.lt_or_eq_of_le hle with hlt | he
  · have := List.pairwise_iff_getElem.mp x.ord_pairwise _ _ hb ha hlt
    rw [List.getElem_idxOf, List.getElem_idxOf] at this
    wr_omega
  · have : j = i := by
      have e1 := List.getElem_idxOf hb
      have e2 := List.getElem_idxOf ha
      simp only [he] at e1
      exact e1.symm.trans e2
    subst this; wr_omega

lemma root_mem_ord : x.D.k + x.D.k ∈ x.ord := x.mem_ord.mpr ⟨by wr_omega, x.kept_root⟩

lemma ord_length_pos : 0 < x.ord.length := List.length_pos_of_mem x.root_mem_ord

/-- The first node of `ord` is `r = 2K`. -/
lemma ord_zero : x.ord[0]'x.ord_length_pos = x.D.k + x.D.k := by
  by_contra hne
  have h0 := x.mem_ord_get 0 x.ord_length_pos
  have hlt0 := (x.mem_ord.mp h0).1
  have hd : x.depth (x.D.k + x.D.k) < x.depth (x.ord[0]'x.ord_length_pos) := by
    have e := (x.depth_eq_zero (i := x.D.k + x.D.k) (by wr_omega)).mpr rfl
    have : x.depth (x.ord[0]'x.ord_length_pos) ≠ 0 := fun h => hne ((x.depth_eq_zero hlt0).mp h)
    wr_omega
  have := x.idxOf_lt_of_depth_lt x.root_mem_ord h0 hd
  rw [x.ord_nodup.idxOf_getElem] at this
  wr_omega

lemma ord_get_ne_root {c : ℕ} (hc : c < x.ord.length) (hc0 : 0 < c) :
    x.ord[c] ≠ x.D.k + x.D.k := by
  intro he
  have := (List.Nodup.getElem_inj_iff x.ord_nodup (hi := hc) (hj := x.ord_length_pos)).mp
    (he.trans x.ord_zero.symm)
  wr_omega

lemma ord_get_lt {c : ℕ} (hc : c < x.ord.length) (hc0 : 0 < c) : x.ord[c] < x.D.k + x.D.k := by
  have := (x.mem_ord.mp (x.mem_ord_get c hc)).1
  have := x.ord_get_ne_root hc hc0
  wr_omega

/-- The parent of a node of `ord` comes earlier in `ord`. -/
lemma idxOf_par_lt {c : ℕ} (hc : c < x.ord.length) (hc0 : 0 < c) :
    x.ord.idxOf (x.par x.ord[c]) < c := by
  obtain ⟨ha, hk, -⟩ := x.par_spec (x.ord_get_lt hc hc0)
  have hm : x.par x.ord[c] ∈ x.ord := x.mem_ord.mpr ⟨x.anc_lt ha, hk⟩
  have := x.idxOf_lt_of_depth_lt hm (x.mem_ord_get c hc) (x.depth_lt_of_anc ha)
  rwa [x.ord_nodup.idxOf_getElem] at this

/-! ## The tree of the result -/

/-- The result as a list of saved nodes, to use `growSavedSubtreeTD_isTree`. -/
private noncomputable def nodes : List GrowSavedNode :=
  x.ord.map fun j => ⟨0, x.ord.idxOf (x.par j), 0, x.bagL j, none⟩

private lemma out_eq : x.out = growSavedSubtreeTD 0 x.nodes := by
  unfold out nodes growSavedSubtreeTD
  congr 1
  · rw [List.map_map]; rfl
  · rw [List.zipIdx_map, ← List.map_drop, List.map_map]; rfl

@[simp] lemma out_k : x.out.k = x.ord.length := by simp [out, TreeDecomp.k]

/-- **The tree of the refinement**: its edges are proper and distinct, and they form a tree. -/
theorem out_tree :
    (∀ e ∈ x.out.treeEdges, e.1 < x.out.k ∧ e.2 < x.out.k ∧ e.1 ≠ e.2) ∧
    (x.out.treeEdges.map fun e => s(e.1, e.2)).Nodup ∧ x.out.tree.IsTree := by
  rw [x.out_eq]
  refine growSavedSubtreeTD_isTree (by simpa [nodes] using x.ord_length_pos) fun c hc hc0 => ?_
  simp only [nodes, List.getElem_map, Nat.zero_add, zero_le, true_and]
  simp only [nodes, List.length_map] at hc
  exact x.idxOf_par_lt hc hc0

/-- The bag of node `a` of the result is `bag'` of the node `ord[a]`. -/
lemma out_bag {a : ℕ} (ha : a < x.ord.length) :
    x.out.bag a = x.bag' x.ord[a] ∩ Finset.range x.G.n := by
  ext v
  simp [out, TreeDecomp.bag, bagL, List.getD_eq_getElem?_getD, ha, and_comm]

/-- The edges of the result: from each node `c > 0` to the node of its parent. -/
lemma mem_out_treeEdges {e : ℕ × ℕ} :
    e ∈ x.out.treeEdges ↔ ∃ (c : ℕ) (hc : c < x.ord.length), 0 < c ∧
      e = (x.ord.idxOf (x.par x.ord[c]), c) := by
  rw [x.out_eq, mem_growSavedSubtreeTD_treeEdges]
  simp [nodes]

/-! ## The bags of the result -/

lemma bag'_lo {i : ℕ} (hi : i < x.D.k) : x.bag' i = halfBag x.A x.C₁ x.C₂ x.t₂ ⟨i, hi⟩ := by
  unfold bag'; simp only [hi, ↓reduceDIte]

lemma bag'_hi {i : ℕ} (h0 : x.D.k ≤ i) (hi : i < x.D.k + x.D.k) :
    x.bag' i = halfBag x.A x.C₂ x.C₁ x.t₁ ⟨i - x.D.k, by change i - x.D.k < x.D.k; wr_omega⟩ := by
  unfold bag'; simp only [show ¬ i < x.D.k by wr_omega, hi, ↓reduceDIte]

lemma bag'_root : x.bag' (x.D.k + x.D.k) = x.S := by
  unfold bag'
  simp only [show ¬ x.D.k + x.D.k < x.D.k by wr_omega, lt_irrefl, ↓reduceDIte]

lemma bag'_subset (i : ℕ) :
    x.bag' i ⊆ x.C₁ ∨ x.bag' i ⊆ x.C₂ := by
  unfold bag'
  split_ifs
  · exact Or.inl (halfBag_subset_C₁ _ _ _ _ _)
  · exact Or.inr (halfBag_subset_C₁ _ _ _ _ _)
  · exact Or.inl Finset.inter_subset_left

lemma bag'_subset_range (hsep : x.G.IsSeparation x.C₁ x.C₂) (i : ℕ) :
    x.bag' i ⊆ Finset.range x.G.n :=
  (x.bag'_subset i).elim (·.trans hsep.subset_range_left) (·.trans hsep.subset_range_right)

lemma out_bag' (hsep : x.G.IsSeparation x.C₁ x.C₂) {a : ℕ} (ha : a < x.ord.length) :
    x.out.bag a = x.bag' x.ord[a] := by
  rw [x.out_bag ha, Finset.inter_eq_left.mpr (x.bag'_subset_range hsep _)]

lemma out_bag_zero (hsep : x.G.IsSeparation x.C₁ x.C₂) : x.out.bag 0 = x.S := by
  rw [x.out_bag' hsep x.ord_length_pos, x.ord_zero, x.bag'_root]

/-- The node of the result at a kept node `i` of the pre-refinement. -/
lemma exists_idx {i : ℕ} (hi : i < x.D.k + x.D.k + 1) (hk : x.Kept i) :
    ∃ a, ∃ ha : a < x.ord.length, x.ord[a] = i :=
  ⟨x.ord.idxOf i, List.idxOf_lt_length_of_mem (x.mem_ord.mpr ⟨hi, hk⟩), List.getElem_idxOf _⟩

/-- A bag that contains a vertex outside `S` is kept. -/
lemma kept_of_mem {i v : ℕ} (hv : v ∈ x.bag' i) (hvS : v ∉ x.S) : x.Kept i :=
  Or.inr fun h => hvS (h hv)

/-- A vertex in a bag of `D` and in `C₁` lies in a bag of the result. -/
lemma exists_out_bag_of_mem (hsep : x.G.IsSeparation x.C₁ x.C₂) {X : Finset ℕ} (t : Fin x.D.k)
    (hX : X ⊆ x.D.bag t) (h12 : X ⊆ x.C₁ ∨ X ⊆ x.C₂) :
    ∃ a : Fin x.out.k, X ⊆ x.out.bag a := by
  have hroot : ∃ a : Fin x.out.k, x.S ⊆ x.out.bag a :=
    ⟨⟨0, by simpa using x.ord_length_pos⟩, by rw [x.out_bag_zero hsep]⟩
  rcases h12 with h1 | h2
  · have hX' : X ⊆ x.bag' t := by
      rw [x.bag'_lo t.2]
      exact fun v hv => Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨hX hv, h1 hv⟩)
    by_cases hk : x.Kept t
    · obtain ⟨a, ha, e⟩ := x.exists_idx (i := t) (by wr_omega) hk
      exact ⟨⟨a, by simpa using ha⟩, by rw [x.out_bag' hsep ha, e]; exact hX'⟩
    · have hS : x.bag' t ⊆ x.S := by
        by_contra h; exact hk (Or.inr h)
      obtain ⟨a, ha⟩ := hroot
      exact ⟨a, hX'.trans (hS.trans ha)⟩
  · have hX' : X ⊆ x.bag' (x.D.k + t) := by
      rw [x.bag'_hi (by wr_omega) (by wr_omega)]
      intro v hv
      refine Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨?_, h2 hv⟩)
      show v ∈ x.D.bag (x.D.k + ↑t - x.D.k)
      rw [Nat.add_sub_cancel_left]; exact hX hv
    by_cases hk : x.Kept (x.D.k + t)
    · obtain ⟨a, ha, e⟩ := x.exists_idx (i := x.D.k + t) (by wr_omega) hk
      exact ⟨⟨a, by simpa using ha⟩, by rw [x.out_bag' hsep ha, e]; exact hX'⟩
    · have hS : x.bag' (x.D.k + t) ⊆ x.S := by
        by_contra h; exact hk (Or.inr h)
      obtain ⟨a, ha⟩ := hroot
      exact ⟨a, hX'.trans (hS.trans ha)⟩

/-- Every vertex lies in a bag of the result. -/
lemma out_cover (hsep : x.G.IsSeparation x.C₁ x.C₂) {v : ℕ} (hv : v < x.G.n) :
    ∃ a : Fin x.out.k, v ∈ x.out.bag a := by
  obtain ⟨t, ht⟩ := x.hD.2.2.2.2.2.1 v hv
  have hv12 : v ∈ x.C₁ ∪ x.C₂ := by rw [hsep.1]; exact Finset.mem_range.mpr hv
  obtain ⟨a, ha⟩ := x.exists_out_bag_of_mem hsep (X := {v}) t (by simpa using ht)
    ((Finset.mem_union.mp hv12).imp (by simp) (by simp))
  exact ⟨a, ha (Finset.mem_singleton_self v)⟩

/-- Both ends of every edge lie in a bag of the result. -/
lemma out_edge (hsep : x.G.IsSeparation x.C₁ x.C₂) {e : ℕ × ℕ} (he : e ∈ x.G.edges)
    (hne : e.1 ≠ e.2) (hlt : e.1 < x.G.n ∧ e.2 < x.G.n) :
    ∃ a : Fin x.out.k, e.1 ∈ x.out.bag a ∧ e.2 ∈ x.out.bag a := by
  obtain ⟨t, h1, h2⟩ := x.hD.2.2.2.2.2.2.1 e he
  have hadj : x.G.adj.Adj e.1 e.2 := ⟨hne, e, he, Or.inl ⟨rfl, rfl⟩⟩
  have hu : e.1 ∈ x.C₁ ∪ x.C₂ := by rw [hsep.1]; exact Finset.mem_range.mpr hlt.1
  have hv : e.2 ∈ x.C₁ ∪ x.C₂ := by rw [hsep.1]; exact Finset.mem_range.mpr hlt.2
  have hside : ({e.1, e.2} : Finset ℕ) ⊆ x.C₁ ∨ ({e.1, e.2} : Finset ℕ) ⊆ x.C₂ := by
    simp only [Finset.insert_subset_iff, Finset.singleton_subset_iff]
    by_contra hno
    push Not at hno
    rcases Finset.mem_union.mp hu with hu1 | hu2 <;> rcases Finset.mem_union.mp hv with hv1 | hv2
    · exact hno.1 hu1 hv1 |> fun h => by
        by_cases hu2 : e.1 ∈ x.C₂ <;> by_cases hv2 : e.2 ∈ x.C₂ <;> simp_all
    · by_cases hu2 : e.1 ∈ x.C₂
      · by_cases hv1 : e.2 ∈ x.C₁
        · exact (hno.1 hu1 hv1).elim
        · exact hno.2 hu2 hv2
      · by_cases hv1 : e.2 ∈ x.C₁
        · exact (hno.1 hu1 hv1).elim
        · exact hsep.2 e.1 (Finset.mem_sdiff.mpr ⟨hu1, hu2⟩) e.2
            (Finset.mem_sdiff.mpr ⟨hv2, hv1⟩) hadj
    · by_cases hu1 : e.1 ∈ x.C₁
      · by_cases hv2 : e.2 ∈ x.C₂
        · exact hno.2 hu2 hv2
        · exact hno.1 hu1 hv1
      · by_cases hv2 : e.2 ∈ x.C₂
        · exact hno.2 hu2 hv2
        · exact hsep.2 e.2 (Finset.mem_sdiff.mpr ⟨hv1, hv2⟩) e.1
            (Finset.mem_sdiff.mpr ⟨hu2, hu1⟩) hadj.symm
    · by_cases hu1 : e.1 ∈ x.C₁ <;> by_cases hv1 : e.2 ∈ x.C₁ <;> simp_all
  obtain ⟨a, ha⟩ := x.exists_out_bag_of_mem hsep (X := {e.1, e.2}) t
    (by simp [Finset.insert_subset_iff, h1, h2]) hside
  exact ⟨a, ha (by simp), ha (by simp)⟩

/-! ## The vertex condition -/

lemma tdist_mk {i j : ℕ} (hi : i < x.D.k) (hj : j < x.D.k) :
    x.D.tdist i j = x.D.tree.dist ⟨i, hi⟩ ⟨j, hj⟩ := by
  simp [TreeDecomp.tdist, hi, hj]

/-- A vertex of `S` in a bag of the pre-refinement lies in the bags of all strict ancestors. -/
lemma bag'_up (hsep : x.G.IsSeparation x.C₁ x.C₂) {v : ℕ} (hvS : v ∈ x.S) {i j : ℕ}
    (hi : v ∈ x.bag' i) (hij : x.Anc j i) : v ∈ x.bag' j := by
  rcases hij with ⟨rfl, -⟩ | ⟨hi', hj', -, he⟩ | ⟨hi0, hi', hj0, hj', -, he⟩
  · rw [x.bag'_root]; exact hvS
  · rw [x.bag'_lo hi'] at hi
    rw [x.bag'_lo hj']
    refine halfBag_up hsep hvS hi ?_
    rw [x.tdist_mk hi' x.t₂.2, x.tdist_mk hi' hj', x.tdist_mk hj' x.t₂.2] at he
    exact he
  · rw [x.bag'_hi hi0 hi'] at hi
    rw [x.bag'_hi hj0 hj']
    refine halfBag_up hsep.symm (by rw [Finset.inter_comm]; exact hvS) hi ?_
    rw [x.tdist_mk (by wr_omega) x.t₁.2, x.tdist_mk (by wr_omega) (by wr_omega),
      x.tdist_mk (by wr_omega) x.t₁.2] at he
    exact he

/-- Each node of the result but the first is adjacent to the node of its parent. -/
lemma out_adj_par {c : ℕ} (hc : c < x.ord.length) (hc0 : 0 < c) :
    x.out.tree.Adj ⟨c, by simpa using hc⟩
      ⟨x.ord.idxOf (x.par x.ord[c]), by simpa using (x.idxOf_par_lt hc hc0).trans hc⟩ := by
  refine ⟨fun h => ?_, _, x.mem_out_treeEdges.mpr ⟨c, hc, hc0, rfl⟩, Or.inr ⟨rfl, rfl⟩⟩
  have := congrArg Fin.val h
  have := x.idxOf_par_lt hc hc0
  simp only at *
  wr_omega

/-- **The vertex condition for a vertex of `S`**: every node of the result whose bag contains it
reaches the first node `r` through its parents. -/
lemma out_conn_S (hsep : x.G.IsSeparation x.C₁ x.C₂) {v : ℕ} (hvS : v ∈ x.S) :
    (x.out.tree.induce {a : Fin x.out.k | v ∈ x.out.bag a}).Connected := by
  have h0 : v ∈ x.out.bag 0 := by rw [x.out_bag_zero hsep]; exact hvS
  let z : {a : Fin x.out.k | v ∈ x.out.bag a} := ⟨⟨0, by simpa using x.ord_length_pos⟩, h0⟩
  have key : ∀ c (hc : c < x.ord.length) (hv : v ∈ x.out.bag c),
      (x.out.tree.induce {a : Fin x.out.k | v ∈ x.out.bag a}).Reachable ⟨⟨c, by simpa using hc⟩, hv⟩ z := by
    intro c
    induction c using Nat.strong_induction_on with
    | _ c ih =>
      intro hc hv
      rcases Nat.eq_zero_or_pos c with rfl | hc0
      · rfl
      · have hp := x.idxOf_par_lt hc hc0
        have hvp : v ∈ x.out.bag (x.ord.idxOf (x.par x.ord[c])) := by
          rw [x.out_bag' hsep (hp.trans hc)]
          rw [x.out_bag' hsep hc] at hv
          rw [List.getElem_idxOf]
          exact x.bag'_up hsep hvS hv (x.par_spec (x.ord_get_lt hc hc0)).1
        have hadj : (x.out.tree.induce {a : Fin x.out.k | v ∈ x.out.bag a}).Adj ⟨⟨c, by simpa using hc⟩, hv⟩
            ⟨⟨_, by rw [x.out_k]; exact hp.trans hc⟩, hvp⟩ := x.out_adj_par hc hc0
        exact hadj.reachable.trans (ih _ hp (hp.trans hc) hvp)
  exact { preconnected := fun a b => (key a.1.1 (by simpa using a.1.2) a.2).trans
            (key b.1.1 (by simpa using b.1.2) b.2).symm
          nonempty := ⟨z⟩ }

/-- **The vertex condition inside one half.** The half at offset `o` (`0` for `𝒯¹`, `K` for
`𝒯²`) has the root `ρ` and the sides `Ca, Cb`. For a vertex `v ∈ Ca \ S`, all nodes of the
pre-refinement that contain it lie in this half and are kept, and two nodes adjacent in `T` are
adjacent in the result, since the one closer to `ρ` is the parent of the other. So the map
`t ↦ (the node of o + t)` carries the connected set of `halfBag_conn` onto the nodes of the result
whose bags contain `v`. -/
lemma out_conn_half (hsep : x.G.IsSeparation x.C₁ x.C₂) (o : ℕ) (ρ : Fin x.D.k)
    (Ca Cb : Finset ℕ) (hsepab : x.G.IsSeparation Ca Cb)
    (c1 : ∀ t : Fin x.D.k, x.bag' (o + t) = halfBag x.A Ca Cb ρ t)
    (c2 : ∀ t : Fin x.D.k, x.depth (o + t) = x.D.tree.dist t ρ + 1)
    (c3 : ∀ t j : Fin x.D.k, x.Anc (o + j) (o + t) ↔
      j ≠ t ∧ x.D.tree.dist t ρ = x.D.tree.dist t j + x.D.tree.dist j ρ)
    (c4 : ∀ (t : Fin x.D.k) (j : ℕ), x.Anc j (o + t) →
      j = x.D.k + x.D.k ∨ ∃ j' : Fin x.D.k, j = o + j')
    (c5 : ∀ t : Fin x.D.k, o + t < x.D.k + x.D.k)
    {v : ℕ} (hva : v ∈ Ca) (hvS : v ∉ x.S)
    (hall : ∀ i, i < x.D.k + x.D.k + 1 → v ∈ x.bag' i → ∃ t : Fin x.D.k, i = o + t) :
    (x.out.tree.induce {a : Fin x.out.k | v ∈ x.out.bag a}).Connected := by
  have hT : x.D.tree.IsTree := x.hD.2.2.1
  have hmem : ∀ t : Fin x.D.k, v ∈ halfBag x.A Ca Cb ρ t → o + t ∈ x.ord := fun t ht =>
    x.mem_ord.mpr ⟨by have := c5 t; wr_omega, x.kept_of_mem (by rw [c1]; exact ht) hvS⟩
  have hlen : ∀ t : Fin x.D.k, v ∈ halfBag x.A Ca Cb ρ t → x.ord.idxOf (o + t) < x.out.k :=
    fun t ht => by rw [x.out_k]; exact List.idxOf_lt_length_of_mem (hmem t ht)
  have hbag : ∀ t : Fin x.D.k, v ∈ halfBag x.A Ca Cb ρ t → v ∈ x.out.bag (x.ord.idxOf (o + t)) :=
    fun t ht => by
      rw [x.out_bag' hsep (List.idxOf_lt_length_of_mem (hmem t ht)), List.getElem_idxOf, c1]
      exact ht
  -- The parent of `o + t` is `o + t'` when `t'` is the neighbour of `t` toward `ρ`.
  have hpar : ∀ t t' : Fin x.D.k, x.D.tree.Adj t t' →
      x.D.tree.dist t' ρ < x.D.tree.dist t ρ → v ∈ halfBag x.A Ca Cb ρ t' →
      x.par (o + t) = o + t' := by
    intro t t' hadj hcl ht'
    obtain ⟨ha, -, hmax⟩ := x.par_spec (c5 t)
    have h1 : x.D.tree.dist t t' = 1 := SimpleGraph.dist_eq_one_iff_adj.mpr hadj
    have h2 : x.D.tree.dist t ρ = x.D.tree.dist t' ρ + 1 := by
      have e1 : x.D.tree.dist t ρ = x.D.tree.dist ρ t := SimpleGraph.dist_comm
      have e2 : x.D.tree.dist t' ρ = x.D.tree.dist ρ t' := SimpleGraph.dist_comm
      rcases hT.dist_eq_dist_add_one_of_adj ρ hadj with h | h <;> wr_omega
    have hanc : x.Anc (o + t') (o + t) := (c3 t t').mpr ⟨hadj.ne.symm, by wr_omega⟩
    have hle := hmax (o + t') hanc (x.kept_of_mem (by rw [c1]; exact ht') hvS)
    rcases c4 t _ ha with hr | ⟨j', hj'⟩
    · rw [hr, (x.depth_eq_zero (by wr_omega)).mpr rfl, c2] at hle; wr_omega
    · rw [hj'] at ha hle ⊢
      obtain ⟨hne, hd⟩ := (c3 t j').mp ha
      rw [c2, c2] at hle
      rw [eq_of_parent hT hadj hcl hd hne (by wr_omega)]
  let f : {t : Fin x.D.k | v ∈ halfBag x.A Ca Cb ρ t} → {a : Fin x.out.k | v ∈ x.out.bag a} :=
    fun t => ⟨⟨x.ord.idxOf (o + t.1), hlen t.1 t.2⟩, hbag t.1 t.2⟩
  have hadj_of : ∀ t t' : {t : Fin x.D.k | v ∈ halfBag x.A Ca Cb ρ t}, x.D.tree.Adj t.1 t'.1 →
      x.D.tree.dist t'.1 ρ < x.D.tree.dist t.1 ρ → x.out.tree.Adj (f t).1 (f t').1 := by
    intro t t' hadj hcl
    have hc := List.idxOf_lt_length_of_mem (hmem t.1 t.2)
    have hc0 : 0 < x.ord.idxOf (o + t.1) := by
      rcases Nat.eq_zero_or_pos (x.ord.idxOf (o + t.1)) with h | h
      · have e := List.getElem_idxOf hc
        simp only [h] at e
        have := c5 t.1
        rw [x.ord_zero] at e; wr_omega
      · exact h
    have := x.out_adj_par hc hc0
    simp only [List.getElem_idxOf, hpar t.1 t'.1 hadj hcl t'.2] at this
    exact this
  let φ : (x.D.tree.induce {t : Fin x.D.k | v ∈ halfBag x.A Ca Cb ρ t}) →g
      (x.out.tree.induce {a : Fin x.out.k | v ∈ x.out.bag a}) :=
    ⟨f, fun {t t'} hadj => by
      have hadj' : x.D.tree.Adj t.1 t'.1 := hadj
      have e1 : x.D.tree.dist t.1 ρ = x.D.tree.dist ρ t.1 := SimpleGraph.dist_comm
      have e2 : x.D.tree.dist t'.1 ρ = x.D.tree.dist ρ t'.1 := SimpleGraph.dist_comm
      rcases hT.dist_eq_dist_add_one_of_adj ρ hadj' with h | h
      · exact hadj_of t t' hadj' (by wr_omega)
      · exact (hadj_of t' t hadj'.symm (by wr_omega)).symm⟩
  refine (halfBag_conn x.A hsepab ρ hva).map φ fun b => ?_
  have hb : (b.1 : ℕ) < x.ord.length := lt_of_lt_of_eq b.1.2 x.out_k
  have hv := b.2
  change v ∈ x.out.bag b.1 at hv
  rw [x.out_bag' hsep hb] at hv
  obtain ⟨t, ht⟩ := hall _ (x.mem_ord.mp (List.getElem_mem hb)).1 hv
  have htv : v ∈ halfBag x.A Ca Cb ρ t := by rw [← c1, ← ht]; exact hv
  refine ⟨⟨t, htv⟩, Subtype.ext (Fin.ext ?_)⟩
  change x.ord.idxOf (o + t) = b.1.1
  rw [← ht, x.ord_nodup.idxOf_getElem]

lemma tdist_coe (a b : Fin x.D.k) : x.D.tdist a b = x.D.tree.dist a b := TreeDecomp.tdist_fin _ _ _

/-- The vertex condition for a vertex of `C₁ \ S`, in the half `𝒯¹`. -/
lemma out_conn_one (hsep : x.G.IsSeparation x.C₁ x.C₂) {v : ℕ} (hv1 : v ∈ x.C₁) (hvS : v ∉ x.S) :
    (x.out.tree.induce {a : Fin x.out.k | v ∈ x.out.bag a}).Connected := by
  have hv2 : v ∉ x.C₂ := fun h => hvS (Finset.mem_inter.mpr ⟨hv1, h⟩)
  refine x.out_conn_half hsep 0 x.t₂ x.C₁ x.C₂ hsep (fun t => ?_) (fun t => ?_) (fun t j => ?_)
    (fun t j hj => ?_) (fun t => by wr_omega) hv1 hvS (fun i hi hvi => ?_)
  · rw [zero_add, x.bag'_lo t.2]; rfl
  · unfold depth; simp only [zero_add, t.2, ↓reduceIte, x.tdist_coe]
  · simp only [zero_add]
    unfold Anc
    constructor
    · rintro (⟨h, -⟩ | ⟨-, -, hne, he⟩ | ⟨h, -⟩)
      · wr_omega
      · exact ⟨fun e => hne (congrArg Fin.val e), by rwa [x.tdist_coe, x.tdist_coe, x.tdist_coe] at he⟩
      · wr_omega
    · rintro ⟨hne, he⟩
      exact Or.inr (Or.inl ⟨t.2, j.2, fun e => hne (Fin.ext e), by
        rw [x.tdist_coe, x.tdist_coe, x.tdist_coe]; exact he⟩)
  · rw [zero_add] at hj
    rcases hj with ⟨rfl, -⟩ | ⟨-, hj, -⟩ | ⟨h, -⟩
    · exact Or.inl rfl
    · exact Or.inr ⟨⟨j, hj⟩, by simp⟩
    · wr_omega
  · by_cases h1 : i < x.D.k
    · exact ⟨⟨i, h1⟩, by simp⟩
    · exfalso
      by_cases h2 : i < x.D.k + x.D.k
      · rw [x.bag'_hi (by wr_omega) h2] at hvi
        exact hv2 (halfBag_subset_C₁ _ _ _ _ _ hvi)
      · rw [show i = x.D.k + x.D.k by wr_omega, x.bag'_root] at hvi
        exact hv2 (Finset.mem_inter.mp hvi).2

/-- The vertex condition for a vertex of `C₂ \ S`, in the half `𝒯²`. -/
lemma out_conn_two (hsep : x.G.IsSeparation x.C₁ x.C₂) {v : ℕ} (hv2 : v ∈ x.C₂) (hvS : v ∉ x.S) :
    (x.out.tree.induce {a : Fin x.out.k | v ∈ x.out.bag a}).Connected := by
  have hv1 : v ∉ x.C₁ := fun h => hvS (Finset.mem_inter.mpr ⟨h, hv2⟩)
  have hS' : v ∉ x.C₂ ∩ x.C₁ := by rw [Finset.inter_comm]; exact hvS
  have hsub : ∀ t : Fin x.D.k,
      (⟨x.D.k + t - x.D.k, by wr_omega⟩ : Fin x.D.k) = t :=
    fun t => Fin.ext (by simp)
  refine x.out_conn_half hsep x.D.k x.t₁ x.C₂ x.C₁ hsep.symm (fun t => ?_) (fun t => ?_)
    (fun t j => ?_) (fun t j hj => ?_) (fun t => by wr_omega) hv2 hvS (fun i hi hvi => ?_)
  · rw [x.bag'_hi (by wr_omega) (by wr_omega)]
    exact congrArg _ (hsub t)
  · unfold depth
    simp only [show ¬ x.D.k + ↑t < x.D.k by wr_omega, show x.D.k + ↑t < x.D.k + x.D.k by wr_omega,
      ↓reduceIte, Nat.add_sub_cancel_left, x.tdist_coe]
  · unfold Anc
    simp only [Nat.add_sub_cancel_left]
    constructor
    · rintro (⟨h, -⟩ | ⟨h, -⟩ | ⟨-, -, -, -, hne, he⟩)
      · wr_omega
      · wr_omega
      · exact ⟨fun e => hne (by rw [e]), by rwa [x.tdist_coe, x.tdist_coe, x.tdist_coe] at he⟩
    · rintro ⟨hne, he⟩
      refine Or.inr (Or.inr ⟨by wr_omega, by wr_omega, by wr_omega, by wr_omega,
        fun e => hne (Fin.ext (by wr_omega)), ?_⟩)
      rw [x.tdist_coe, x.tdist_coe, x.tdist_coe]; exact he
  · rcases hj with ⟨rfl, -⟩ | ⟨h, -⟩ | ⟨-, -, hj0, hj, -⟩
    · exact Or.inl rfl
    · wr_omega
    · exact Or.inr ⟨⟨j - x.D.k, by wr_omega⟩, by simp only; wr_omega⟩
  · by_cases h1 : i < x.D.k
    · exfalso
      rw [x.bag'_lo h1] at hvi
      exact hv1 (halfBag_subset_C₁ _ _ _ _ _ hvi)
    · by_cases h2 : i < x.D.k + x.D.k
      · exact ⟨⟨i - x.D.k, by wr_omega⟩, by simp only; wr_omega⟩
      · exfalso
        rw [show i = x.D.k + x.D.k by wr_omega, x.bag'_root] at hvi
        exact hv1 (Finset.mem_inter.mp hvi).1

/-- **The refinement is a tree decomposition of `G`** (Lemma 15.26):
the tree comes from `out_tree`, the bags cover the vertices and edges, and the nodes whose bags
contain a vertex induce a connected subgraph. -/
theorem out_isTreeDecomposition (hG : x.G.IsValid) (hsep : x.G.IsSeparation x.C₁ x.C₂)
    (hpos : 0 < x.G.n) : x.out.IsTreeDecomposition x.G := by
  obtain ⟨h1, h2, h3⟩ := x.out_tree
  refine ⟨h1, h2, h3, fun h => by wr_omega, fun t v hv => ?_, fun v hv => x.out_cover hsep hv,
    fun e he => ?_, fun v hv => ?_⟩
  · rw [x.out_bag (by simpa using t.2)] at hv
    exact Finset.mem_range.mp (Finset.mem_inter.mp hv).2
  · by_cases hne : e.1 = e.2
    · obtain ⟨a, ha⟩ := x.out_cover hsep (hG e he).1
      exact ⟨a, ha, hne ▸ ha⟩
    · exact x.out_edge hsep he hne (hG e he)
  · by_cases hvS : v ∈ x.S
    · exact x.out_conn_S hsep hvS
    · have hv12 : v ∈ x.C₁ ∪ x.C₂ := by rw [hsep.1]; exact Finset.mem_range.mpr hv
      rcases Finset.mem_union.mp hv12 with h | h
      · exact x.out_conn_one hsep h hvS
      · exact x.out_conn_two hsep h hvS

/-! ## The adhesion of the result -/

/-- **The adhesion of the refinement**: every adhesion has fewer than `k`
vertices, when every adhesion of `D` has fewer than `k`. An edge of the result joins a node to
its parent. If the parent is `r`, the adhesion lies in `S`, and `|S| < k`. Otherwise both lie in
one half, and `halfBag_inter_card_lt` applies. -/
theorem out_adhesion (hG : x.G.IsValid) {k : ℕ} (hmin : IsLocMinWit x.A k x.C₁ x.C₂ x.t₁ x.t₂)
    (hadh : ∀ s t : Fin x.D.k, x.D.tree.Adj s t → (x.D.bag s ∩ x.D.bag t).card < k) :
    ∀ a b : Fin x.out.k, x.out.tree.Adj a b → (x.out.bag a ∩ x.out.bag b).card < k := by
  have hsep : x.G.IsSeparation x.C₁ x.C₂ := hmin.1.1
  have key : ∀ c (hc : c < x.ord.length), 0 < c →
      (x.out.bag c ∩ x.out.bag (x.ord.idxOf (x.par x.ord[c]))).card < k := by
    intro c hc hc0
    have hp := x.idxOf_par_lt hc hc0
    rw [x.out_bag' hsep hc, x.out_bag' hsep (hp.trans hc), List.getElem_idxOf]
    have hi := x.ord_get_lt hc hc0
    rcases (x.par_spec hi).1 with ⟨hr, -⟩ | ⟨hi', hj', hne, -⟩ | ⟨hi0, hi', hj0, hj', hne, -⟩
    · rw [hr, x.bag'_root]
      exact lt_of_le_of_lt (Finset.card_le_card Finset.inter_subset_right) hmin.1.2.1
    · rw [x.bag'_lo hi', x.bag'_lo hj']
      exact halfBag_inter_card_lt hG hmin hadh (fun e => hne (congrArg Fin.val e).symm)
    · rw [x.bag'_hi hi0 hi', x.bag'_hi hj0 hj']
      exact halfBag_inter_card_lt hG hmin.symm hadh (fun e => hne (by
        have := congrArg Fin.val e; simp only at this; wr_omega))
  rintro a b ⟨-, e, he, hj⟩
  obtain ⟨c, hc, hc0, rfl⟩ := x.mem_out_treeEdges.mp he
  rcases hj with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · simp only at h1 h2
    rw [← h1, ← h2, Finset.inter_comm]; exact key c hc hc0
  · simp only at h1 h2
    rw [← h1, ← h2]; exact key c hc hc0

/-! ## The potential of the result -/

/-- **The potential** `Φ(𝒯)` of a tree decomposition: the sum over the nodes
of `4^{4k} (|bag(t)| - 3k)` if `|bag(t)| > 3k`, and `4^{|bag(t)|}` otherwise. -/
noncomputable def _root_.MinorDecomp.TreeDecomp.leanPot (k : ℕ) (D : TreeDecomp) : ℕ :=
  ∑ t : Fin D.k, bagPot k (D.bag t)

/-- **Korhonen, Lemma 15.31** (`lem:smallleanpotanal`): the refinement along a minimal witness
has a smaller potential. The bags of the result are `S` and the bags of the two halves that do
not lie in `S`, each once, so its potential is the left side of `halfPot_lt`. -/
theorem out_leanPot_lt (hG : x.G.IsValid) {k : ℕ} (hk : 1 ≤ k)
    (hmin : IsLocMinWit x.A k x.C₁ x.C₂ x.t₁ x.t₂) : x.out.leanPot k < x.D.leanPot k := by
  have hsep : x.G.IsSeparation x.C₁ x.C₂ := hmin.1.1
  have hlt := halfPot_lt hG hk hmin
  rw [Finset.sum_filter, Finset.sum_filter] at hlt
  let g : ℕ → ℕ := fun i => if x.Kept i then bagPot k (x.bag' i) else 0
  -- The potential of the result as a sum over the nodes of the pre-refinement.
  have h1 : x.out.leanPot k = ∑ i ∈ Finset.range (x.D.k + x.D.k + 1), g i := by
    have e1 : x.out.leanPot k = ∑ i ∈ x.ord.toFinset, bagPot k (x.bag' i) := by
      unfold TreeDecomp.leanPot
      refine Finset.sum_bij (fun a _ => x.ord[a.1]'(lt_of_lt_of_eq a.2 x.out_k))
        (fun a _ => List.mem_toFinset.mpr (List.getElem_mem _)) (fun a _ b _ hab => ?_)
        (fun i hi => ?_) (fun a _ => ?_)
      · exact Fin.ext ((List.Nodup.getElem_inj_iff x.ord_nodup).mp hab)
      · have hi' := List.mem_toFinset.mp hi
        exact ⟨⟨x.ord.idxOf i, by rw [x.out_k]; exact List.idxOf_lt_length_of_mem hi'⟩,
          Finset.mem_univ _, List.getElem_idxOf _⟩
      · rw [x.out_bag' hsep]
    have e2 : x.ord.toFinset = (Finset.range (x.D.k + x.D.k + 1)).filter x.Kept := by
      ext i; simp [x.mem_ord]
    rw [e1, e2, Finset.sum_filter]
  rw [h1, Finset.sum_range_succ, Finset.sum_range_add]
  have hr : g (x.D.k + x.D.k) = bagPot k x.S := by
    simp only [g, x.kept_root, ↓reduceIte, x.bag'_root]
  have hL : ∑ i ∈ Finset.range x.D.k, g i = ∑ t : Fin x.D.k,
      if ¬ halfBag x.A x.C₁ x.C₂ x.t₂ t ⊆ x.C₁ ∩ x.C₂ then
        bagPot k (halfBag x.A x.C₁ x.C₂ x.t₂ t) else 0 := by
    rw [← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun t _ => ?_
    have hK : x.Kept t ↔ ¬ x.bag' t ⊆ x.S := ⟨fun h => h.resolve_left (by wr_omega), Or.inr⟩
    simp only [g, hK, x.bag'_lo t.2]
    rfl
  have hR : ∑ j ∈ Finset.range x.D.k, g (x.D.k + j) = ∑ t : Fin x.D.k,
      if ¬ halfBag x.A x.C₂ x.C₁ x.t₁ t ⊆ x.C₁ ∩ x.C₂ then
        bagPot k (halfBag x.A x.C₂ x.C₁ x.t₁ t) else 0 := by
    rw [← Fin.sum_univ_eq_sum_range (fun j => g (x.D.k + j))]
    refine Finset.sum_congr rfl fun t _ => ?_
    have hK : x.Kept (x.D.k + t) ↔ ¬ x.bag' (x.D.k + t) ⊆ x.S :=
      ⟨fun h => h.resolve_left (by wr_omega), Or.inr⟩
    have hb : x.bag' (x.D.k + t) = halfBag x.A x.C₂ x.C₁ x.t₁ t := by
      rw [x.bag'_hi (by wr_omega) (by wr_omega)]
      exact congrArg _ (Fin.ext (by simp))
    simp only [g, hK, hb]
  rw [hL, hR, hr]
  unfold TreeDecomp.leanPot
  have : ∀ a b c : ℕ, a + b + c = c + a + b := fun a b c => by ring
  rw [this]
  exact hlt

end RfData

/-- **One step of the refinement of Lemma 15.13**. Let `D` be a tree
decomposition of `G` whose adhesions have fewer than `k` vertices, and let `(C₁, C₂, t₁, t₂)` be a
minimal non-`k`-lean-witness, as Lemma 15.22 finds it. Then the refinement is a tree decomposition
of `G`, its adhesions have fewer than `k` vertices, and its potential is smaller. -/
theorem refine_step_td {G : Graph} (hG : G.IsValid) {D : TreeDecomp}
    (hD : D.IsTreeDecomposition G) {k : ℕ} (hk : 1 ≤ k)
    (hadh : ∀ s t : Fin D.k, D.tree.Adj s t → (D.bag s ∩ D.bag t).card < k)
    {C₁ C₂ : Finset ℕ} {t₁ t₂ : Fin D.k} (hw : D.IsMinNonLeanWitness G k C₁ C₂ t₁ t₂) :
    (RfData.mk G D hD C₁ C₂ t₁ t₂).out.IsTreeDecomposition G ∧
      (∀ a b : Fin (RfData.mk G D hD C₁ C₂ t₁ t₂).out.k,
        (RfData.mk G D hD C₁ C₂ t₁ t₂).out.tree.Adj a b →
        ((RfData.mk G D hD C₁ C₂ t₁ t₂).out.bag a ∩
          (RfData.mk G D hD C₁ C₂ t₁ t₂).out.bag b).card < k) ∧
      (RfData.mk G D hD C₁ C₂ t₁ t₂).out.leanPot k < D.leanPot k := by
  wr_set x : RfData := RfData.mk G D hD C₁ C₂ t₁ t₂
  have hmin : IsLocMinWit x.A k x.C₁ x.C₂ x.t₁ x.t₂ := hw.toAbs hD
  have hsep : G.IsSeparation C₁ C₂ := hw.1.1
  have hpos : 0 < G.n := by
    obtain ⟨v, hv⟩ := Finset.card_pos.mp (lt_of_le_of_lt (Nat.zero_le _) hw.1.2.2.1)
    have := hsep.subset_range_left (Finset.mem_inter.mp hv).2
    have := Finset.mem_range.mp this
    wr_omega
  exact ⟨x.out_isTreeDecomposition hG hsep hpos, x.out_adhesion hG hmin hadh,
    x.out_leanPot_lt hG hk hmin⟩

end MinorDecomp
