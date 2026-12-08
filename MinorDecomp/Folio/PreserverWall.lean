module

public import MinorDecomp.Grid.Wall
public import MinorDecomp.Planar.Statement
import MinorDecomp.Grid.WallBuild
import MinorDecomp.Planar.Main
import Mathlib.Data.List.GetD
import MinorDecomp.Wram.FastArithHook

/-!
# Walls from large treewidth (via the grid-minor theorem)

This file extracts an elementary-wall subdivision `Wall G Q Q` (`2 ≤ Q`) from a `(2Q) × (2Q)` grid
minor of a valid graph `G`, and combines it with `grid_minor_of_treewidthGt`
(`MinorDecomp/Planar/Main.lean`) to show that every valid graph with
`G.TreewidthGt (planarForcingBound ((2 * Q) * (2 * Q)))` contains a `Q × Q` wall:

* `preserver_wall_of_grid_minor`: any `(2Q) × (2Q)` grid minor of `G` yields a `Wall G Q Q` (since
  the elementary `Q × Q`-wall is a subcubic subgraph of `grid (2 * Q) (2 * Q)`, and every branch set
  of a subcubic minor model admits a claw of at most `3` internally vertex-disjoint paths from a
  single branch vertex to its attachment vertices).
* `wall_of_treewidthGt`: `G.TreewidthGt (planarForcingBound ((2 * Q) * (2 * Q))) → Nonempty (Wall G Q Q)`.
* `exists_treeDecomp_of_not_wall`: contrapositive tree-decomposition bound.
-/

namespace MinorDecomp

section ClawHelpers

open Classical

/-- Along a simple path `p` from `a` to `b` ending in `S`, extract the prefix stopping at the first
vertex of `p` in `S`. -/
private lemma walk_first_hit {V : Type*} {K : SimpleGraph V} {S : Set V}
    {a b : V} (p : K.Walk a b) (hp : p.IsPath) (hb : b ∈ S) :
    ∃ (c : V) (q : K.Walk a c), c ∈ S ∧ q.IsPath ∧
      (∀ x ∈ q.support, x ∈ p.support) ∧
      (∀ x ∈ q.support, x ∈ S → x = c) := by
  induction p with
  | @nil u =>
    exact ⟨u, .nil, hb, .nil, fun _ hx => hx, fun x hx _ => by
      simp only [SimpleGraph.Walk.support_nil, List.mem_singleton] at hx; exact hx⟩
  | @cons u v w huv p' ih =>
    by_cases hu : u ∈ S
    · refine ⟨u, .nil, hu, .nil, ?_, fun x hx _ => by
        simp only [SimpleGraph.Walk.support_nil, List.mem_singleton] at hx; exact hx⟩
      intro x hx
      simp only [SimpleGraph.Walk.support_nil, List.mem_singleton] at hx
      rw [hx, SimpleGraph.Walk.support_cons]; exact List.mem_cons_self ..
    · have hp' : p'.IsPath := hp.of_cons
      obtain ⟨c, q, hc, hq_path, hq_sub, hq_first⟩ := ih hp' hb
      have hu_not_p' : u ∉ p'.support := by
        have hnd := hp.support_nodup
        rw [SimpleGraph.Walk.support_cons, List.nodup_cons] at hnd
        exact hnd.1
      have hu_not_q : u ∉ q.support := fun h => hu_not_p' (hq_sub u h)
      refine ⟨c, .cons huv q, hc, hq_path.cons hu_not_q, ?_, ?_⟩
      · intro x hx
        rw [SimpleGraph.Walk.support_cons, List.mem_cons] at hx ⊢
        rcases hx with rfl | hx'
        · exact Or.inl rfl
        · exact Or.inr (hq_sub x hx')
      · intro x hx hxS
        rw [SimpleGraph.Walk.support_cons, List.mem_cons] at hx
        rcases hx with rfl | hx'
        · exact (hu hxS).elim
        · exact hq_first x hx' hxS

/-- Splitting a simple path `Q` at an interior/endpoint vertex `c ∈ Q.support` yields two paths from
`c` to the two ends of `Q` whose supports intersect only at `c`. -/
private lemma walk_split_inter_eq {V : Type*} {K : SimpleGraph V} {a b c : V}
    (Q : K.Walk a b) (hQ : Q.IsPath) (hc : c ∈ Q.support) :
    ∀ x, x ∈ (Q.takeUntil c hc).reverse.support → x ∈ (Q.dropUntil c hc).support → x = c := by
  intro x hx1 hx2
  rw [SimpleGraph.Walk.support_reverse, List.mem_reverse] at hx1
  have hsp : ((Q.takeUntil c hc).append (Q.dropUntil c hc)).support = Q.support :=
    congrArg SimpleGraph.Walk.support (SimpleGraph.Walk.take_spec Q hc)
  have hnd : ((Q.takeUntil c hc).append (Q.dropUntil c hc)).support.Nodup :=
    hsp.symm ▸ hQ.support_nodup
  rw [SimpleGraph.Walk.support_append, List.nodup_append] at hnd
  cases hd : (Q.dropUntil c hc).support with
  | nil => exact absurd hd (SimpleGraph.Walk.support_ne_nil _)
  | cons y ys =>
    have hy : y = c := by
      have hh := SimpleGraph.Walk.head_support (Q.dropUntil c hc)
      have h' : (y :: ys).head (List.cons_ne_nil y ys) = c := by simpa [hd] using hh
      exact h'
    rw [hd, List.mem_cons] at hx2
    rcases hx2 with rfl | htail
    · exact hy
    · rw [hd, List.tail_cons] at hnd
      exact (hnd.2.2 x hx1 x htail rfl).elim

/-- In any connected simple graph `K`, any family of at most `3` terminals indexed by `N : Finset ℕ`
admits a single hub vertex `c` and simple paths from `c` to each terminal whose supports pairwise
intersect only at `c`. -/
private lemma exists_claw_in_connected {V : Type*} {K : SimpleGraph V} (hK : K.Connected)
    (N : Finset ℕ) (hN : N.card ≤ 3) (t : ℕ → V) :
    ∃ (c : V) (p : ∀ v : ℕ, K.Walk c (t v)),
      (∀ v ∈ N, (p v).IsPath) ∧
      (∀ v₁ ∈ N, ∀ v₂ ∈ N, v₁ ≠ v₂ → ∀ x, x ∈ (p v₁).support → x ∈ (p v₂).support → x = c) := by
  have hcases : N.card = 0 ∨ N.card = 1 ∨ N.card = 2 ∨ N.card = 3 := by omega
  rcases hcases with h0 | h1 | h2 | h3
  · have hNe : N = ∅ := Finset.card_eq_zero.mp h0
    obtain ⟨c⟩ := hK.nonempty
    refine ⟨c, fun v => (hK.preconnected c (t v)).some, ?_, ?_⟩
    · intro v hv; rw [hNe] at hv; cases hv
    · intro v₁ hv₁; rw [hNe] at hv₁; cases hv₁
  · obtain ⟨v₁, rfl⟩ := Finset.card_eq_one.mp h1
    refine ⟨t v₁, fun v => if hv : v = v₁ then hv ▸ .nil else (hK.preconnected (t v₁) (t v)).some,
      ?_, ?_⟩
    · intro v hv
      have hvv : v = v₁ := Finset.mem_singleton.mp hv
      subst hvv; simp only [↓reduceDIte]; exact .nil
    · intro u hu w hw hne
      have hu1 := Finset.mem_singleton.mp hu
      have hw1 := Finset.mem_singleton.mp hw
      exact (hne (hu1.trans hw1.symm)).elim
  · obtain ⟨v₁, v₂, hne12, rfl⟩ := Finset.card_eq_two.mp h2
    let p2p := (hK.preconnected (t v₁) (t v₂)).some.toPath
    let p2 : K.Walk (t v₁) (t v₂) := p2p.1
    have hp2 : p2.IsPath := p2p.2
    let p : ∀ v : ℕ, K.Walk (t v₁) (t v) := fun v =>
      if hv1 : v = v₁ then hv1 ▸ .nil
      else if hv2 : v = v₂ then hv2 ▸ p2
      else (hK.preconnected (t v₁) (t v)).some
    refine ⟨t v₁, p, ?_, ?_⟩
    · intro v hv
      rcases Finset.mem_insert.mp hv with rfl | hv'
      · simp only [p, ↓reduceDIte]; exact .nil
      · have hv2 : v = v₂ := Finset.mem_singleton.mp hv'
        subst hv2; simp only [p, hne12.symm, ↓reduceDIte]; exact hp2
    · intro u hu w hw hne x hxu hxw
      rcases Finset.mem_insert.mp hu with rfl | hu'
      · simp only [p, ↓reduceDIte, SimpleGraph.Walk.support_nil, List.mem_singleton] at hxu
        exact hxu
      · have hu2 : u = v₂ := Finset.mem_singleton.mp hu'
        subst hu2
        rcases Finset.mem_insert.mp hw with rfl | hw'
        · simp only [p, ↓reduceDIte, SimpleGraph.Walk.support_nil, List.mem_singleton] at hxw
          exact hxw
        · exact (hne (Finset.mem_singleton.mp hw').symm).elim
  · obtain ⟨v₁, v₂, v₃, h12, h13, h23, rfl⟩ := Finset.card_eq_three.mp h3
    let Qp := (hK.preconnected (t v₁) (t v₂)).some.toPath
    let Q : K.Walk (t v₁) (t v₂) := Qp.1
    have hQ : Q.IsPath := Qp.2
    let Rp := (hK.preconnected (t v₃) (t v₁)).some.toPath
    let R : K.Walk (t v₃) (t v₁) := Rp.1
    have hR : R.IsPath := Rp.2
    obtain ⟨c, R', hcQ, hR'_path, _, hR'_first⟩ :=
      walk_first_hit R hR (S := {x | x ∈ Q.support}) (SimpleGraph.Walk.start_mem_support Q)
    have hcQ_mem : c ∈ Q.support := hcQ
    let p1 : K.Walk c (t v₁) := (Q.takeUntil c hcQ_mem).reverse
    let p2 : K.Walk c (t v₂) := Q.dropUntil c hcQ_mem
    let p3 : K.Walk c (t v₃) := R'.reverse
    have hp1 : p1.IsPath := (hQ.takeUntil hcQ_mem).reverse
    have hp2 : p2.IsPath := hQ.dropUntil hcQ_mem
    have hp3 : p3.IsPath := hR'_path.reverse
    have hp1_sub : ∀ x ∈ p1.support, x ∈ Q.support := fun x hx => by
      rw [SimpleGraph.Walk.support_reverse, List.mem_reverse] at hx
      exact SimpleGraph.Walk.support_takeUntil_subset_support Q hcQ_mem hx
    have hp2_sub : ∀ x ∈ p2.support, x ∈ Q.support := fun x hx =>
      SimpleGraph.Walk.support_dropUntil_subset_support Q hcQ_mem hx
    have hp3_hit : ∀ x ∈ p3.support, x ∈ Q.support → x = c := fun x hx hxQ => by
      rw [SimpleGraph.Walk.support_reverse, List.mem_reverse] at hx
      exact hR'_first x hx hxQ
    let p : ∀ v : ℕ, K.Walk c (t v) := fun v =>
      if hv1 : v = v₁ then hv1 ▸ p1
      else if hv2 : v = v₂ then hv2 ▸ p2
      else if hv3 : v = v₃ then hv3 ▸ p3
      else (hK.preconnected c (t v)).some
    refine ⟨c, p, ?_, ?_⟩
    · intro v hv
      simp only [Finset.mem_insert, Finset.mem_singleton] at hv
      rcases hv with rfl | rfl | rfl
      · simp only [p, ↓reduceDIte]; exact hp1
      · simp only [p, h12.symm, ↓reduceDIte]; exact hp2
      · simp only [p, h13.symm, h23.symm, ↓reduceDIte]; exact hp3
    · intro u hu w hw hne x hxu hxw
      simp only [Finset.mem_insert, Finset.mem_singleton] at hu hw
      rcases hu with rfl | rfl | rfl <;> rcases hw with rfl | rfl | rfl
      · exact (hne rfl).elim
      · simp only [p, ↓reduceDIte, h12.symm] at hxu hxw
        exact walk_split_inter_eq Q hQ hcQ_mem x hxu hxw
      · simp only [p, ↓reduceDIte, h13.symm, h23.symm] at hxu hxw
        exact hp3_hit x hxw (hp1_sub x hxu)
      · simp only [p, ↓reduceDIte, h12.symm] at hxu hxw
        exact walk_split_inter_eq Q hQ hcQ_mem x hxw hxu
      · exact (hne rfl).elim
      · simp only [p, h12.symm, h13.symm, h23.symm, ↓reduceDIte] at hxu hxw
        exact hp3_hit x hxw (hp2_sub x hxu)
      · simp only [p, ↓reduceDIte, h13.symm, h23.symm] at hxu hxw
        exact hp3_hit x hxu (hp1_sub x hxw)
      · simp only [p, h12.symm, h13.symm, h23.symm, ↓reduceDIte] at hxu hxw
        exact hp3_hit x hxu (hp2_sub x hxw)
      · exact (hne rfl).elim

private lemma exists_edge_idx_of_adj (G : Graph) {u v : ℕ} (hadj : G.adj.Adj u v) :
    ∃ j : Fin G.m, Joins (G.edge j) u v := by
  rcases hadj with ⟨_, e, he, hjoins⟩
  obtain ⟨j, hj, hje⟩ := List.mem_iff_getElem.mp he
  exact ⟨⟨j, hj⟩, by change Joins (G.edges[j]'hj) u v; rw [hje]; exact hjoins⟩

private lemma walk_isPath_cast {V : Type*} {K : SimpleGraph V} {a b c : V} (h : b = c)
    (p : K.Walk a b) (hp : p.IsPath) : (h ▸ p).IsPath := by
  subst h; exact hp

private lemma mem_support_cast {V : Type*} {K : SimpleGraph V} {a b c : V} (h : b = c)
    (p : K.Walk a b) {x : V} (hx : x ∈ (h ▸ p).support) : x ∈ p.support := by
  subst h; exact hx

/-- Extract a list of edge indices of `G` witnessing each step of a walk in `G.adj.induce B`. -/
private noncomputable def walkEdgeIndices (G : Graph) {B : Set ℕ} :
    ∀ {a b : B}, (G.adj.induce B).Walk a b → List ℕ
  | _, _, .nil => []
  | _, _, .cons hadj p =>
    (exists_edge_idx_of_adj G hadj).choose.1 :: walkEdgeIndices G p

private lemma walkEdgeIndices_length (G : Graph) {B : Set ℕ} {a b : B}
    (p : (G.adj.induce B).Walk a b) :
    (walkEdgeIndices G p).length = p.length := by
  induction p with
  | nil => rfl
  | cons _ _ ih => simp [walkEdgeIndices, ih]

private lemma walk_head_val {G : Graph} {B : Set ℕ} {a b : B}
    (p : (G.adj.induce B).Walk a b) :
    (p.support.map Subtype.val).getD 0 0 = a.1 := by
  cases hsp : p.support with
  | nil => exact absurd hsp (SimpleGraph.Walk.support_ne_nil _)
  | cons x xs =>
    have hx : x = a := by
      have hh := SimpleGraph.Walk.head_support p
      have h' : (x :: xs).head (List.cons_ne_nil x xs) = a := by simpa [hsp] using hh
      exact h'
    simp [hx]

private lemma walkEdgeIndices_spec (G : Graph) {B : Set ℕ} {a b : B}
    (p : (G.adj.induce B).Walk a b) :
    ∀ (i : ℕ) (hi : i < (walkEdgeIndices G p).length),
      ∃ h : (walkEdgeIndices G p)[i]'hi < G.m,
        Joins (G.edge ⟨(walkEdgeIndices G p)[i]'hi, h⟩)
          ((p.support.map Subtype.val).getD i 0)
          ((p.support.map Subtype.val).getD (i + 1) 0) := by
  induction p with
  | nil => intro i hi; simp [walkEdgeIndices] at hi
  | @cons u v w hadj p' ih =>
    intro i hi
    cases i with
    | zero =>
      simp only [walkEdgeIndices, List.getElem_cons_zero]
      refine ⟨(exists_edge_idx_of_adj G hadj).choose.2, ?_⟩
      have hspec := (exists_edge_idx_of_adj G hadj).choose_spec
      have hhead := walk_head_val p'
      simpa [SimpleGraph.Walk.support_cons, hhead] using hspec
    | succ i' =>
      simp only [walkEdgeIndices, List.getElem_cons_succ, SimpleGraph.Walk.support_cons,
        List.map_cons, List.getD_cons_succ]
      exact ih i' (by simpa [walkEdgeIndices] using hi)

private lemma getLastD_eq_getLast (l : List ℕ) (d : ℕ) (hne : l ≠ []) :
    l.getLastD d = l.getLast hne := by
  induction l with
  | nil => exact (hne rfl).elim
  | cons a t ih =>
    cases t with
    | nil => rfl
    | cons b t' => exact ih (List.cons_ne_nil b t')

/-- Combine a simple path `p` in `B₁` from `c₁` to `a₁`, a bridging edge `eIdx < G.m` joining
`a₁` and `a₂`, and the reverse of a simple path `q` in `B₂` from `c₂` to `a₂` (with `B₁ ∩ B₂ = ∅`)
into a valid `MinorDecomp.Path` in `G` from `c₁` to `c₂`. -/
private noncomputable def bridgePath (G : Graph) {B₁ B₂ : Set ℕ}
    {c₁ a₁ : B₁} {c₂ a₂ : B₂}
    (p : (G.adj.induce B₁).Walk c₁ a₁) (q : (G.adj.induce B₂).Walk c₂ a₂)
    (eIdx : ℕ) : Path where
  verts := p.support.map Subtype.val ++ q.reverse.support.map Subtype.val
  edges := walkEdgeIndices G p ++ [eIdx] ++ walkEdgeIndices G q.reverse

private lemma bridgePath_props (G : Graph) {B₁ B₂ : Set ℕ}
    (hB₁_lt : ∀ v ∈ B₁, v < G.n) (hB₂_lt : ∀ v ∈ B₂, v < G.n)
    (hdisj : Disjoint B₁ B₂)
    {c₁ a₁ : B₁} {c₂ a₂ : B₂}
    (p : (G.adj.induce B₁).Walk c₁ a₁) (hp : p.IsPath)
    (q : (G.adj.induce B₂).Walk c₂ a₂) (hq : q.IsPath)
    {eIdx : ℕ} (he_lt : eIdx < G.m) (he_joins : Joins (G.edge ⟨eIdx, he_lt⟩) a₁.1 a₂.1) :
    let P := bridgePath G p q eIdx
    P.IsPathIn G {x | x < G.n} {e | e < G.m} ∧
    P.first = c₁.1 ∧ P.last = c₂.1 ∧
    (∀ x ∈ P.verts, x ∈ p.support.map Subtype.val ∨ x ∈ q.support.map Subtype.val) ∧
    (∀ x ∈ P.inner, (x ∈ p.support.map Subtype.val ∧ x ≠ c₁.1) ∨
                    (x ∈ q.support.map Subtype.val ∧ x ≠ c₂.1)) := by
  intro P
  set L₁ : List ℕ := p.support.map Subtype.val
  set L₂ : List ℕ := q.reverse.support.map Subtype.val
  have hL₁_ne : L₁ ≠ [] := fun h => SimpleGraph.Walk.support_ne_nil p (List.map_eq_nil_iff.mp h)
  have hL₂_ne : L₂ ≠ [] := fun h => SimpleGraph.Walk.support_ne_nil q.reverse (List.map_eq_nil_iff.mp h)
  have hL₁_len : L₁.length = p.length + 1 := by
    simp [L₁, SimpleGraph.Walk.length_support]
  have hL₂_len : L₂.length = q.length + 1 := by
    simp [L₂, SimpleGraph.Walk.length_support]
  have hL₁_nd : L₁.Nodup := hp.support_nodup.map Subtype.val_injective
  have hL₂_nd : L₂.Nodup := hq.reverse.support_nodup.map Subtype.val_injective
  have hL₁_sub : ∀ x ∈ L₁, x ∈ B₁ := by
    intro x hx; rcases List.mem_map.mp hx with ⟨y, _, rfl⟩; exact y.2
  have hL₂_sub : ∀ x ∈ L₂, x ∈ B₂ := by
    intro x hx; rcases List.mem_map.mp hx with ⟨y, _, rfl⟩; exact y.2
  have hL_disj : ∀ x ∈ L₁, ∀ y ∈ L₂, x ≠ y := fun x hx y hy hxy =>
    Set.disjoint_left.mp hdisj (hL₁_sub x hx) (hxy ▸ hL₂_sub y hy)
  have hL₁_head : L₁.head hL₁_ne = c₁.1 := by
    rw [List.head_eq_getElem_zero, ← List.getD_eq_getElem L₁ 0 (List.length_pos_of_ne_nil hL₁_ne)]
    exact walk_head_val p
  have hL₁_last : L₁.getLast hL₁_ne = a₁.1 := by
    have h := SimpleGraph.Walk.getLast_support p
    show (p.support.map Subtype.val).getLast _ = a₁.1
    rw [List.getLast_map, h]
  have hL₂_head : L₂.head hL₂_ne = a₂.1 := by
    rw [List.head_eq_getElem_zero, ← List.getD_eq_getElem L₂ 0 (List.length_pos_of_ne_nil hL₂_ne)]
    exact walk_head_val q.reverse
  have hL₂_last : L₂.getLast hL₂_ne = c₂.1 := by
    have h := SimpleGraph.Walk.getLast_support q.reverse
    show (q.reverse.support.map Subtype.val).getLast _ = c₂.1
    rw [List.getLast_map, h]
  have hP_verts_eq : P.verts = L₁ ++ L₂ := rfl
  have hP_edges_eq : P.edges = walkEdgeIndices G p ++ [eIdx] ++ walkEdgeIndices G q.reverse := rfl
  have hP_first : P.first = c₁.1 := by
    change (L₁ ++ L₂).headD 0 = c₁.1
    obtain ⟨x, xs, h1⟩ := List.exists_cons_of_ne_nil hL₁_ne
    have hx : x = c₁.1 := by simpa [h1] using hL₁_head
    rw [h1, List.cons_append]; simp [hx]
  have hP_last : P.last = c₂.1 := by
    change (L₁ ++ L₂).getLastD 0 = c₂.1
    have hne : L₁ ++ L₂ ≠ [] := List.append_ne_nil_of_right_ne_nil L₁ hL₂_ne
    rw [getLastD_eq_getLast _ _ hne, List.getLast_append_of_ne_nil _ hL₂_ne]
    exact hL₂_last
  have hP_verts : ∀ x ∈ P.verts, x ∈ p.support.map Subtype.val ∨ x ∈ q.support.map Subtype.val := by
    intro x hx
    rw [hP_verts_eq] at hx
    rcases List.mem_append.mp hx with h1 | h2
    · exact Or.inl h1
    · right
      dsimp only [L₂] at h2
      rw [SimpleGraph.Walk.support_reverse, List.map_reverse, List.mem_reverse] at h2
      exact h2
  have hP_inner : ∀ x ∈ P.inner, (x ∈ p.support.map Subtype.val ∧ x ≠ c₁.1) ∨
      (x ∈ q.support.map Subtype.val ∧ x ≠ c₂.1) := by
    intro x hx
    have hndP : (L₁ ++ L₂).Nodup := List.nodup_append.mpr ⟨hL₁_nd, hL₂_nd, hL_disj⟩
    have hmem_inner : x ∈ (L₁ ++ L₂).tail.dropLast := hx
    have hmem_tail : x ∈ (L₁ ++ L₂).tail := List.mem_of_mem_dropLast hmem_inner
    have hmem_P : x ∈ L₁ ++ L₂ := List.mem_of_mem_tail hmem_tail
    obtain ⟨y, ys, h1⟩ := List.exists_cons_of_ne_nil hL₁_ne
    have hy : y = c₁.1 := by simpa [h1] using hL₁_head
    have hne_c1 : x ≠ c₁.1 := by
      have hnd1 := hndP
      rw [h1, List.cons_append, List.nodup_cons] at hnd1
      have hmt := hmem_tail
      rw [h1, List.cons_append, List.tail_cons] at hmt
      intro hxc
      rw [← hy] at hxc
      exact hnd1.1 (hxc ▸ hmt)
    have hne_c2 : x ≠ c₂.1 := by
      have hne_r : ys ++ L₂ ≠ [] := List.append_ne_nil_of_right_ne_nil ys hL₂_ne
      have hdrop_eq : (L₁ ++ L₂).tail.dropLast = (L₁ ++ L₂).dropLast.tail := by
        rw [h1, List.cons_append, List.tail_cons, List.dropLast_cons_of_ne_nil hne_r,
          List.tail_cons]
      rw [hdrop_eq] at hmem_inner
      have hmem_drop : x ∈ (L₁ ++ L₂).dropLast := List.mem_of_mem_tail hmem_inner
      have hne_all : L₁ ++ L₂ ≠ [] := List.append_ne_nil_of_right_ne_nil L₁ hL₂_ne
      have hsplit : (L₁ ++ L₂).dropLast ++ [(L₁ ++ L₂).getLast hne_all] = L₁ ++ L₂ :=
        List.dropLast_append_getLast hne_all
      have hlast_eq : (L₁ ++ L₂).getLast hne_all = c₂.1 := by
        rw [List.getLast_append_of_ne_nil _ hL₂_ne]; exact hL₂_last
      rw [← hsplit, hlast_eq, List.nodup_append] at hndP
      intro hxc
      exact hndP.2.2 x hmem_drop c₂.1 (List.mem_singleton_self _) hxc
    rcases hP_verts x hmem_P with h1' | h2'
    · exact Or.inl ⟨h1', hne_c1⟩
    · exact Or.inr ⟨h2', hne_c2⟩
  refine ⟨⟨List.append_ne_nil_of_left_ne_nil hL₁_ne L₂,
    List.nodup_append.mpr ⟨hL₁_nd, hL₂_nd, hL_disj⟩, ?_, ?_, ?_⟩,
    hP_first, hP_last, hP_verts, hP_inner⟩
  · rw [hP_edges_eq, hP_verts_eq]
    simp only [List.length_append, List.length_singleton, walkEdgeIndices_length,
      SimpleGraph.Walk.length_reverse, hL₁_len, hL₂_len]
    omega
  · intro v hv
    rw [hP_verts_eq] at hv
    rcases List.mem_append.mp hv with h1 | h2
    · exact hB₁_lt v (hL₁_sub v h1)
    · exact hB₂_lt v (hL₂_sub v h2)
  · intro i
    have hE₁ : (walkEdgeIndices G p).length = p.length := walkEdgeIndices_length G p
    have hi' : i.1 < (walkEdgeIndices G p ++ [eIdx] ++ walkEdgeIndices G q.reverse).length := i.2
    by_cases hi1 : i.1 < p.length
    · have hi1' : i.1 < (walkEdgeIndices G p).length := by omega
      have hlen1 : i.1 < (walkEdgeIndices G p ++ [eIdx]).length := by simp [hE₁]; omega
      have hgetE : P.edges[i] = (walkEdgeIndices G p)[i.1]'hi1' := by
        change (walkEdgeIndices G p ++ [eIdx] ++ walkEdgeIndices G q.reverse)[i.1]'hi' = _
        rw [List.getElem_append_left hlen1, List.getElem_append_left hi1']
      have hv1 : P.verts.getD i.1 0 = L₁.getD i.1 0 := by
        rw [hP_verts_eq, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
          List.getElem?_append_left (by omega)]
      have hv2 : P.verts.getD (i.1 + 1) 0 = L₁.getD (i.1 + 1) 0 := by
        rw [hP_verts_eq, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
          List.getElem?_append_left (by omega)]
      obtain ⟨hmlt, hjoins⟩ := walkEdgeIndices_spec G p i.1 hi1'
      refine ⟨hgetE ▸ hmlt, hgetE ▸ hmlt, ?_⟩
      rw [hv1, hv2]; convert hjoins using 2; exact Fin.ext hgetE
    · by_cases hi2 : i.1 = p.length
      · have hlen1 : i.1 < (walkEdgeIndices G p ++ [eIdx]).length := by simp [hE₁]; omega
        have hle_p : (walkEdgeIndices G p).length ≤ i.1 := by omega
        have hgetE : P.edges[i] = eIdx := by
          change (walkEdgeIndices G p ++ [eIdx] ++ walkEdgeIndices G q.reverse)[i.1]'hi' = eIdx
          rw [List.getElem_append_left hlen1, List.getElem_append_right hle_p]
          simp [hE₁, hi2]
        have hv1 : P.verts.getD i.1 0 = a₁.1 := by
          rw [hP_verts_eq, List.getD_eq_getElem?_getD, List.getElem?_append_left (by omega),
            List.getElem?_eq_getElem (by omega), Option.getD_some]
          have hlast : L₁[L₁.length - 1]'(by omega) = a₁.1 := by
            rw [← List.getLast_eq_getElem hL₁_ne]; exact hL₁_last
          convert hlast using 2; omega
        have hv2 : P.verts.getD (i.1 + 1) 0 = a₂.1 := by
          rw [hP_verts_eq, List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega),
            show i.1 + 1 - L₁.length = 0 by omega,
            List.getElem?_eq_getElem (by omega), Option.getD_some]
          rw [← List.head_eq_getElem_zero hL₂_ne]; exact hL₂_head
        refine ⟨hgetE ▸ he_lt, hgetE ▸ he_lt, ?_⟩
        rw [hv1, hv2]; convert he_joins using 2; exact Fin.ext hgetE
      · let k := i.1 - (p.length + 1)
        have hk : k < (walkEdgeIndices G q.reverse).length := by
          simp only [List.length_append, List.length_singleton, hE₁] at hi'
          omega
        have hle1 : (walkEdgeIndices G p ++ [eIdx]).length ≤ i.1 := by simp [hE₁]; omega
        have hgetE : P.edges[i] = (walkEdgeIndices G q.reverse)[k]'hk := by
          change (walkEdgeIndices G p ++ [eIdx] ++ walkEdgeIndices G q.reverse)[i.1]'hi' = _
          rw [List.getElem_append_right hle1]
          congr 1; simp [hE₁, k]
        have hv1 : P.verts.getD i.1 0 = L₂.getD k 0 := by
          rw [hP_verts_eq, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
            List.getElem?_append_right (by omega)]
          congr 2; omega
        have hv2 : P.verts.getD (i.1 + 1) 0 = L₂.getD (k + 1) 0 := by
          rw [hP_verts_eq, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
            List.getElem?_append_right (by omega)]
          congr 2; omega
        obtain ⟨hmlt, hjoins⟩ := walkEdgeIndices_spec G q.reverse k hk
        refine ⟨hgetE ▸ hmlt, hgetE ▸ hmlt, ?_⟩
        rw [hv1, hv2]; convert hjoins using 2; exact Fin.ext hgetE

end ClawHelpers

section ElemWallSubcubic

open Classical

/-- Every vertex of the elementary `Q × Q` wall has degree at most `3`. -/
private lemma elemWallAdj_deg_le_three (Q u : ℕ) (hu : u ∈ elemWallVerts Q Q) :
    ((elemWallVerts Q Q).filter fun v => (elemWallAdj Q Q).Adj u v).card ≤ 3 := by
  obtain ⟨i, j, rfl, hi, hj, _⟩ := mem_elemWallVerts_iff.mp hu
  let vVert : ℕ :=
    if i % 2 = j % 2 then gridVertex (2 * Q) (i + 1) j else gridVertex (2 * Q) (i - 1) j
  let cand : Finset ℕ := {gridVertex (2 * Q) i (j - 1), gridVertex (2 * Q) i (j + 1), vVert}
  have hsub : ((elemWallVerts Q Q).filter fun v => (elemWallAdj Q Q).Adj (gridVertex (2 * Q) i j) v) ⊆
      cand := by
    intro v hv
    rcases (Finset.mem_filter.mp hv).2 with ⟨i₁, j₁, i₂, j₂, hu_eq, rfl, hi₁, hj₁, hi₂, hj₂, _, _, hdir⟩
    obtain ⟨rfl, rfl⟩ := gridVertex_inj hj hj₁ hu_eq
    simp only [cand, vVert, Finset.mem_insert, Finset.mem_singleton]
    rcases hdir with ⟨rfl, hstep⟩ | ⟨rfl, hstep⟩
    · rcases hstep with rfl | hstep'
      · exact Or.inr (Or.inl rfl)
      · exact Or.inl (by congr 1; omega)
    · rcases hstep with ⟨rfl, hpar⟩ | ⟨hstep', hpar⟩
      · exact Or.inr (Or.inr (by simp [hpar]))
      · have hne : ¬ (i % 2 = j % 2) := by omega
        exact Or.inr (Or.inr (by simp only [hne, ↓reduceIte]; congr 1; omega))
  calc ((elemWallVerts Q Q).filter fun v => (elemWallAdj Q Q).Adj (gridVertex (2 * Q) i j) v).card
      ≤ cand.card := Finset.card_le_card hsub
    _ ≤ 3 := by
      calc cand.card
          ≤ ({gridVertex (2 * Q) i (j + 1), vVert} : Finset ℕ).card + 1 := Finset.card_insert_le _ _
        _ ≤ ({vVert} : Finset ℕ).card + 1 + 1 := Nat.add_le_add_right (Finset.card_insert_le _ _) 1
        _ = 3 := by simp

/-- Every vertex of `elemWallVerts Q Q` is a valid vertex `< (2 * Q) * (2 * Q)` of
`grid (2 * Q) (2 * Q)`. -/
private lemma elemWallVerts_lt_doubleGrid {Q u : ℕ} (hu : u ∈ elemWallVerts Q Q) :
    u < (grid (2 * Q) (2 * Q)).n := by
  obtain ⟨i, j, rfl, hi, hj, _⟩ := mem_elemWallVerts_iff.mp hu
  exact gridVertex_lt (by omega) hj

/-- Every edge of `elemWallAdj Q Q` is an edge of `grid (2 * Q) (2 * Q)`. -/
private lemma elemWallAdj_le_doubleGrid (Q : ℕ) :
    elemWallAdj Q Q ≤ (grid (2 * Q) (2 * Q)).adj := by
  rintro u v ⟨i₁, j₁, i₂, j₂, rfl, rfl, hi₁, hj₁, hi₂, hj₂, _, _, hdir⟩
  rw [grid_adj_iff (by omega) hj₁ (by omega) hj₂]
  rcases hdir with ⟨heq, hstep⟩ | ⟨heq, hstep⟩
  · exact Or.inl ⟨heq, hstep⟩
  · exact Or.inr ⟨heq, hstep.imp And.left And.left⟩

end ElemWallSubcubic

public section

/-- **Wall extraction from a `(2Q) × (2Q)` grid minor**: for every `2 ≤ Q` and every valid graph
`G`, if `grid (2 * Q) (2 * Q)` is a minor of `G`, then `G` contains a `Q × Q` wall. -/
theorem preserver_wall_of_grid_minor {Q : ℕ} (hQ : 2 ≤ Q) {G : Graph} (_hG : G.IsValid)
    (hm : (grid (2 * Q) (2 * Q)).HasMinor G) :
    Nonempty (Wall G Q Q) := by
  classical
  obtain ⟨M, _, _, hM_lt, hM_conn, hM_disj, hM_edge⟩ := hm
  let H := elemWallAdj Q Q
  let VH := elemWallVerts Q Q
  -- For every unordered edge `s(u, v)` of `H` (with `u, v ∈ VH`), pick an edge index in `G`
  -- joining `M.branchSet u` and `M.branchSet v`.
  have hedge_ex : ∀ e : Sym2 ℕ,
      (∃ u v, u ∈ VH ∧ v ∈ VH ∧ H.Adj u v ∧ e = s(u, v)) →
      ∃ j : Fin G.m, ∀ u v, u ∈ VH → v ∈ VH → H.Adj u v → e = s(u, v) →
        ∃ a ∈ M.branchSet u, ∃ b ∈ M.branchSet v, Joins (G.edge j) a b := by
    intro e ⟨u₀, v₀, hu₀, hv₀, hadj₀, he₀⟩
    have hg_adj : (grid (2 * Q) (2 * Q)).adj.Adj u₀ v₀ := elemWallAdj_le_doubleGrid Q hadj₀
    rcases hg_adj with ⟨_, edgePair, hedgeMem, hjoinsGrid⟩
    obtain ⟨idx, hidx_lt, hidx_eq⟩ := List.mem_iff_getElem.mp hedgeMem
    obtain ⟨hgm, a, ha, b, hb, hjoinsG⟩ := hM_edge ⟨idx, hidx_lt⟩
    refine ⟨⟨M.edge.getD idx 0, hgm⟩, ?_⟩
    intro u v _ _ _ heq
    have hs_eq : s(u₀, v₀) = s(u, v) := he₀.symm.trans heq
    have hge_eq : (grid (2 * Q) (2 * Q)).edge ⟨idx, hidx_lt⟩ = edgePair := hidx_eq
    rw [hge_eq] at ha hb
    rcases hjoinsGrid with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [h1] at ha; rw [h2] at hb
      rcases Sym2.eq_iff.mp hs_eq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact ⟨a, ha, b, hb, hjoinsG⟩
      · exact ⟨b, hb, a, ha, hjoinsG.symm⟩
    · rw [h1] at ha; rw [h2] at hb
      rcases Sym2.eq_iff.mp hs_eq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact ⟨b, hb, a, ha, hjoinsG.symm⟩
      · exact ⟨a, ha, b, hb, hjoinsG⟩
  -- Choose the bridging edge index `eIdx e` and attachment vertex `attach u v ∈ M.branchSet u`.
  let eIdx (e : Sym2 ℕ) : ℕ :=
    if h : ∃ u v, u ∈ VH ∧ v ∈ VH ∧ H.Adj u v ∧ e = s(u, v) then (hedge_ex e h).choose.1 else 0
  have heIdx_lt : ∀ u ∈ VH, ∀ v ∈ VH, H.Adj u v → eIdx s(u, v) < G.m := fun u hu v hv hadj => by
    have h : ∃ u' v', u' ∈ VH ∧ v' ∈ VH ∧ H.Adj u' v' ∧ s(u, v) = s(u', v') := ⟨u, v, hu, hv, hadj, rfl⟩
    simp only [eIdx, h, ↓reduceDIte]
    exact (hedge_ex s(u, v) h).choose.2
  have heIdx_joins : ∀ u (hu : u ∈ VH) v (hv : v ∈ VH) (hadj : H.Adj u v),
      ∃ a ∈ M.branchSet u, ∃ b ∈ M.branchSet v,
        Joins (G.edge ⟨eIdx s(u, v), heIdx_lt u hu v hv hadj⟩) a b := fun u hu v hv hadj => by
    have h : ∃ u' v', u' ∈ VH ∧ v' ∈ VH ∧ H.Adj u' v' ∧ s(u, v) = s(u', v') := ⟨u, v, hu, hv, hadj, rfl⟩
    have hspec := (hedge_ex s(u, v) h).choose_spec u v hu hv hadj rfl
    simpa only [eIdx, h, ↓reduceDIte] using hspec
  -- Since branch sets are pairwise disjoint, for `H.Adj u v` (`u ≠ v`), `G.edge (eIdx s(u, v))`
  -- has a unique endpoint in `M.branchSet u`.
  let attach (u v : ℕ) : ℕ :=
    if h : u ∈ VH ∧ v ∈ VH ∧ H.Adj u v then
      let ep := G.edge ⟨eIdx s(u, v), heIdx_lt u h.1 v h.2.1 h.2.2⟩
      if ep.1 ∈ M.branchSet u then ep.1 else ep.2
    else 0
  have hattach_eq : ∀ u (hu : u ∈ VH) v (hv : v ∈ VH) (hadj : H.Adj u v),
      attach u v =
        let ep := G.edge ⟨eIdx s(u, v), heIdx_lt u hu v hv hadj⟩
        if ep.1 ∈ M.branchSet u then ep.1 else ep.2 := fun u hu v hv hadj => by
    dsimp only [attach]
    split_ifs with h' <;> first | rfl | exact (h' ⟨hu, hv, hadj⟩).elim
  have hattach_mem : ∀ u ∈ VH, ∀ v ∈ VH, H.Adj u v → attach u v ∈ M.branchSet u := by
    intro u hu v hv hadj
    obtain ⟨a, ha, _, _, hjoins⟩ := heIdx_joins u hu v hv hadj
    rw [hattach_eq u hu v hv hadj]
    dsimp only
    split_ifs with h1
    · exact h1
    · rcases hjoins with ⟨he1, _⟩ | ⟨_, he2⟩
      · exact (h1 (he1.symm ▸ ha)).elim
      · exact he2.symm ▸ ha
  have hattach_joins : ∀ u (hu : u ∈ VH) v (hv : v ∈ VH) (hadj : H.Adj u v),
      Joins (G.edge ⟨eIdx s(u, v), heIdx_lt u hu v hv hadj⟩) (attach u v) (attach v u) := by
    intro u hu v hv hadj
    obtain ⟨a, ha, b, hb, hjoins⟩ := heIdx_joins u hu v hv hadj
    have hdisj_uv : Disjoint (M.branchSet u) (M.branchSet v) :=
      hM_disj u (elemWallVerts_lt_doubleGrid hu) v (elemWallVerts_lt_doubleGrid hv) hadj.ne
    set ep := G.edge ⟨eIdx s(u, v), heIdx_lt u hu v hv hadj⟩
    have hau : attach u v = if ep.1 ∈ M.branchSet u then ep.1 else ep.2 :=
      hattach_eq u hu v hv hadj
    have hav : attach v u = if ep.1 ∈ M.branchSet v then ep.1 else ep.2 := by
      rw [hattach_eq v hv u hu hadj.symm]
      have hfin : (⟨eIdx s(v, u), heIdx_lt v hv u hu hadj.symm⟩ : Fin G.m) =
          ⟨eIdx s(u, v), heIdx_lt u hu v hv hadj⟩ :=
        Fin.ext (congrArg eIdx Sym2.eq_swap)
      have hep : G.edge ⟨eIdx s(v, u), heIdx_lt v hv u hu hadj.symm⟩ = ep :=
        congrArg G.edge hfin
      rw [hep]
    rw [hau, hav]
    rcases hjoins with ⟨he1, _⟩ | ⟨he1, _⟩
    · have h1u : ep.1 ∈ M.branchSet u := he1.symm ▸ ha
      have h1notv : ep.1 ∉ M.branchSet v := Set.disjoint_left.mp hdisj_uv h1u
      simp only [h1u, h1notv, ↓reduceIte]
      exact Or.inl ⟨rfl, rfl⟩
    · have h1v : ep.1 ∈ M.branchSet v := he1.symm ▸ hb
      have h1notu : ep.1 ∉ M.branchSet u := Set.disjoint_right.mp hdisj_uv h1v
      simp only [h1notu, h1v, ↓reduceIte]
      exact Or.inr ⟨rfl, rfl⟩
  -- For each `u ∈ VH`, extract a claw inside `M.branchSet u` to `{attach u v | v ∈ N(u)}`.
  have hclaw : ∀ u (hu : u ∈ VH),
      ∃ (c : M.branchSet u)
        (p : ∀ v (hv : v ∈ VH) (hadj : H.Adj u v),
          (G.adj.induce (M.branchSet u)).Walk c ⟨attach u v, hattach_mem u hu v hv hadj⟩),
      (∀ v (hv : v ∈ VH) (hadj : H.Adj u v), (p v hv hadj).IsPath) ∧
      (∀ v₁ (hv₁ : v₁ ∈ VH) (hadj₁ : H.Adj u v₁) v₂ (hv₂ : v₂ ∈ VH) (hadj₂ : H.Adj u v₂),
        v₁ ≠ v₂ → ∀ x, x ∈ (p v₁ hv₁ hadj₁).support → x ∈ (p v₂ hv₂ hadj₂).support → x = c) := by
    intro u hu
    have hconn_u : (G.adj.induce (M.branchSet u)).Connected :=
      hM_conn u (elemWallVerts_lt_doubleGrid hu)
    obtain ⟨w₀⟩ := hconn_u.nonempty
    let N_u : Finset ℕ := VH.filter fun v => H.Adj u v
    have hN_card : N_u.card ≤ 3 := elemWallAdj_deg_le_three Q u hu
    let t_u : ℕ → M.branchSet u := fun v =>
      if hv : v ∈ VH ∧ H.Adj u v then ⟨attach u v, hattach_mem u hu v hv.1 hv.2⟩ else w₀
    obtain ⟨c, p₀, hp_path, hp_inter⟩ := exists_claw_in_connected hconn_u N_u hN_card t_u
    have ht_eq : ∀ v (hv : v ∈ VH) (hadj : H.Adj u v),
        t_u v = ⟨attach u v, hattach_mem u hu v hv hadj⟩ := fun v hv hadj => by
      dsimp only [t_u]
      split_ifs with h'
      · rfl
      · exact (h' ⟨hv, hadj⟩).elim
    refine ⟨c, fun v hv hadj => (ht_eq v hv hadj) ▸ p₀ v, ?_, ?_⟩
    · intro v hv hadj
      exact walk_isPath_cast (ht_eq v hv hadj) (p₀ v) (hp_path v (Finset.mem_filter.mpr ⟨hv, hadj⟩))
    · intro v₁ hv₁ hadj₁ v₂ hv₂ hadj₂ hne x hx1 hx2
      exact hp_inter v₁ (Finset.mem_filter.mpr ⟨hv₁, hadj₁⟩)
        v₂ (Finset.mem_filter.mpr ⟨hv₂, hadj₂⟩) hne x
        (mem_support_cast (ht_eq v₁ hv₁ hadj₁) (p₀ v₁) hx1)
        (mem_support_cast (ht_eq v₂ hv₂ hadj₂) (p₀ v₂) hx2)
  -- Extract the chosen branch vertex `vertMap u` and spoke paths `spoke u v`.
  let hub (u : ℕ) (hu : u ∈ VH) : M.branchSet u := (hclaw u hu).choose
  let spoke (u : ℕ) (hu : u ∈ VH) (v : ℕ) (hv : v ∈ VH) (hadj : H.Adj u v) :
      (G.adj.induce (M.branchSet u)).Walk (hub u hu) ⟨attach u v, hattach_mem u hu v hv hadj⟩ :=
    (hclaw u hu).choose_spec.choose v hv hadj
  have hspoke_path : ∀ u (hu : u ∈ VH) v (hv : v ∈ VH) (hadj : H.Adj u v),
      (spoke u hu v hv hadj).IsPath := fun u hu v hv hadj =>
    (hclaw u hu).choose_spec.choose_spec.1 v hv hadj
  have hspoke_inter : ∀ u (hu : u ∈ VH) v₁ (hv₁ : v₁ ∈ VH) v₂ (hv₂ : v₂ ∈ VH)
      (hadj₁ : H.Adj u v₁) (hadj₂ : H.Adj u v₂), v₁ ≠ v₂ →
      ∀ x, x ∈ (spoke u hu v₁ hv₁ hadj₁).support → x ∈ (spoke u hu v₂ hv₂ hadj₂).support →
        x = hub u hu := fun u hu v₁ hv₁ v₂ hv₂ hadj₁ hadj₂ hne x hx1 hx2 =>
    (hclaw u hu).choose_spec.choose_spec.2 v₁ hv₁ hadj₁ v₂ hv₂ hadj₂ hne x hx1 hx2
  let vertMap : ℕ → ℕ := fun u => if hu : u ∈ VH then (hub u hu).1 else 0
  have hvertMap_eq : ∀ u (hu : u ∈ VH), vertMap u = (hub u hu).1 := fun u hu => by
    simp only [vertMap, hu, ↓reduceDIte]
  -- Orient each unordered edge `s(u, v)` canonically by `u < v`.
  let mkEdgePath (u v : ℕ) : Path :=
    if h : u ∈ VH ∧ v ∈ VH ∧ H.Adj u v then
      if u < v then
        bridgePath G (spoke u h.1 v h.2.1 h.2.2) (spoke v h.2.1 u h.1 h.2.2.symm) (eIdx s(u, v))
      else
        bridgePath G (spoke v h.2.1 u h.1 h.2.2.symm) (spoke u h.1 v h.2.1 h.2.2) (eIdx s(v, u))
    else ⟨[], []⟩
  have hmkEdgePath_symm : ∀ u v, mkEdgePath u v = mkEdgePath v u := by
    intro u v
    by_cases h1 : u ∈ VH ∧ v ∈ VH ∧ H.Adj u v
    · have h2 : v ∈ VH ∧ u ∈ VH ∧ H.Adj v u := ⟨h1.2.1, h1.1, h1.2.2.symm⟩
      have hne : u ≠ v := h1.2.2.ne
      dsimp only [mkEdgePath]
      split_ifs <;> first | rfl | omega
    · have h2 : ¬ (v ∈ VH ∧ u ∈ VH ∧ H.Adj v u) := fun ⟨hv, hu, hadj⟩ => h1 ⟨hu, hv, hadj.symm⟩
      dsimp only [mkEdgePath]
      split_ifs; rfl
  let edgePath : Sym2 ℕ → Path := Sym2.lift ⟨mkEdgePath, hmkEdgePath_symm⟩
  -- Helper summarizing the properties of `edgePath s(u, v)`.
  have hedgePath_spec : ∀ u (hu : u ∈ VH) v (hv : v ∈ VH) (hadj : H.Adj u v),
      let P := edgePath s(u, v)
      P.IsPathIn G {x | x < G.n} {e | e < G.m} ∧
      ((P.first = vertMap u ∧ P.last = vertMap v) ∨ (P.first = vertMap v ∧ P.last = vertMap u)) ∧
      (∀ x ∈ P.verts, x ∈ (spoke u hu v hv hadj).support.map Subtype.val ∨
                      x ∈ (spoke v hv u hu hadj.symm).support.map Subtype.val) ∧
      (∀ x ∈ P.inner, (x ∈ (spoke u hu v hv hadj).support.map Subtype.val ∧ x ≠ vertMap u) ∨
                      (x ∈ (spoke v hv u hu hadj.symm).support.map Subtype.val ∧ x ≠ vertMap v)) := by
    intro u hu v hv hadj
    have hdisj_uv : Disjoint (M.branchSet u) (M.branchSet v) :=
      hM_disj u (elemWallVerts_lt_doubleGrid hu) v (elemWallVerts_lt_doubleGrid hv) hadj.ne
    have hvu_disj : Disjoint (M.branchSet v) (M.branchSet u) := hdisj_uv.symm
    have hlift : edgePath s(u, v) = mkEdgePath u v := Sym2.lift_mk ..
    dsimp only
    rw [hlift]
    dsimp only [mkEdgePath]
    split_ifs with hcond hlt
    · obtain ⟨hP, hfirst, hlast, hverts, hinner⟩ :=
        bridgePath_props G (hM_lt u (elemWallVerts_lt_doubleGrid hu))
          (hM_lt v (elemWallVerts_lt_doubleGrid hv)) hdisj_uv
          (spoke u hu v hv hadj) (hspoke_path u hu v hv hadj)
          (spoke v hv u hu hadj.symm) (hspoke_path v hv u hu hadj.symm)
          (heIdx_lt u hu v hv hadj) (hattach_joins u hu v hv hadj)
      refine ⟨hP, Or.inl ⟨hfirst.trans (hvertMap_eq u hu).symm, hlast.trans (hvertMap_eq v hv).symm⟩,
        hverts, ?_⟩
      simpa only [hvertMap_eq u hu, hvertMap_eq v hv] using hinner
    · obtain ⟨hP, hfirst, hlast, hverts, hinner⟩ :=
        bridgePath_props G (hM_lt v (elemWallVerts_lt_doubleGrid hv))
          (hM_lt u (elemWallVerts_lt_doubleGrid hu)) hvu_disj
          (spoke v hv u hu hadj.symm) (hspoke_path v hv u hu hadj.symm)
          (spoke u hu v hv hadj) (hspoke_path u hu v hv hadj)
          (heIdx_lt v hv u hu hadj.symm) (hattach_joins v hv u hu hadj.symm)
      refine ⟨hP, Or.inr ⟨hfirst.trans (hvertMap_eq v hv).symm, hlast.trans (hvertMap_eq u hu).symm⟩,
        fun x hx => (hverts x hx).symm, ?_⟩
      intro x hx
      rcases hinner x hx with h1 | h2
      · exact Or.inr ⟨h1.1, by rw [hvertMap_eq v hv]; exact h1.2⟩
      · exact Or.inl ⟨h2.1, by rw [hvertMap_eq u hu]; exact h2.2⟩
    · exact (hcond ⟨hu, hv, hadj⟩).elim
  -- Assemble the `Subdivision` and convert it to a `Wall G Q Q`.
  let S : Subdivision (elemWallAdj Q Q) (elemWallVerts Q Q) G :=
    { vertMap := vertMap
      edgePath := edgePath
      vertMap_lt := fun u hu => by
        rw [hvertMap_eq u hu]
        exact hM_lt u (elemWallVerts_lt_doubleGrid hu) (hub u hu).1 (hub u hu).2
      vertMap_inj := fun u hu v hv heq => by
        by_contra hne
        have hdisj := hM_disj u (elemWallVerts_lt_doubleGrid hu) v (elemWallVerts_lt_doubleGrid hv) hne
        rw [hvertMap_eq u hu, hvertMap_eq v hv] at heq
        exact Set.disjoint_left.mp hdisj (hub u hu).2 (heq ▸ (hub v hv).2)
      edgePath_valid := fun u hu v hv hadj =>
        let h := hedgePath_spec u hu v hv hadj
        ⟨h.1, h.2.1⟩
      edgePath_disjoint := fun u₁ hu₁ v₁ hv₁ hadj₁ u₂ hu₂ v₂ hv₂ hadj₂ hne x hx1 hx2 => by
        have hclash : ∀ a (ha : a ∈ VH) b (hb : b ∈ VH) (hab : H.Adj a b),
            s(a, b) ≠ s(u₂, v₂) →
            x ∈ (spoke a ha b hb hab).support.map Subtype.val → x ≠ vertMap a → False := by
          intro a ha b hb hab hne_ab hxa hne_a
          rcases List.mem_map.mp hxa with ⟨xa, hxa_sp, rfl⟩
          have hverts2 := (hedgePath_spec u₂ hu₂ v₂ hv₂ hadj₂).2.2.1 xa.1 hx2
          have hmem_spoke : ∀ c (hc : c ∈ VH) d (hd : d ∈ VH) (hcd : H.Adj c d),
              s(a, b) ≠ s(c, d) →
              xa.1 ∈ (spoke c hc d hd hcd).support.map Subtype.val → False := by
            intro c hc d hd hcd hne_cd hxc
            rcases List.mem_map.mp hxc with ⟨xc, hxc_sp, hxeq⟩
            have hac : a = c := by
              by_contra hne_ac
              have hd_ac := hM_disj a (elemWallVerts_lt_doubleGrid ha) c (elemWallVerts_lt_doubleGrid hc) hne_ac
              exact Set.disjoint_left.mp hd_ac xa.2 (hxeq ▸ xc.2)
            subst hac
            have hbd : b ≠ d := fun h => hne_cd (by rw [h])
            have hxc_eq : xc = xa := Subtype.ext hxeq
            have hx_hub := hspoke_inter a ha b hb d hd hab hcd hbd xa hxa_sp (hxc_eq ▸ hxc_sp)
            exact hne_a (by rw [hvertMap_eq a ha, hx_hub])
          rcases hverts2 with h2u | h2v
          · exact hmem_spoke u₂ hu₂ v₂ hv₂ hadj₂ hne_ab h2u
          · exact hmem_spoke v₂ hv₂ u₂ hu₂ hadj₂.symm (fun h => hne_ab (h.trans Sym2.eq_swap)) h2v
        rcases (hedgePath_spec u₁ hu₁ v₁ hv₁ hadj₁).2.2.2 x hx1 with ⟨hx, hne_u⟩ | ⟨hx, hne_v⟩
        · exact hclash u₁ hu₁ v₁ hv₁ hadj₁ hne hx hne_u
        · exact hclash v₁ hv₁ u₁ hu₁ hadj₁.symm (fun h => hne (Sym2.eq_swap.trans h)) hx hne_v
      inner_disjoint_verts := fun u hu v hv hadj w hw hx => by
        have hcheck : ∀ a (ha : a ∈ VH) b (hb : b ∈ VH) (hab : H.Adj a b),
            vertMap w ∈ (spoke a ha b hb hab).support.map Subtype.val → vertMap w ≠ vertMap a → False := by
          intro a ha b hb hab hmem hne_va
          rcases List.mem_map.mp hmem with ⟨xa, _, hxeq⟩
          have hwa : w = a := by
            by_contra hne_wa
            have hdisj := hM_disj w (elemWallVerts_lt_doubleGrid hw) a (elemWallVerts_lt_doubleGrid ha) hne_wa
            rw [hvertMap_eq w hw] at hxeq
            exact Set.disjoint_left.mp hdisj (hub w hw).2 (hxeq ▸ xa.2)
          subst hwa; exact hne_va rfl
        rcases (hedgePath_spec u hu v hv hadj).2.2.2 (vertMap w) hx with ⟨hm, hn⟩ | ⟨hm, hn⟩
        · exact hcheck u hu v hv hadj hm hn
        · exact hcheck v hv u hu hadj.symm hm hn }
  exact ⟨Wall.ofSubdivision hQ hQ S⟩

/-- Every valid graph with treewidth exceeding `planarForcingBound ((2 * Q) * (2 * Q))`
(`2 ≤ Q`) contains a `Q × Q` wall. -/
theorem wall_of_treewidthGt {Q : ℕ} (hQ : 2 ≤ Q) {G : Graph} (hG : G.IsValid)
    (htw : G.TreewidthGt (planarForcingBound ((2 * Q) * (2 * Q)))) :
    Nonempty (Wall G Q Q) :=
  preserver_wall_of_grid_minor hQ hG (grid_minor_of_treewidthGt hG htw)

/-- Contrapositive form: every valid graph with no `Q × Q` wall (`2 ≤ Q`) admits a tree
decomposition of width at most `planarForcingBound ((2 * Q) * (2 * Q))`. -/
theorem exists_treeDecomp_of_not_wall {Q : ℕ} (hQ : 2 ≤ Q) {G : Graph} (hG : G.IsValid)
    (hno : ¬ Nonempty (Wall G Q Q)) :
    ∃ D : TreeDecomp, D.IsTreeDecomposition G ∧
      D.WidthAtMost (planarForcingBound ((2 * Q) * (2 * Q))) := by
  by_contra hnone
  exact hno (wall_of_treewidthGt hQ hG (Graph.treewidthGt_iff_not_exists_widthAtMost.mpr hnone))

end

end MinorDecomp
