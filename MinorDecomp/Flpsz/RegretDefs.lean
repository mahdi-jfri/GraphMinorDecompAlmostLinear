/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MinorDecomp.Flpsz.FewCrossings
import MinorDecomp.Wram.FastArithHook

/-!
# `[FLPSZ]` Regret Definitions, Spanning Trees, and Disjoint-Interior Helpers

This file lays the groundwork for `[FLPSZ, Lemmas 11.4 and 11.5]`:
- **Definitions 11.11–11.14**: `(ℓ, d₁, d₂)`-`side` `y` regrets (`IsRegretSeg`, `regretSegs`),
  regret cost (`regretCostOfSeg`, `regretCostOfSideQuad`, `regretCostOfWitness`), lexicographic
  cost comparison (`costLt`, `wellFounded_costLt`), and `(ℓ, d₁, d₂, d₃)`-regret-free witnesses
  and solutions (`IsWitnessRegretFree`, `IsRegretFree`).
- **Spanning trees on connected subsets of `Γ`**: `PlaneGraph.exists_spanning_tree`, providing a
  minimal connected spanning subgraph `T` on any connected nonempty finset `J ⊆ Γ.verts` with
  unique simple paths (`p = q`).
- **Disjoint-interior helper for Claim 11.1**: `PlaneGraph.insideFlag_disjoint_of_edges_not_inside`.
- **Walk splitting helper**: `walk_split_at_mem` for splitting a walk at a support vertex.
-/

namespace MinorDecomp

/-! ## Part 1: Regret Definitions (Definitions 11.11–11.14) -/

namespace FlpszInstance

@[expose] public section

/-- An `(ℓ, d₁, d₂)`-`side` `y` regret (`[FLPSZ, Definition 11.11]`, p. 59): an `(ℓ, d₁, d₂)`-`side`
`y` crossing whose two endpoints lie on the **same** boundary frame (`Frame[ℓ + d₁]` for
`exterior`, `Frame[ℓ - d₁]` for `interior`). -/
def IsRegretSeg (I : FlpszInstance) {q : ℕ} (W : Workspace I.D.plane (2 * q))
    (ℓ d₁ d₂ : ℕ) (side : Workspace.SegmentSide) (y : Workspace.Quadrant)
    {H : RootedGraph} (M' : RootedTopoMinor H I.repGraph)
    (e : ℕ × ℕ) (a b : ℕ) : Prop :=
  I.IsCrossingSeg W ℓ d₁ d₂ side y M' e a b ∧
  ∃ hp : e.1 < e.2 ∧ H.graph.adj.Adj e.1 e.2,
    let w := M'.varphi e.1 e.2 hp.1 hp.2
    ∃ (_hab : a ≤ b) (_hb : b ≤ w.length),
      let bd := match side with
        | .exterior => W.frameVerts (ℓ + d₁)
        | .interior => W.frameVerts (ℓ - d₁)
      w.support[a]'(by rw [SimpleGraph.Walk.length_support]; omega) ∈ bd ∧
      w.support[b]'(by rw [SimpleGraph.Walk.length_support]; omega) ∈ bd

open Classical in
/-- The finite set of all `(ℓ, d₁, d₂)`-`side` `y` regrets of a representation witness `M'`. -/
noncomputable def regretSegs (I : FlpszInstance) {q : ℕ} (W : Workspace I.D.plane (2 * q))
    (ℓ d₁ d₂ : ℕ) (side : Workspace.SegmentSide) (y : Workspace.Quadrant)
    {H : RootedGraph} (M' : RootedTopoMinor H I.repGraph) :
    Finset ((ℕ × ℕ) × ℕ × ℕ) :=
  (I.crossingSegs W ℓ d₁ d₂ side y M').filter fun seg =>
    I.IsRegretSeg W ℓ d₁ d₂ side y M' seg.1 seg.2.1 seg.2.2

open Classical in
/-- The set of vertices of a segment `(e, a, b)` along `M'.varphi e`. -/
noncomputable def segVerts (I : FlpszInstance) {H : RootedGraph}
    (M' : RootedTopoMinor H I.repGraph) (seg : (ℕ × ℕ) × ℕ × ℕ) : Finset ℕ :=
  if hp : seg.1.1 < seg.1.2 ∧ H.graph.adj.Adj seg.1.1 seg.1.2 then
    let w := M'.varphi seg.1.1 seg.1.2 hp.1 hp.2
    if h : seg.2.1 ≤ seg.2.2 ∧ seg.2.2 ≤ w.length then
      (walkSlice w seg.2.1 seg.2.2 h.1 h.2).2.2.support.toFinset
    else ∅
  else ∅

open Classical in
/-- The regret cost `(h, t)` of an `(ℓ, d₁, d₂)`-`side` `y` regret `seg`
(`[FLPSZ, Definition 11.12]`, p. 59): `h` is the smallest (for `exterior`) or largest (for
`interior`) frame index `h' ∈ [ℓ - d₂, ℓ + d₂]` hit by `seg`, and `t` is the number of vertices
of `seg` in `Frame[h]`. Returns `(0, 0)` if `seg` hits no frame in `[ℓ - d₂, ℓ + d₂]`. -/
noncomputable def regretCostOfSeg (I : FlpszInstance) {q : ℕ} (W : Workspace I.D.plane (2 * q))
    (ℓ d₂ : ℕ) (side : Workspace.SegmentSide)
    {H : RootedGraph} (M' : RootedTopoMinor H I.repGraph)
    (seg : (ℕ × ℕ) × ℕ × ℕ) : ℕ × ℕ :=
  let vs := I.segVerts M' seg
  let hitFrames := (Finset.Icc (ℓ - d₂) (ℓ + d₂)).filter fun h' =>
    ∃ v ∈ vs, v ∈ W.frameVerts h'
  if hne : hitFrames.Nonempty then
    let h := match side with
      | .exterior => hitFrames.min' hne
      | .interior => hitFrames.max' hne
    (h, (vs.filter fun v => v ∈ W.frameVerts h).card)
  else (0, 0)

/-- Target frame index corresponding to tuple entry `idx : Fin (2 * d₂ + 1)` for `side`:
`ℓ - d₂ + idx` for `exterior` (`ℓ - d₂, …, ℓ + d₂`), and `ℓ + d₂ - idx` for `interior`
(`ℓ + d₂, …, ℓ - d₂`). -/
def regretCostTargetFrame (ℓ d₂ : ℕ) (side : Workspace.SegmentSide) (idx : Fin (2 * d₂ + 1)) : ℕ :=
  match side with
  | .exterior => ℓ - d₂ + idx.1
  | .interior => ℓ + d₂ - idx.1

open Classical in
/-- The `(ℓ, d₁, d₂)`-`side` `y` regret cost tuple of `M'` (`[FLPSZ, Definition 11.12]`, p. 59). -/
noncomputable def regretCostOfSideQuad (I : FlpszInstance) {q : ℕ}
    (W : Workspace I.D.plane (2 * q)) (ℓ d₁ d₂ : ℕ)
    (side : Workspace.SegmentSide) (y : Workspace.Quadrant)
    {H : RootedGraph} (M' : RootedTopoMinor H I.repGraph) : Fin (2 * d₂ + 1) → ℕ :=
  fun idx =>
    let target := regretCostTargetFrame ℓ d₂ side idx
    ((I.regretSegs W ℓ d₁ d₂ side y M').filter fun seg =>
      (I.regretCostOfSeg W ℓ d₂ side M' seg).1 = target).sum fun seg =>
      (I.regretCostOfSeg W ℓ d₂ side M' seg).2

open Classical in
/-- The `(ℓ, d₁, d₂)`-regret cost tuple of `M'` (`[FLPSZ, Definition 11.12]`, p. 59): entry-wise
sum over `side ∈ {exterior, interior}` and `y ∈ {upLeft, upRight, downLeft, downRight}`. -/
noncomputable def regretCostOfWitness (I : FlpszInstance) {q : ℕ}
    (W : Workspace I.D.plane (2 * q)) (ℓ d₁ d₂ : ℕ)
    {H : RootedGraph} (M' : RootedTopoMinor H I.repGraph) : Fin (2 * d₂ + 1) → ℕ :=
  fun idx =>
    I.regretCostOfSideQuad W ℓ d₁ d₂ .exterior .upLeft M' idx +
    I.regretCostOfSideQuad W ℓ d₁ d₂ .exterior .upRight M' idx +
    I.regretCostOfSideQuad W ℓ d₁ d₂ .exterior .downLeft M' idx +
    I.regretCostOfSideQuad W ℓ d₁ d₂ .exterior .downRight M' idx +
    I.regretCostOfSideQuad W ℓ d₁ d₂ .interior .upLeft M' idx +
    I.regretCostOfSideQuad W ℓ d₁ d₂ .interior .upRight M' idx +
    I.regretCostOfSideQuad W ℓ d₁ d₂ .interior .downLeft M' idx +
    I.regretCostOfSideQuad W ℓ d₁ d₂ .interior .downRight M' idx

/-- Lexicographic strict order on `Fin n → ℕ` (`[FLPSZ, Definition 11.13]`, p. 59). -/
def costLt {n : ℕ} (u v : Fin n → ℕ) : Prop :=
  ∃ i : Fin n, (∀ j : Fin n, j < i → u j = v j) ∧ u i < v i

/-- A single witness `M` is `(ℓ, d₁, d₂, d₃)`-regret free (`[FLPSZ, Definition 11.14]`, p. 60):
no `(ℓ, d₁, d₂)`-`side` `y` regret of `I.repWitness M` contains a vertex in `Frame[ℓ - d₃ .. ℓ + d₃]`. -/
def IsWitnessRegretFree (I : FlpszInstance) {q : ℕ} (W : Workspace I.D.plane (2 * q))
    (ℓ d₁ d₂ d₃ : ℕ) {H : RootedGraph} (M : RootedTopoMinor H I.G) : Prop :=
  ∀ (side : Workspace.SegmentSide) (y : Workspace.Quadrant)
    (e : ℕ × ℕ) (a b : ℕ),
    I.IsRegretSeg W ℓ d₁ d₂ side y (I.repWitness M) e a b →
    ∀ v ∈ I.segVerts (I.repWitness M) (e, (a, b)),
      v ∉ W.frameBandVerts ℓ d₃

/-- A solution `S : FolioSolution I` is `(ℓ, d₁, d₂, d₃)`-regret free
(`[FLPSZ, Definition 11.14]`, p. 60). -/
def IsRegretFree (I : FlpszInstance) {q : ℕ} (W : Workspace I.D.plane (2 * q))
    (ℓ d₁ d₂ d₃ : ℕ) (S : FolioSolution I) : Prop :=
  ∀ H (hH : InDeltaFolio I.δ_star I.G H), I.IsWitnessRegretFree W ℓ d₁ d₂ d₃ (S H hH)

end

/-- `costLt` on `Fin n → ℕ` is well-founded (lexicographic induction on `n`). -/
public theorem wellFounded_costLt (n : ℕ) : WellFounded (@costLt n) := by
  induction n with
  | zero =>
    refine ⟨fun u => Acc.intro u fun v ⟨i, _⟩ => Fin.elim0 i⟩
  | succ m ih =>
    have hacc : ∀ (a : ℕ) (tl : Fin m → ℕ),
        Acc (@costLt (m + 1)) (Fin.cons a tl) := by
      intro a
      induction a using Nat.strong_induction_on with
      | _ a iha =>
        intro tl
        induction tl using ih.induction with
        | _ tl ihtl =>
          refine Acc.intro _ fun v hv => ?_
          have hv_eq : v = Fin.cons (v 0) (fun j => v j.succ) := by
            funext k; cases k using Fin.cases <;> rfl
          rw [hv_eq]
          rcases hv with ⟨i, heq, hlt⟩
          cases i using Fin.cases with
          | zero =>
            simp only [Fin.cons_zero] at hlt
            exact iha (v 0) hlt (fun j => v j.succ)
          | succ i' =>
            have h0 : v 0 = a := by
              have := heq 0 (Fin.succ_pos i')
              simpa only [Fin.cons_zero] using this
            rw [h0]
            apply ihtl (fun j => v j.succ)
            refine ⟨i', fun j hj => ?_, ?_⟩
            · have := heq j.succ (Fin.succ_lt_succ_iff.mpr hj)
              simpa only [Fin.cons_succ] using this
            · simpa only [Fin.cons_succ] using hlt
    refine ⟨fun u => ?_⟩
    have hu_eq : u = Fin.cons (u 0) (fun j => u j.succ) := by
      funext k; cases k using Fin.cases <;> rfl
    rw [hu_eq]
    exact hacc (u 0) (fun j => u j.succ)

public theorem mem_regretSegs_iff (I : FlpszInstance) {q : ℕ} (W : Workspace I.D.plane (2 * q))
    (ℓ d₁ d₂ : ℕ) (side : Workspace.SegmentSide) (y : Workspace.Quadrant)
    {H : RootedGraph} (M' : RootedTopoMinor H I.repGraph) (e : ℕ × ℕ) (a b : ℕ) :
    (e, (a, b)) ∈ I.regretSegs W ℓ d₁ d₂ side y M' ↔
      I.IsRegretSeg W ℓ d₁ d₂ side y M' e a b := by
  classical
  simp only [regretSegs, Finset.mem_filter, I.mem_crossingSegs_iff]
  exact ⟨fun h => h.2, fun h => ⟨h.1, h⟩⟩

public theorem regretSegs_subset_crossingSegs (I : FlpszInstance) {q : ℕ}
    (W : Workspace I.D.plane (2 * q)) (ℓ d₁ d₂ : ℕ)
    (side : Workspace.SegmentSide) (y : Workspace.Quadrant)
    {H : RootedGraph} (M' : RootedTopoMinor H I.repGraph) :
    I.regretSegs W ℓ d₁ d₂ side y M' ⊆ I.crossingSegs W ℓ d₁ d₂ side y M' := by
  classical
  exact Finset.filter_subset _ _

public theorem mem_segVerts_iff (I : FlpszInstance) {H : RootedGraph}
    (M' : RootedTopoMinor H I.repGraph) {e : ℕ × ℕ} {a b : ℕ}
    (hp : e.1 < e.2 ∧ H.graph.adj.Adj e.1 e.2)
    (hab : a ≤ b) (hb : b ≤ (M'.varphi e.1 e.2 hp.1 hp.2).length) (v : ℕ) :
    v ∈ I.segVerts M' (e, (a, b)) ↔
      ∃ (k : ℕ) (hk : k ≤ (M'.varphi e.1 e.2 hp.1 hp.2).length), a ≤ k ∧ k ≤ b ∧
        (M'.varphi e.1 e.2 hp.1 hp.2).support[k]'(by rw [SimpleGraph.Walk.length_support]; omega) = v := by
  classical
  unfold segVerts
  rw [dite_eq_left_of_eq_true (eq_true hp), dite_eq_left_of_eq_true (eq_true ⟨hab, hb⟩),
      List.mem_toFinset, mem_walkSlice_support_iff]

end FlpszInstance

/-! ## Part 2: Walk Splitting Helper -/

/-- Splitting any walk `w : G.Walk s t` at a vertex `x ∈ w.support` into `p : G.Walk s x` and
`q : G.Walk x t` with `w = p.append q`. -/
public theorem walk_split_at_mem {V : Type*} {G : SimpleGraph V} {s t x : V}
    (w : G.Walk s t) (hx : x ∈ w.support) :
    ∃ (p : G.Walk s x) (q : G.Walk x t), w = p.append q := by
  induction w with
  | nil =>
    simp only [SimpleGraph.Walk.support_nil, List.mem_singleton] at hx
    subst hx
    exact ⟨.nil, .nil, rfl⟩
  | @cons a b c hab rest ih =>
    rw [SimpleGraph.Walk.support_cons, List.mem_cons] at hx
    rcases hx with rfl | hx
    · exact ⟨.nil, .cons hab rest, rfl⟩
    · obtain ⟨p, q, hEq⟩ := ih hx
      exact ⟨.cons hab p, q, by rw [hEq, SimpleGraph.Walk.cons_append]⟩

/-! ## Part 3: Spanning Trees on Connected Subsets of `Γ` -/

private theorem distinct_paths_have_diff_edge {V : Type*} {G : SimpleGraph V} {u v : V}
    (p q : G.Walk u v) (hp : p.IsPath) (hq : q.IsPath) (hne : p ≠ q) :
    ∃ a b : V, (s(a, b) ∈ p.edges ∧ s(a, b) ∉ q.edges) ∨
      (s(a, b) ∈ q.edges ∧ s(a, b) ∉ p.edges) := by
  induction p with
  | nil =>
    cases q with
    | nil => exact absurd rfl hne
    | @cons _ d _ hud q' =>
      exfalso
      have hnd := hq.support_nodup
      rw [SimpleGraph.Walk.support_cons, List.nodup_cons] at hnd
      exact hnd.1 q'.end_mem_support
  | @cons a c b hac p' ih =>
    cases q with
    | nil =>
      exfalso
      have hnd := hp.support_nodup
      rw [SimpleGraph.Walk.support_cons, List.nodup_cons] at hnd
      exact hnd.1 p'.end_mem_support
    | @cons _ d _ had q' =>
      have hp' : p'.IsPath := by
        have hnd := hp.support_nodup
        rw [SimpleGraph.Walk.support_cons, List.nodup_cons] at hnd
        exact SimpleGraph.Walk.IsPath.mk' hnd.2
      have hq' : q'.IsPath := by
        have hnd := hq.support_nodup
        rw [SimpleGraph.Walk.support_cons, List.nodup_cons] at hnd
        exact SimpleGraph.Walk.IsPath.mk' hnd.2
      by_cases hcd : c = d
      · subst hcd
        have hne' : p' ≠ q' := fun h => hne (by subst h; rfl)
        obtain ⟨x, y, hxy⟩ := ih q' hp' hq' hne'
        have ha_not_p' : a ∉ p'.support := by
          have hnd := hp.support_nodup
          rw [SimpleGraph.Walk.support_cons, List.nodup_cons] at hnd
          exact hnd.1
        have ha_not_q' : a ∉ q'.support := by
          have hnd := hq.support_nodup
          rw [SimpleGraph.Walk.support_cons, List.nodup_cons] at hnd
          exact hnd.1
        refine ⟨x, y, ?_⟩
        rcases hxy with ⟨hin, hout⟩ | ⟨hin, hout⟩
        · left
          refine ⟨by rw [SimpleGraph.Walk.edges_cons]; exact List.mem_cons_of_mem _ hin, fun h => ?_⟩
          rw [SimpleGraph.Walk.edges_cons, List.mem_cons] at h
          rcases h with heq | htail
          · rw [heq] at hin
            exact ha_not_p' (p'.fst_mem_support_of_mem_edges hin)
          · exact hout htail
        · right
          refine ⟨by rw [SimpleGraph.Walk.edges_cons]; exact List.mem_cons_of_mem _ hin, fun h => ?_⟩
          rw [SimpleGraph.Walk.edges_cons, List.mem_cons] at h
          rcases h with heq | htail
          · rw [heq] at hin
            exact ha_not_q' (q'.fst_mem_support_of_mem_edges hin)
          · exact hout htail
      · refine ⟨a, c, Or.inl ⟨by rw [SimpleGraph.Walk.edges_cons]; exact List.mem_cons_self, fun h => ?_⟩⟩
        rw [SimpleGraph.Walk.edges_cons, List.mem_cons] at h
        rcases h with heq | htail
        · rw [Sym2.eq_iff] at heq
          rcases heq with ⟨_, hcd'⟩ | ⟨hac', _⟩
          · exact hcd hcd'
          · exact had.ne hac'
        · have hnd := hq.support_nodup
          rw [SimpleGraph.Walk.support_cons, List.nodup_cons] at hnd
          exact hnd.1 (q'.fst_mem_support_of_mem_edges htail)

private theorem path_split_at_edge {V : Type*} {G : SimpleGraph V} {u v a b : V}
    (p : G.Walk u v) (hp : p.IsPath) (he : s(a, b) ∈ p.edges) :
    (∃ (p₁ : G.Walk u a) (p₂ : G.Walk b v),
      s(a, b) ∉ p₁.edges ∧ s(a, b) ∉ p₂.edges) ∨
    (∃ (p₁ : G.Walk u b) (p₂ : G.Walk a v),
      s(a, b) ∉ p₁.edges ∧ s(a, b) ∉ p₂.edges) := by
  induction p with
  | nil => simp at he
  | @cons x y z hxy rest ih =>
    have hnd := hp.support_nodup
    rw [SimpleGraph.Walk.support_cons, List.nodup_cons] at hnd
    have hrest_p : rest.IsPath := SimpleGraph.Walk.IsPath.mk' hnd.2
    rw [SimpleGraph.Walk.edges_cons, List.mem_cons] at he
    rcases he with heq | htail
    · rw [Sym2.eq_iff] at heq
      rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · left
        refine ⟨.nil, rest, by simp, fun hr => hnd.1 (rest.fst_mem_support_of_mem_edges hr)⟩
      · right
        refine ⟨.nil, rest, by simp, fun hr => hnd.1 (rest.snd_mem_support_of_mem_edges hr)⟩
    · have hne_xy : s(a, b) ≠ s(x, y) := fun h => by
        rw [h] at htail
        exact hnd.1 (rest.fst_mem_support_of_mem_edges htail)
      rcases ih hrest_p htail with ⟨p₁, p₂, h1, h2⟩ | ⟨p₁, p₂, h1, h2⟩
      · left
        refine ⟨.cons hxy p₁, p₂, ?_, h2⟩
        rw [SimpleGraph.Walk.edges_cons, List.mem_cons]
        rintro (h | h)
        · exact hne_xy h
        · exact h1 h
      · right
        refine ⟨.cons hxy p₁, p₂, ?_, h2⟩
        rw [SimpleGraph.Walk.edges_cons, List.mem_cons]
        rintro (h | h)
        · exact hne_xy h
        · exact h1 h

private theorem walk_lift_avoiding_edge {V : Type*} {G : SimpleGraph V} {a b : V}
    (G' : SimpleGraph V) (hG' : ∀ x y, G.Adj x y → s(x, y) ≠ s(a, b) → G'.Adj x y)
    (hab_reach : G'.Reachable a b) :
    ∀ {u v : V}, G.Walk u v → G'.Reachable u v := by
  intro u v w
  induction w with
  | nil => exact SimpleGraph.Reachable.refl _
  | @cons x y z hxy rest ih =>
    by_cases he : s(x, y) = s(a, b)
    · rw [Sym2.eq_iff] at he
      rcases he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hab_reach.trans ih
      · exact hab_reach.symm.trans ih
    · exact (SimpleGraph.Adj.reachable (hG' x y hxy he)).trans ih

/-- **Spanning tree on a connected finset**: given any connected finset `J ⊆ Γ.verts` in a plane
graph `Γ`, there exists a spanning tree `T : FinSimpleGraph` on `J` (`T.verts = J`,
`T.adj ≤ Γ.adj`, connected on `J`, and acyclic: any two simple paths in `T` between the same
endpoints are equal). -/
public theorem PlaneGraph.exists_spanning_tree (Γ : PlaneGraph) (J : Finset ℕ)
    (_hJ_sub : J ⊆ Γ.verts)
    (hJ_conn : ∀ u ∈ J, ∀ v ∈ J, ∃ p : Γ.adj.Walk u v, ∀ x ∈ p.support, x ∈ J) :
    ∃ T : FinSimpleGraph,
      T.verts = J ∧
      T.adj ≤ Γ.adj ∧
      (∀ u ∈ J, ∀ v ∈ J, T.adj.Reachable u v) ∧
      (∀ u v, ∀ p q : T.adj.Walk u v, p.IsPath → q.IsPath → p = q) := by
  classical
  let GoodT : FinSimpleGraph → Prop := fun H =>
    H.verts = J ∧ H.adj ≤ Γ.adj ∧ ∀ u ∈ J, ∀ v ∈ J, H.adj.Reachable u v
  let H₀ : FinSimpleGraph := {
    verts := J
    adj := {
      Adj := fun u v => u ∈ J ∧ v ∈ J ∧ Γ.adj.Adj u v
      symm := ⟨fun _ _ ⟨hu, hv, h⟩ => ⟨hv, hu, h.symm⟩⟩
      loopless := ⟨fun _ ⟨_, _, h⟩ => h.ne rfl⟩
    }
    adj_verts := fun _ _ ⟨hu, hv, _⟩ => ⟨hu, hv⟩
  }
  have hH₀ : GoodT H₀ := by
    refine ⟨rfl, fun _ _ ⟨_, _, h⟩ => h, fun u hu v hv => ?_⟩
    obtain ⟨p, hp⟩ := hJ_conn u hu v hv
    suffices ∀ {x y : ℕ} (w : Γ.adj.Walk x y), (∀ z ∈ w.support, z ∈ J) → H₀.adj.Reachable x y from
      this p hp
    intro x y w
    induction w with
    | nil => intro _; exact SimpleGraph.Reachable.refl _
    | @cons x₁ x₂ x₃ h12 rest ih =>
      intro hw
      have hx1 : x₁ ∈ J := hw x₁ (SimpleGraph.Walk.start_mem_support _)
      have hx2 : x₂ ∈ J := hw x₂ (List.mem_cons_of_mem _ (SimpleGraph.Walk.start_mem_support _))
      have hadj : H₀.adj.Adj x₁ x₂ := ⟨hx1, hx2, h12⟩
      exact (SimpleGraph.Adj.reachable hadj).trans
        (ih fun z hz => hw z (List.mem_cons_of_mem _ hz))
  have hex_k : ∃ k : ℕ, ∃ T : FinSimpleGraph, GoodT T ∧ T.edgePairs.card = k :=
    ⟨H₀.edgePairs.card, H₀, hH₀, rfl⟩
  let kmin := Nat.find hex_k
  obtain ⟨T, ⟨hTv, hTadj, hTconn⟩, hTcard⟩ := Nat.find_spec hex_k
  refine ⟨T, hTv, hTadj, hTconn, fun u v p q hp hq => ?_⟩
  by_contra hne
  -- Get an edge `s(a, b)` in one path and not the other.
  have hdiff : ∃ a b : ℕ, ∃ (p₁ q₁ : T.adj.Walk u v),
      p₁.IsPath ∧ s(a, b) ∈ p₁.edges ∧ s(a, b) ∉ q₁.edges := by
    rcases distinct_paths_have_diff_edge p q hp hq hne with ⟨a, b, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩
    · exact ⟨a, b, p, q, hp, h1, h2⟩
    · exact ⟨a, b, q, p, hq, h1, h2⟩
  obtain ⟨a, b, p₁, q₁, hp₁, hab_in, hab_not⟩ := hdiff
  have hab_adj : T.adj.Adj a b := p₁.adj_of_mem_edges hab_in
  let T' : FinSimpleGraph := {
    verts := T.verts
    adj := {
      Adj := fun x y => T.adj.Adj x y ∧ s(x, y) ≠ s(a, b)
      symm := ⟨fun _ _ ⟨h, hne'⟩ => ⟨h.symm, by rwa [Sym2.eq_swap]⟩⟩
      loopless := ⟨fun _ ⟨h, _⟩ => h.ne rfl⟩
    }
    adj_verts := fun _ _ ⟨h, _⟩ => T.adj_verts _ _ h
  }
  have hlift_no : ∀ {x y : ℕ} (w : T.adj.Walk x y), s(a, b) ∉ w.edges → T'.adj.Reachable x y := by
    intro x y w
    induction w with
    | nil => intro _; exact SimpleGraph.Reachable.refl _
    | @cons x₁ x₂ x₃ h12 rest ih =>
      intro hnot
      rw [SimpleGraph.Walk.edges_cons, List.mem_cons] at hnot
      push Not at hnot
      have hadj' : T'.adj.Adj x₁ x₂ := ⟨h12, hnot.1.symm⟩
      exact (SimpleGraph.Adj.reachable hadj').trans (ih hnot.2)
  have hq₁_reach : T'.adj.Reachable u v := hlift_no q₁ hab_not
  have hab_reach : T'.adj.Reachable a b := by
    rcases path_split_at_edge p₁ hp₁ hab_in with ⟨r₁, r₂, h1, h2⟩ | ⟨r₁, r₂, h1, h2⟩
    · exact (hlift_no r₁ h1).symm.trans (hq₁_reach.trans (hlift_no r₂ h2).symm)
    · exact (hlift_no r₂ h2).trans (hq₁_reach.symm.trans (hlift_no r₁ h1))
  have hT'_good : GoodT T' := by
    refine ⟨hTv, fun x y ⟨h, _⟩ => hTadj h, fun x hx y hy => ?_⟩
    obtain ⟨w⟩ := hTconn x hx y hy
    exact walk_lift_avoiding_edge T'.adj (fun _ _ h hne' => ⟨h, hne'⟩) hab_reach w
  have hsub_ep : T'.edgePairs ⊂ T.edgePairs := by
    rw [Finset.ssubset_iff_subset_ne]
    refine ⟨fun e he => ?_, fun heq => ?_⟩
    · simp only [FinSimpleGraph.edgePairs, Finset.mem_filter, Finset.mem_product] at he ⊢
      exact ⟨he.1, he.2.1, he.2.2.1⟩
    · have ha_ne_b : a ≠ b := hab_adj.ne
      rcases lt_or_gt_of_ne ha_ne_b with hlt | hgt
      · have hmem : (a, b) ∈ T.edgePairs := by
          simp only [FinSimpleGraph.edgePairs, Finset.mem_filter, Finset.mem_product]
          exact ⟨T.adj_verts a b hab_adj, hlt, hab_adj⟩
        rw [← heq] at hmem
        simp only [FinSimpleGraph.edgePairs, Finset.mem_filter] at hmem
        exact hmem.2.2.2 rfl
      · have hmem : (b, a) ∈ T.edgePairs := by
          simp only [FinSimpleGraph.edgePairs, Finset.mem_filter, Finset.mem_product]
          exact ⟨(T.adj_verts a b hab_adj).symm, hgt, hab_adj.symm⟩
        rw [← heq] at hmem
        simp only [FinSimpleGraph.edgePairs, Finset.mem_filter] at hmem
        exact hmem.2.2.2 (Sym2.eq_swap)
  have hlt_card : T'.edgePairs.card < kmin := by
    dsimp only [kmin]
    rw [← hTcard]
    exact Finset.card_lt_card hsub_ep
  exact Nat.find_min hex_k hlt_card ⟨T', hT'_good, rfl⟩

/-! ## Part 4: Disjoint-Interior Helper for Claim 11.1 -/

/-- If two real cycles `C₁, C₂` satisfy:
1. some flag `z₀` lies in `InsideFlag C₁` and NOT in `InsideFlag C₂`, and
2. every edge of `C₂` that is not an edge of `C₁` is NOT in `InsideFlag C₁`,
then `InsideFlag C₁` and `InsideFlag C₂` are **disjoint**. -/
public theorem PlaneGraph.insideFlag_disjoint_of_edges_not_inside (Γ : PlaneGraph)
    {C₁ C₂ : List (Fin Γ.map.F)} (hC₁ : Γ.IsRealCycle C₁)
    (z₀ : Fin Γ.map.F) (hz₀₁ : Γ.InsideFlag C₁ z₀) (hz₀₂ : ¬ Γ.InsideFlag C₂ z₀)
    (hedges : ∀ z : Fin Γ.map.F, Γ.map.toMap.OnCycle C₂ z →
      ¬ Γ.map.toMap.OnCycle C₁ z → ¬ Γ.InsideFlag C₁ z) :
    ∀ f : Fin Γ.map.F, Γ.InsideFlag C₁ f → ¬ Γ.InsideFlag C₂ f := by
  intro f hf1 hf2
  have hsfs : Γ.map.toMap.SameFaceSide C₁ f z₀ := Γ.sameFaceSide_of_insideFlags hC₁ hf1 hz₀₁
  have hlift : ∀ a b : Fin Γ.map.F,
      Γ.map.toMap.SameFaceSide C₁ a b →
      Γ.InsideFlag C₁ a →
      Γ.map.toMap.SameFaceSide C₂ a b := by
    intro a b hab
    induction hab with
    | refl _ => intro _; exact Relation.EqvGen.refl _
    | symm u v huv ih =>
      intro hv1
      have hu1 : Γ.InsideFlag C₁ u := fun hu_out =>
        hv1 (Relation.EqvGen.trans _ _ _ hu_out huv)
      exact (ih hu1).symm
    | trans u v w huv hvw ih1 ih2 =>
      intro hu1
      have hv1 : Γ.InsideFlag C₁ v := fun hv_out =>
        hu1 (Relation.EqvGen.trans _ _ _ hv_out huv.symm)
      exact Relation.EqvGen.trans _ _ _ (ih1 hu1) (ih2 hv1)
    | rel u v huv =>
      intro hu1
      rcases huv with hf | ⟨rfl, hnotC₁⟩
      · exact Relation.EqvGen.rel u v (Or.inl hf)
      · have hnotC₂ : ¬ Γ.map.toMap.OnCycle C₂ u := fun hon => hedges u hon hnotC₁ hu1
        exact Relation.EqvGen.rel u (Γ.map.t2 u) (Or.inr ⟨rfl, hnotC₂⟩)
  have hsfs2 : Γ.map.toMap.SameFaceSide C₂ f z₀ := hlift f z₀ hsfs hf1
  exact hf2 (Relation.EqvGen.trans _ _ _ (Classical.not_not.mp hz₀₂) hsfs2.symm)

end MinorDecomp
