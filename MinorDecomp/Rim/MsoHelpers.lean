module

public import MinorDecomp.Mso.Formula
public import MinorDecomp.Rim.Defs
public import MinorDecomp.Grid.Basic
import Mathlib.Data.Finset.Card
import MinorDecomp.Wram.FastArithHook

/-!
# Reusable MSO₂ formula combinators for Section 9

This file builds high-level MSO₂ formula combinators on top of `MinorDecomp.Mso.Formula` together
with exact satisfaction equivalences, used by both:

1. **Claim 9.C** (`MinorDecomp/Rim/SquareQuery.lean`): the square-grid
   query selecting disjoint connected branches, a perimeter cycle in the original graph, a planar
   centre pocket free of the suffix marker `y`, and a centre-branch vertex `x`.
2. **Theorem 9.1** (`MinorDecomp/Rim/Theorem91.lean`): the permitted-pair
   query reading a boundary cycle `(C, E_C)` and inside subgraph `(W, E_H)` from bounded-width bags.

## Main combinators
* `conj`, `disj`: finite conjunction and disjunction over lists of formulas.
* `exVSN`: `k`-fold existential quantification over vertex sets (`Env.prependVS`), with exact
  indexing `0, …, k - 1` for the newly bound sets and `k + j` for the outer sets.
* `vNonempty`, `vSingleton`, `vConnected`, `vAdjInE`, `vConnectedInE`: nonemptiness, singletons,
  and induced / edge-subset connectivity.
* `isCompOff`: connected component `B` of `G - X`.
* `hasMinorIn`, `hasMinorInWithEdgeFilter`: existence of a fixed finite graph `H` (with no
  isolated vertices) as a minor inside an induced vertex set `U` (or edge-filtered subgraph).
* `noK5NoK33In`: exclusion of `K_5` and `K_{3,3}` minors in `G[U]` (equivalent to planarity of
  `G[U]` under `WagnerStatement` and `not_k5_minor_of_planar` / `not_k33_minor_of_planar`).
-/

namespace MinorDecomp.Mso

open MinorDecomp

@[expose] public section

namespace Env

/-- Prepend `k` vertex-set bindings `f 0, …, f (k - 1)` in front of `ρ`, placing `f i` at de Bruijn
index `i` and shifting each existing binding `ρ.V j` to index `k + j`. -/
def prependVS {nv ne nV nE : ℕ} (ρ : Env nv ne nV nE) :
    {k : ℕ} → (Fin k → Finset ℕ) → Env nv ne (nV + k) nE
  | 0, _ => ρ
  | _ + 1, f => (ρ.prependVS (fun i => f i.succ)).consVS (f 0)

end Env

namespace Formula

variable {lv le nv ne nV nE : ℕ}

/-- Finite conjunction of a list of formulas. -/
def conj : List (Formula lv le nv ne nV nE) → Formula lv le nv ne nV nE
  | [] => .top
  | φ :: fs => .and φ (conj fs)

/-- Finite disjunction of a list of formulas. -/
def disj : List (Formula lv le nv ne nV nE) → Formula lv le nv ne nV nE
  | [] => .bot
  | φ :: fs => .or φ (disj fs)

/-- `k`-fold existential quantification over vertex sets. Inside `φ`, the `k` bound vertex sets
occupy de Bruijn indices `0, …, k - 1` and the `nV` outer vertex sets occupy `k, …, k + nV - 1`. -/
def exVSN {lv le nv ne nV nE : ℕ} : (k : ℕ) →
    Formula lv le nv ne (nV + k) nE → Formula lv le nv ne nV nE
  | 0, φ => φ
  | k + 1, φ => exVSN k (.exVS φ)

/-- Vertex-set nonemptiness: `∃ x, x ∈ X`. -/
def vNonempty (X : Fin nV) : Formula lv le nv ne nV nE :=
  .exV (.vMem 0 X)

/-- `X` is a singleton vertex set: `∃ x ∈ X, ∀ y ∈ X, y = x`. -/
def vSingleton (X : Fin nV) : Formula lv le nv ne nV nE :=
  .exV (.and (.vMem 0 X) (allV (imp (.vMem 0 X) (.vEq 0 1))))

/-- Adjacency of two vertex variables using only edges from edge set `Y`. -/
def vAdjInE (x y : Fin nv) (Y : Fin nE) : Formula lv le nv ne nV nE :=
  .and (.neg (.vEq x y)) (.exE (.and (.eMem 0 Y) (.and (.inc x 0) (.inc y 0))))

/-- Induced connectivity of a vertex set `X` in `L.graph`: `X` is nonempty and every proper
nonempty subset `S ⊊ X` has an edge to `X \ S`. -/
def vConnected (X : Fin nV) : Formula lv le nv ne nV nE :=
  .and (vNonempty X)
    (allVS (imp
      (.and (vSubset 0 X.succ)
        (.and (vNonempty 0) (.exV (.and (.vMem 0 X.succ) (.neg (.vMem 0 0))))))
      (.exV (.exV (.and (.vMem 1 0)
        (.and (.and (.vMem 0 X.succ) (.neg (.vMem 0 0))) (adj 1 0)))))))

/-- Connectivity of a vertex set `X` using only edges in edge set `Y`. -/
def vConnectedInE (X : Fin nV) (Y : Fin nE) : Formula lv le nv ne nV nE :=
  .and (vNonempty X)
    (allVS (imp
      (.and (vSubset 0 X.succ)
        (.and (vNonempty 0) (.exV (.and (.vMem 0 X.succ) (.neg (.vMem 0 0))))))
      (.exV (.exV (.and (.vMem 1 0)
        (.and (.and (.vMem 0 X.succ) (.neg (.vMem 0 0))) (vAdjInE 1 0 Y)))))))

/-- `B` is a connected component of `G - X`: `B` is disjoint from `X`, induced-connected, and
every neighbour outside `X` of a vertex in `B` belongs to `B`. -/
def isCompOff (B X : Fin nV) : Formula lv le nv ne nV nE :=
  .and (vDisjoint B X)
    (.and (vConnected B)
      (allV (imp (.vMem 0 B)
        (allV (imp (.and (.neg (.vMem 0 X)) (adj 1 0)) (.vMem 0 B))))))

/-- Lift a vertex-set index `U : Fin nV` across `k` prepended vertex-set binders. -/
def shiftVS (k : ℕ) (U : Fin nV) : Fin (nV + k) :=
  ⟨k + U.1, by omega⟩

/-- Index `i < k` among `k` prepended vertex-set binders. -/
def boundVS {nV k : ℕ} (i : Fin k) : Fin (nV + k) :=
  ⟨i.1, by omega⟩

/-- Existence of a minor model of a fixed finite graph `H` inside the vertex set `U` (using all
edges of `L.graph` inside `U`): there exist `H.n` pairwise disjoint induced-connected subsets of
`U` with an adjacency between branches `e.1` and `e.2` for every edge `e` of `H`. -/
def hasMinorIn (H : Graph) (U : Fin nV) : Formula lv le nv ne nV nE :=
  exVSN H.n
    (.and
      (conj ((List.finRange H.n).map fun i =>
        .and (vSubset (boundVS i) (shiftVS H.n U)) (vConnected (boundVS i))))
      (.and
        (conj ((List.finRange H.n).flatMap fun i =>
          (List.finRange H.n).filterMap fun j =>
            if i.1 < j.1 then some (vDisjoint (boundVS i) (boundVS j)) else none))
        (conj (H.edges.filterMap fun e =>
          if h : e.1 < H.n ∧ e.2 < H.n then
            some (.exV (.exV (.and (.vMem 1 (boundVS ⟨e.1, h.1⟩))
              (.and (.vMem 0 (boundVS ⟨e.2, h.2⟩)) (adj 1 0)))))
          else none))))

/-- Existence of a minor model of `H` inside vertex set `U` using only edges in edge set `Y`. -/
def hasMinorInE (H : Graph) (U : Fin nV) (Y : Fin nE) : Formula lv le nv ne nV nE :=
  exVSN H.n
    (.and
      (conj ((List.finRange H.n).map fun i =>
        .and (vSubset (boundVS i) (shiftVS H.n U)) (vConnectedInE (boundVS i) Y)))
      (.and
        (conj ((List.finRange H.n).flatMap fun i =>
          (List.finRange H.n).filterMap fun j =>
            if i.1 < j.1 then some (vDisjoint (boundVS i) (boundVS j)) else none))
        (conj (H.edges.filterMap fun e =>
          if h : e.1 < H.n ∧ e.2 < H.n then
            some (.exV (.exV (.and (.vMem 1 (boundVS ⟨e.1, h.1⟩))
              (.and (.vMem 0 (boundVS ⟨e.2, h.2⟩)) (vAdjInE 1 0 Y)))))
          else none))))

/-- Exclusion of both Kuratowski minors `K_5` and `K_{3,3}` inside the induced subgraph on `U`. -/
def noK5NoK33In (U : Fin nV) : Formula lv le nv ne nV nE :=
  .and (.neg (hasMinorIn (completeGraph 5) U)) (.neg (hasMinorIn (completeBipartite 3 3) U))

/-- Exclusion of both Kuratowski minors `K_5` and `K_{3,3}` inside `(U, Y)`. -/
def noK5NoK33InE (U : Fin nV) (Y : Fin nE) : Formula lv le nv ne nV nE :=
  .and (.neg (hasMinorInE (completeGraph 5) U Y)) (.neg (hasMinorInE (completeBipartite 3 3) U Y))

end Formula

end

/-! ## Semantics of the combinators -/

public section

namespace Env

theorem prependVS_V_bound {nv ne nV nE : ℕ} (ρ : Env nv ne nV nE) :
    ∀ {k : ℕ} (f : Fin k → Finset ℕ) (i : Fin k),
      (ρ.prependVS f).V (Formula.boundVS i) = f i
  | 0, _, i => Fin.elim0 i
  | k + 1, f, i => by
    refine Fin.cases ?_ ?_ i
    · rfl
    · intro j
      exact prependVS_V_bound ρ (fun x => f x.succ) j

theorem prependVS_V_shift {nv ne nV nE : ℕ} (ρ : Env nv ne nV nE) :
    ∀ {k : ℕ} (f : Fin k → Finset ℕ) (U : Fin nV),
      (ρ.prependVS f).V (Formula.shiftVS k U) = ρ.V U
  | 0, _, U => by simp [prependVS, Formula.shiftVS]
  | k + 1, f, U => by
    have hidx : Formula.shiftVS (k + 1) U = (Formula.shiftVS k U).succ := by
      ext; simp [Formula.shiftVS]; omega
    rw [hidx]
    simp only [prependVS, consVS, Fin.cons_succ]
    exact prependVS_V_shift ρ (fun i => f i.succ) U

theorem prependVS_E {nv ne nV nE : ℕ} (ρ : Env nv ne nV nE) :
    ∀ {k : ℕ} (f : Fin k → Finset ℕ), (ρ.prependVS f).E = ρ.E
  | 0, _ => rfl
  | _ + 1, f => prependVS_E ρ (fun i => f i.succ)

end Env

namespace Formula

variable {lv le nv ne nV nE : ℕ} {L : LabelledGraph} {ρ : Env nv ne nV nE}

@[simp] theorem sat_conj (fs : List (Formula lv le nv ne nV nE)) :
    (conj fs).Sat L ρ ↔ ∀ φ ∈ fs, φ.Sat L ρ := by
  induction fs with
  | nil => simp [conj]
  | cons φ tl ih => simp [conj, Sat, ih]

@[simp] theorem sat_disj (fs : List (Formula lv le nv ne nV nE)) :
    (disj fs).Sat L ρ ↔ ∃ φ ∈ fs, φ.Sat L ρ := by
  induction fs with
  | nil => simp [disj, Sat]
  | cons φ tl ih => simp [disj, sat_or, ih]

theorem sat_exVSN {lv le nv ne : ℕ} {L : LabelledGraph} :
    ∀ (k : ℕ) {nV nE : ℕ} (ρ : Env nv ne nV nE) (φ : Formula lv le nv ne (nV + k) nE),
      (exVSN k φ).Sat L ρ ↔
        ∃ f : Fin k → Finset ℕ, (∀ i, f i ⊆ Finset.range L.graph.n) ∧ φ.Sat L (ρ.prependVS f)
  | 0, _, _, ρ, φ => by
    simp only [exVSN]
    exact ⟨fun h => ⟨Fin.elim0, fun i => Fin.elim0 i, h⟩, fun ⟨_, _, h⟩ => h⟩
  | k + 1, nV, nE, ρ, φ => by
    simp only [exVSN]
    rw [sat_exVSN k ρ (.exVS φ)]
    constructor
    · rintro ⟨g, hg, S, hS, hsat⟩
      refine ⟨Fin.cons S g, Fin.cases hS hg, ?_⟩
      simpa [Env.prependVS] using hsat
    · rintro ⟨f, hf, hsat⟩
      refine ⟨fun i => f i.succ, fun i => hf i.succ, f 0, hf 0, ?_⟩
      simpa [Env.prependVS] using hsat

theorem sat_vNonempty {X : Fin nV} (hX : ρ.V X ⊆ Finset.range L.graph.n) :
    (vNonempty X : Formula lv le nv ne nV nE).Sat L ρ ↔ (ρ.V X).Nonempty := by
  simp only [vNonempty, Sat, Env.consV, Fin.cons_zero]
  exact ⟨fun ⟨u, _, hu⟩ => ⟨u, hu⟩, fun ⟨u, hu⟩ => ⟨u, Finset.mem_range.mp (hX hu), hu⟩⟩

theorem sat_vSingleton {X : Fin nV} (hX : ρ.V X ⊆ Finset.range L.graph.n) :
    (vSingleton X : Formula lv le nv ne nV nE).Sat L ρ ↔ ∃ u < L.graph.n, ρ.V X = {u} := by
  simp only [vSingleton, Sat, sat_allV, sat_imp, Env.consV, Fin.cons_zero]
  constructor
  · rintro ⟨u, hu, huX, huniq⟩
    refine ⟨u, hu, ?_⟩
    ext v
    simp only [Finset.mem_singleton]
    exact ⟨fun hv => huniq v (Finset.mem_range.mp (hX hv)) hv, fun h => h ▸ huX⟩
  · rintro ⟨u, hu, hEq⟩
    refine ⟨u, hu, by simp [hEq], fun v _ hv => by simpa [hEq] using hv⟩

theorem sat_vAdjInE {x y : Fin nv} {Y : Fin nE} :
    (vAdjInE x y Y : Formula lv le nv ne nV nE).Sat L ρ ↔
      (edgeSubsetGraph L.graph (ρ.E Y)).adj.Adj (ρ.v x) (ρ.v y) := by
  simp only [vAdjInE, Sat, Env.consE, Fin.cons_zero, edgeSubsetGraph_adj_iff, Joins]
  constructor
  · rintro ⟨hne, j, hj, hjY, ⟨_, hx⟩, ⟨_, hy⟩⟩
    refine ⟨hne, ⟨j, hj⟩, hjY, ?_⟩
    rcases hx with hx | hx <;> rcases hy with hy | hy
    · exact absurd (hx.symm.trans hy) hne
    · exact Or.inl ⟨hx, hy⟩
    · exact Or.inr ⟨hy, hx⟩
    · exact absurd (hx.symm.trans hy) hne
  · rintro ⟨hne, j, hjY, hJ⟩
    refine ⟨hne, j.1, j.2, hjY, ⟨j.2, ?_⟩, ⟨j.2, ?_⟩⟩
    · rcases hJ with ⟨h1, _⟩ | ⟨_, h2⟩; exact Or.inl h1; exact Or.inr h2
    · rcases hJ with ⟨_, h2⟩ | ⟨h1, _⟩; exact Or.inr h2; exact Or.inl h1

/-- Characterisation of `Graph.IsConnectedSet` on a finite subset `X` by cut-crossing. -/
private theorem isConnectedSet_iff_cut {G : Graph} {X : Finset ℕ} :
    G.IsConnectedSet (X : Set ℕ) ↔
      X.Nonempty ∧ ∀ S : Finset ℕ, S ⊆ X → S.Nonempty → (∃ v ∈ X, v ∉ S) →
        ∃ u ∈ S, ∃ v ∈ X, v ∉ S ∧ G.adj.Adj u v := by
  classical
  constructor
  · intro hconn
    obtain ⟨⟨x₀, hx₀⟩⟩ := hconn.nonempty
    refine ⟨⟨x₀, hx₀⟩, fun S hSX ⟨s, hs⟩ ⟨t, htX, htS⟩ => ?_⟩
    obtain ⟨p⟩ := hconn.preconnected ⟨s, hSX hs⟩ ⟨t, htX⟩
    have hcross : ∀ {a b : (X : Set ℕ)} (q : (G.adj.induce (X : Set ℕ)).Walk a b),
        a.1 ∈ S → b.1 ∉ S → ∃ u ∈ S, ∃ v ∈ X, v ∉ S ∧ G.adj.Adj u v := by
      intro a b q
      induction q with
      | nil => intro ha hb; exact absurd ha hb
      | @cons a b c hab _ ih =>
        intro ha hc
        by_cases hb : b.1 ∈ S
        · exact ih hb hc
        · exact ⟨a.1, ha, b.1, b.2, hb, hab⟩
    exact hcross p hs htS
  · rintro ⟨⟨x₀, hx₀⟩, hcut⟩
    refine { nonempty := ⟨⟨x₀, hx₀⟩⟩, preconnected := fun a b => ?_ }
    let S : Finset ℕ := X.filter fun u =>
      ∃ hu : u ∈ X, (G.adj.induce (X : Set ℕ)).Reachable a ⟨u, hu⟩
    have haS : a.1 ∈ S := Finset.mem_filter.mpr ⟨a.2, a.2, SimpleGraph.Reachable.refl _⟩
    by_contra hnot
    have hb_notS : b.1 ∉ S := fun h => by
      obtain ⟨_, _, hr⟩ := Finset.mem_filter.mp h; exact hnot hr
    obtain ⟨u, huS, v, hvX, hv_notS, huv⟩ := hcut S (Finset.filter_subset _ _) ⟨a.1, haS⟩ ⟨b.1, b.2, hb_notS⟩
    obtain ⟨_, huX, hau⟩ := Finset.mem_filter.mp huS
    have hav : (G.adj.induce (X : Set ℕ)).Reachable a ⟨v, hvX⟩ :=
      hau.trans (SimpleGraph.Adj.reachable (show (G.adj.induce (X : Set ℕ)).Adj ⟨u, huX⟩ ⟨v, hvX⟩ from huv))
    exact hv_notS (Finset.mem_filter.mpr ⟨hvX, hvX, hav⟩)

theorem sat_vConnected {X : Fin nV} (hX : ρ.V X ⊆ Finset.range L.graph.n) :
    (vConnected X : Formula lv le nv ne nV nE).Sat L ρ ↔
      L.graph.IsConnectedSet (ρ.V X : Set ℕ) := by
  rw [isConnectedSet_iff_cut]
  simp only [vConnected, Sat, sat_vNonempty hX, sat_allVS, sat_imp]
  refine and_congr_right fun _ => ?_
  constructor
  · intro h S hSX hSne ⟨t, htX, htS⟩
    have hS_sub : S ⊆ Finset.range L.graph.n := hSX.trans hX
    have hstep := h S hS_sub ⟨(sat_vSubset (ρ := ρ.consVS S) (by simpa [Env.consVS] using hS_sub)).mpr hSX,
      (sat_vNonempty (ρ := ρ.consVS S) (by simpa [Env.consVS] using hS_sub)).mpr hSne,
      ⟨t, Finset.mem_range.mp (hX htX), by simpa [Env.consVS, Env.consV] using ⟨htX, htS⟩⟩⟩
    obtain ⟨u, _, v, _, huS, ⟨hvX, hv_notS⟩, huv⟩ := hstep
    rw [sat_adj] at huv
    exact ⟨u, by simpa [Env.consVS, Env.consV] using huS, v,
      by simpa [Env.consVS, Env.consV] using hvX,
      by simpa [Env.consVS, Env.consV] using hv_notS,
      by simpa [Env.consVS, Env.consV] using huv⟩
  · intro h S hS_sub ⟨hSX, hSne, ⟨t, _, htX, htS⟩⟩
    have hSX' : S ⊆ ρ.V X :=
      (sat_vSubset (ρ := ρ.consVS S) (by simpa [Env.consVS] using hS_sub)).mp hSX
    have hSne' : S.Nonempty :=
      (sat_vNonempty (ρ := ρ.consVS S) (by simpa [Env.consVS] using hS_sub)).mp hSne
    obtain ⟨u, huS, v, hvX, hv_notS, huv⟩ := h S hSX' hSne' ⟨t, htX, htS⟩
    refine ⟨u, Finset.mem_range.mp (hS_sub huS), v, Finset.mem_range.mp (hX hvX),
      by simpa [Env.consVS, Env.consV] using huS,
      ⟨by simpa [Env.consVS, Env.consV] using hvX, by simpa [Env.consVS, Env.consV] using hv_notS⟩, ?_⟩
    rw [sat_adj]; simpa [Env.consVS, Env.consV] using huv

theorem sat_vConnectedInE {X : Fin nV} {Y : Fin nE} (hX : ρ.V X ⊆ Finset.range L.graph.n) :
    (vConnectedInE X Y : Formula lv le nv ne nV nE).Sat L ρ ↔
      (edgeSubsetGraph L.graph (ρ.E Y)).IsConnectedSet (ρ.V X : Set ℕ) := by
  rw [isConnectedSet_iff_cut]
  simp only [vConnectedInE, Sat, sat_vNonempty hX, sat_allVS, sat_imp]
  refine and_congr_right fun _ => ?_
  constructor
  · intro h S hSX hSne ⟨t, htX, htS⟩
    have hS_sub : S ⊆ Finset.range L.graph.n := hSX.trans hX
    have hstep := h S hS_sub ⟨(sat_vSubset (ρ := ρ.consVS S) (by simpa [Env.consVS] using hS_sub)).mpr hSX,
      (sat_vNonempty (ρ := ρ.consVS S) (by simpa [Env.consVS] using hS_sub)).mpr hSne,
      ⟨t, Finset.mem_range.mp (hX htX), by simpa [Env.consVS, Env.consV] using ⟨htX, htS⟩⟩⟩
    obtain ⟨u, _, v, _, huS, ⟨hvX, hv_notS⟩, huv⟩ := hstep
    rw [sat_vAdjInE] at huv
    exact ⟨u, by simpa [Env.consVS, Env.consV] using huS, v,
      by simpa [Env.consVS, Env.consV] using hvX,
      by simpa [Env.consVS, Env.consV] using hv_notS,
      by simpa [Env.consVS, Env.consV] using huv⟩
  · intro h S hS_sub ⟨hSX, hSne, ⟨t, _, htX, htS⟩⟩
    have hSX' : S ⊆ ρ.V X :=
      (sat_vSubset (ρ := ρ.consVS S) (by simpa [Env.consVS] using hS_sub)).mp hSX
    have hSne' : S.Nonempty :=
      (sat_vNonempty (ρ := ρ.consVS S) (by simpa [Env.consVS] using hS_sub)).mp hSne
    obtain ⟨u, huS, v, hvX, hv_notS, huv⟩ := h S hSX' hSne' ⟨t, htX, htS⟩
    refine ⟨u, Finset.mem_range.mp (hS_sub huS), v, Finset.mem_range.mp (hX hvX),
      by simpa [Env.consVS, Env.consV] using huS,
      ⟨by simpa [Env.consVS, Env.consV] using hvX, by simpa [Env.consVS, Env.consV] using hv_notS⟩, ?_⟩
    rw [sat_vAdjInE]; simpa [Env.consVS, Env.consV] using huv

theorem sat_isCompOff {B X : Fin nV} (hB : ρ.V B ⊆ Finset.range L.graph.n) :
    (isCompOff B X : Formula lv le nv ne nV nE).Sat L ρ ↔
      Disjoint (ρ.V B) (ρ.V X) ∧
      L.graph.IsConnectedSet (ρ.V B : Set ℕ) ∧
      ∀ u ∈ ρ.V B, ∀ v < L.graph.n, v ∉ ρ.V X → L.graph.adj.Adj u v → v ∈ ρ.V B := by
  simp only [isCompOff, Sat, sat_vDisjoint hB, sat_vConnected hB, sat_allV, sat_imp]
  refine and_congr_right fun _ => and_congr_right fun _ => ?_
  constructor
  · intro h u hu v hv hvX huv
    have := h u (Finset.mem_range.mp (hB hu)) hu v hv ⟨hvX, (sat_adj (ρ := (ρ.consV u).consV v)).mpr (by simpa [Env.consV] using huv)⟩
    simpa [Env.consV] using this
  · intro h u _ hu v hv ⟨hvX, huv⟩
    rw [sat_adj] at huv
    exact h u hu v hv hvX (by simpa [Env.consV] using huv)

theorem sat_hasMinorIn {H : Graph} {U : Fin nV}
    (hH_val : H.IsValid) (hH_irrefl : ∀ e ∈ H.edges, e.1 ≠ e.2)
    (hH_noIso : ∀ x < H.n, ∃ y < H.n, H.adj.Adj x y)
    (_hU : ρ.V U ⊆ Finset.range L.graph.n) :
    (hasMinorIn H U : Formula lv le nv ne nV nE).Sat L ρ ↔
      H.HasMinor (residualGraph L.graph (ρ.V U)) := by
  classical
  simp only [hasMinorIn, sat_exVSN, Sat, sat_conj]
  constructor
  · rintro ⟨f, hf_sub, h1, h2, h3⟩
    have hf_in_U : ∀ i : Fin H.n, f i ⊆ ρ.V U := fun i => by
      have hi := (h1 _ (List.mem_map.mpr ⟨i, List.mem_finRange i, rfl⟩)).1
      have hsub_i : (ρ.prependVS f).V (boundVS i) ⊆ Finset.range L.graph.n := by
        rw [Env.prependVS_V_bound]; exact hf_sub i
      have := (sat_vSubset hsub_i).mp hi
      rwa [Env.prependVS_V_bound, Env.prependVS_V_shift] at this
    have hf_conn : ∀ i : Fin H.n, L.graph.IsConnectedSet (f i : Set ℕ) := fun i => by
      have hi := (h1 _ (List.mem_map.mpr ⟨i, List.mem_finRange i, rfl⟩)).2
      have hsub_i : (ρ.prependVS f).V (boundVS i) ⊆ Finset.range L.graph.n := by
        rw [Env.prependVS_V_bound]; exact hf_sub i
      have := (sat_vConnected hsub_i).mp hi
      rwa [Env.prependVS_V_bound] at this
    have hf_disj : ∀ i j : Fin H.n, i ≠ j → Disjoint (f i) (f j) := fun i j hij => by
      have hlt_case : ∀ a b : Fin H.n, a.1 < b.1 → Disjoint (f a) (f b) := fun a b hab => by
        have hmem : (vDisjoint (boundVS a) (boundVS b) : Formula lv le nv ne (nV + H.n) nE) ∈
            (List.finRange H.n).flatMap fun p =>
              (List.finRange H.n).filterMap fun q =>
                if p.1 < q.1 then some (vDisjoint (boundVS p) (boundVS q)) else none := by
          rw [List.mem_flatMap]
          refine ⟨a, List.mem_finRange a, List.mem_filterMap.mpr ⟨b, List.mem_finRange b, by simp [hab]⟩⟩
        have hsat := h2 _ hmem
        have hsub_a : (ρ.prependVS f).V (boundVS a) ⊆ Finset.range L.graph.n := by
          rw [Env.prependVS_V_bound]; exact hf_sub a
        have := (sat_vDisjoint hsub_a).mp hsat
        rwa [Env.prependVS_V_bound, Env.prependVS_V_bound] at this
      rcases lt_or_gt_of_ne (fun h => hij (Fin.ext h)) with hlt | hgt
      · exact hlt_case i j hlt
      · exact (hlt_case j i hgt).symm
    obtain ⟨M, hM, _⟩ := exists_minorModel_of_branches (G := residualGraph L.graph (ρ.V U)) hH_val
      (fun i => (f i).toList)
      (fun i v hv => Finset.mem_range.mp (hf_sub i (Finset.mem_toList.mp hv)))
      (fun i => by
        have hset : {v | v ∈ (f i).toList} = (f i : Set ℕ) := by ext v; simp
        rw [hset]
        have hc := hf_conn i
        refine { nonempty := hc.nonempty, preconnected := fun a b => ?_ }
        obtain ⟨q⟩ := hc.preconnected a b
        refine ⟨q.map ⟨id, fun {u v} huv => ?_⟩⟩
        change (residualGraph L.graph (ρ.V U)).adj.Adj u.1 v.1
        exact residualGraph_adj_iff.mpr ⟨hf_in_U i u.2, hf_in_U i v.2, huv⟩)
      (fun i j hij => by
        rw [Set.disjoint_left]
        intro v hvi hvj
        exact Finset.disjoint_left.mp (hf_disj i j hij)
          (Finset.mem_toList.mp hvi) (Finset.mem_toList.mp hvj))
      (fun j => by
        obtain ⟨h1e, h2e⟩ := hH_val (H.edge j) (List.getElem_mem j.2)
        refine ⟨h1e, h2e, ?_⟩
        have hmem : (Formula.exV (Formula.exV (Formula.and (Formula.vMem 1 (boundVS ⟨(H.edge j).1, h1e⟩))
            (Formula.and (Formula.vMem 0 (boundVS ⟨(H.edge j).2, h2e⟩)) (adj 1 0)))) :
            Formula lv le nv ne (nV + H.n) nE) ∈
            H.edges.filterMap fun e =>
              if h : e.1 < H.n ∧ e.2 < H.n then
                some (Formula.exV (Formula.exV (Formula.and (Formula.vMem 1 (boundVS ⟨e.1, h.1⟩))
                  (Formula.and (Formula.vMem 0 (boundVS ⟨e.2, h.2⟩)) (adj 1 0)))))
              else none := by
          rw [List.mem_filterMap]
          exact ⟨H.edge j, List.getElem_mem j.2, by simp only [h1e, h2e, and_self, ↓reduceDIte]⟩
        obtain ⟨u, _, v, _, hu, hv, huv⟩ := h3 _ hmem
        rw [sat_adj] at huv
        simp only [Sat, Env.consV, Fin.cons_zero, Env.prependVS_V_bound] at hu hv huv
        exact ⟨u, Finset.mem_toList.mpr hu, v, Finset.mem_toList.mpr hv,
          residualGraph_adj_iff.mpr ⟨hf_in_U _ hu, hf_in_U _ hv, huv⟩⟩)
    exact ⟨M, hM⟩
  · rintro ⟨M, hM⟩
    let G_U := residualGraph L.graph (ρ.V U)
    let f (i : Fin H.n) : Finset ℕ := (M.branch.getD i.1 []).toFinset
    have hf_iff : ∀ (i : Fin H.n) (v : ℕ), v ∈ f i ↔ v ∈ M.branchSet i.1 := by
      intro i v; simp [f, MinorModel.branchSet]
    have hf_sub : ∀ i : Fin H.n, f i ⊆ Finset.range L.graph.n := fun i v hv =>
      Finset.mem_range.mpr (hM.2.2.1 i.1 i.2 v ((hf_iff i v).mp hv))
    have hf_in_U : ∀ i : Fin H.n, f i ⊆ ρ.V U := fun i v hv => by
      have hvM : v ∈ M.branchSet i.1 := (hf_iff i v).mp hv
      obtain ⟨y, hy, hiy⟩ := hH_noIso i.1 i.2
      obtain ⟨_, e, he, hJ⟩ := hiy
      obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp he
      obtain ⟨hgm, a, ha, b, hb, hjoin⟩ := hM.2.2.2.2.2 ⟨j, hj⟩
      have hG_e := TreeDecomp.mem_edgesIn.mp (List.getElem_mem hgm)
      have haU : a ∈ ρ.V U := by rcases hjoin with ⟨rfl, _⟩ | ⟨_, rfl⟩; exact hG_e.2.1; exact hG_e.2.2
      have hbU : b ∈ ρ.V U := by rcases hjoin with ⟨_, rfl⟩ | ⟨rfl, _⟩; exact hG_e.2.2; exact hG_e.2.1
      have hbase : ∃ w ∈ M.branchSet i.1, w ∈ ρ.V U := by
        rcases hJ with ⟨h1, _⟩ | ⟨_, h2⟩
        · exact ⟨a, h1 ▸ ha, haU⟩
        · exact ⟨b, h2 ▸ hb, hbU⟩
      obtain ⟨w, hwM, hwU⟩ := hbase
      obtain ⟨q⟩ := (hM.2.2.2.1 i.1 i.2).preconnected ⟨v, hvM⟩ ⟨w, hwM⟩
      cases q with
      | nil => exact hwU
      | cons hadj _ => exact (residualGraph_adj_iff.mp hadj).1
    refine ⟨f, hf_sub, ?_, ?_, ?_⟩
    · intro φ hφ
      obtain ⟨i, _, rfl⟩ := List.mem_map.mp hφ
      have hsub_i : (ρ.prependVS f).V (boundVS i) ⊆ Finset.range L.graph.n := by
        rw [Env.prependVS_V_bound]; exact hf_sub i
      refine ⟨(sat_vSubset hsub_i).mpr (by rw [Env.prependVS_V_bound, Env.prependVS_V_shift]; exact hf_in_U i),
        (sat_vConnected hsub_i).mpr ?_⟩
      rw [Env.prependVS_V_bound]
      have hset : (f i : Set ℕ) = M.branchSet i.1 := by ext v; exact hf_iff i v
      rw [hset]
      have hc := hM.2.2.2.1 i.1 i.2
      refine { nonempty := hc.nonempty, preconnected := fun a b => ?_ }
      obtain ⟨q⟩ := hc.preconnected a b
      exact ⟨q.map ⟨id, fun {u v} hab => (residualGraph_adj_iff.mp (show G_U.adj.Adj u.1 v.1 from hab)).2.2⟩⟩
    · intro φ hφ
      rw [List.mem_flatMap] at hφ
      obtain ⟨i, _, hφ⟩ := hφ
      rw [List.mem_filterMap] at hφ
      obtain ⟨j, _, hj⟩ := hφ
      split_ifs at hj with hij
      simp only [Option.some.injEq] at hj; subst hj
      have hsub_i : (ρ.prependVS f).V (boundVS i) ⊆ Finset.range L.graph.n := by
        rw [Env.prependVS_V_bound]; exact hf_sub i
      rw [sat_vDisjoint hsub_i, Env.prependVS_V_bound, Env.prependVS_V_bound, Finset.disjoint_left]
      intro v hvi hvj
      exact Set.disjoint_left.mp (hM.2.2.2.2.1 i.1 i.2 j.1 j.2 (by omega))
        ((hf_iff i v).mp hvi) ((hf_iff j v).mp hvj)
    · intro φ hφ
      rw [List.mem_filterMap] at hφ
      obtain ⟨e, he, hφ⟩ := hφ
      split_ifs at hφ with he_lt
      simp only [Option.some.injEq] at hφ; subst hφ
      obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp he
      obtain ⟨hgm, a, ha, b, hb, hjoin⟩ := hM.2.2.2.2.2 ⟨j, hj⟩
      have heq : (H.edges[j]'hj).1 ≠ (H.edges[j]'hj).2 := hH_irrefl _ (List.getElem_mem hj)
      have hab_ne : a ≠ b := fun h =>
        Set.disjoint_left.mp (hM.2.2.2.2.1 _ he_lt.1 _ he_lt.2 heq) ha (h ▸ hb)
      refine ⟨a, hM.2.2.1 _ he_lt.1 a ha, b, hM.2.2.1 _ he_lt.2 b hb,
        by simpa [Sat, Env.consV, Fin.cons_zero, Fin.cons_succ, Env.prependVS_V_bound] using (hf_iff ⟨_, he_lt.1⟩ a).mpr ha,
        by simpa [Sat, Env.consV, Fin.cons_zero, Fin.cons_succ, Env.prependVS_V_bound] using (hf_iff ⟨_, he_lt.2⟩ b).mpr hb, ?_⟩
      rw [sat_adj]
      simp only [Env.consV, Fin.cons_zero]
      have hG_e := TreeDecomp.mem_edgesIn.mp (List.getElem_mem hgm)
      exact ⟨hab_ne, G_U.edge ⟨M.edge.getD j 0, hgm⟩, hG_e.1, hjoin⟩

theorem sat_hasMinorInE {H : Graph} {U : Fin nV} {Y : Fin nE}
    (hH_val : H.IsValid) (hH_irrefl : ∀ e ∈ H.edges, e.1 ≠ e.2)
    (hH_noIso : ∀ x < H.n, ∃ y < H.n, H.adj.Adj x y)
    (_hU : ρ.V U ⊆ Finset.range L.graph.n) :
    (hasMinorInE H U Y : Formula lv le nv ne nV nE).Sat L ρ ↔
      H.HasMinor (residualGraph (edgeSubsetGraph L.graph (ρ.E Y)) (ρ.V U)) := by
  classical
  simp only [hasMinorInE, sat_exVSN, Sat, sat_conj]
  constructor
  · rintro ⟨f, hf_sub, h1, h2, h3⟩
    have hf_in_U : ∀ i : Fin H.n, f i ⊆ ρ.V U := fun i => by
      have hi := (h1 _ (List.mem_map.mpr ⟨i, List.mem_finRange i, rfl⟩)).1
      have hsub_i : (ρ.prependVS f).V (boundVS i) ⊆ Finset.range L.graph.n := by
        rw [Env.prependVS_V_bound]; exact hf_sub i
      have := (sat_vSubset hsub_i).mp hi
      rwa [Env.prependVS_V_bound, Env.prependVS_V_shift] at this
    have hf_conn : ∀ i : Fin H.n, (edgeSubsetGraph L.graph (ρ.E Y)).IsConnectedSet (f i : Set ℕ) := fun i => by
      have hi := (h1 _ (List.mem_map.mpr ⟨i, List.mem_finRange i, rfl⟩)).2
      have hsub_i : (ρ.prependVS f).V (boundVS i) ⊆ Finset.range L.graph.n := by
        rw [Env.prependVS_V_bound]; exact hf_sub i
      have := (sat_vConnectedInE hsub_i).mp hi
      rwa [Env.prependVS_V_bound, Env.prependVS_E] at this
    have hf_disj : ∀ i j : Fin H.n, i ≠ j → Disjoint (f i) (f j) := fun i j hij => by
      have hlt_case : ∀ a b : Fin H.n, a.1 < b.1 → Disjoint (f a) (f b) := fun a b hab => by
        have hmem : (vDisjoint (boundVS a) (boundVS b) : Formula lv le nv ne (nV + H.n) nE) ∈
            (List.finRange H.n).flatMap fun p =>
              (List.finRange H.n).filterMap fun q =>
                if p.1 < q.1 then some (vDisjoint (boundVS p) (boundVS q)) else none := by
          rw [List.mem_flatMap]
          refine ⟨a, List.mem_finRange a, List.mem_filterMap.mpr ⟨b, List.mem_finRange b, by simp [hab]⟩⟩
        have hsat := h2 _ hmem
        have hsub_a : (ρ.prependVS f).V (boundVS a) ⊆ Finset.range L.graph.n := by
          rw [Env.prependVS_V_bound]; exact hf_sub a
        have := (sat_vDisjoint hsub_a).mp hsat
        rwa [Env.prependVS_V_bound, Env.prependVS_V_bound] at this
      rcases lt_or_gt_of_ne (fun h => hij (Fin.ext h)) with hlt | hgt
      · exact hlt_case i j hlt
      · exact (hlt_case j i hgt).symm
    obtain ⟨M, hM, _⟩ := exists_minorModel_of_branches
      (G := residualGraph (edgeSubsetGraph L.graph (ρ.E Y)) (ρ.V U)) hH_val
      (fun i => (f i).toList)
      (fun i v hv => Finset.mem_range.mp (hf_sub i (Finset.mem_toList.mp hv)))
      (fun i => by
        have hset : {v | v ∈ (f i).toList} = (f i : Set ℕ) := by ext v; simp
        rw [hset]
        have hc := hf_conn i
        refine { nonempty := hc.nonempty, preconnected := fun a b => ?_ }
        obtain ⟨q⟩ := hc.preconnected a b
        refine ⟨q.map ⟨id, fun {u v} huv => ?_⟩⟩
        change (residualGraph (edgeSubsetGraph L.graph (ρ.E Y)) (ρ.V U)).adj.Adj u.1 v.1
        exact residualGraph_adj_iff.mpr ⟨hf_in_U i u.2, hf_in_U i v.2, huv⟩)
      (fun i j hij => by
        rw [Set.disjoint_left]
        intro v hvi hvj
        exact Finset.disjoint_left.mp (hf_disj i j hij)
          (Finset.mem_toList.mp hvi) (Finset.mem_toList.mp hvj))
      (fun j => by
        obtain ⟨h1e, h2e⟩ := hH_val (H.edge j) (List.getElem_mem j.2)
        refine ⟨h1e, h2e, ?_⟩
        have hmem : (Formula.exV (Formula.exV (Formula.and (Formula.vMem 1 (boundVS ⟨(H.edge j).1, h1e⟩))
            (Formula.and (Formula.vMem 0 (boundVS ⟨(H.edge j).2, h2e⟩)) (vAdjInE 1 0 Y)))) :
            Formula lv le nv ne (nV + H.n) nE) ∈
            H.edges.filterMap fun e =>
              if h : e.1 < H.n ∧ e.2 < H.n then
                some (Formula.exV (Formula.exV (Formula.and (Formula.vMem 1 (boundVS ⟨e.1, h.1⟩))
                  (Formula.and (Formula.vMem 0 (boundVS ⟨e.2, h.2⟩)) (vAdjInE 1 0 Y)))))
              else none := by
          rw [List.mem_filterMap]
          exact ⟨H.edge j, List.getElem_mem j.2, by simp only [h1e, h2e, and_self, ↓reduceDIte]⟩
        obtain ⟨u, _, v, _, hu, hv, huv⟩ := h3 _ hmem
        rw [sat_vAdjInE] at huv
        simp only [Sat, Env.consV, Fin.cons_zero, Env.prependVS_V_bound, Env.prependVS_E] at hu hv huv
        exact ⟨u, Finset.mem_toList.mpr hu, v, Finset.mem_toList.mpr hv,
          residualGraph_adj_iff.mpr ⟨hf_in_U _ hu, hf_in_U _ hv, huv⟩⟩)
    exact ⟨M, hM⟩
  · rintro ⟨M, hM⟩
    let G_Y := edgeSubsetGraph L.graph (ρ.E Y)
    let G_U := residualGraph G_Y (ρ.V U)
    let f (i : Fin H.n) : Finset ℕ := (M.branch.getD i.1 []).toFinset
    have hf_iff : ∀ (i : Fin H.n) (v : ℕ), v ∈ f i ↔ v ∈ M.branchSet i.1 := by
      intro i v; simp [f, MinorModel.branchSet]
    have hf_sub : ∀ i : Fin H.n, f i ⊆ Finset.range L.graph.n := fun i v hv =>
      Finset.mem_range.mpr (hM.2.2.1 i.1 i.2 v ((hf_iff i v).mp hv))
    have hf_in_U : ∀ i : Fin H.n, f i ⊆ ρ.V U := fun i v hv => by
      have hvM : v ∈ M.branchSet i.1 := (hf_iff i v).mp hv
      obtain ⟨y, hy, hiy⟩ := hH_noIso i.1 i.2
      obtain ⟨_, e, he, hJ⟩ := hiy
      obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp he
      obtain ⟨hgm, a, ha, b, hb, hjoin⟩ := hM.2.2.2.2.2 ⟨j, hj⟩
      have hG_e := TreeDecomp.mem_edgesIn.mp (List.getElem_mem hgm)
      have haU : a ∈ ρ.V U := by rcases hjoin with ⟨rfl, _⟩ | ⟨_, rfl⟩; exact hG_e.2.1; exact hG_e.2.2
      have hbU : b ∈ ρ.V U := by rcases hjoin with ⟨_, rfl⟩ | ⟨rfl, _⟩; exact hG_e.2.2; exact hG_e.2.1
      have hbase : ∃ w ∈ M.branchSet i.1, w ∈ ρ.V U := by
        rcases hJ with ⟨h1, _⟩ | ⟨_, h2⟩
        · exact ⟨a, h1 ▸ ha, haU⟩
        · exact ⟨b, h2 ▸ hb, hbU⟩
      obtain ⟨w, hwM, hwU⟩ := hbase
      obtain ⟨q⟩ := (hM.2.2.2.1 i.1 i.2).preconnected ⟨v, hvM⟩ ⟨w, hwM⟩
      cases q with
      | nil => exact hwU
      | cons hadj _ => exact (residualGraph_adj_iff.mp hadj).1
    refine ⟨f, hf_sub, ?_, ?_, ?_⟩
    · intro φ hφ
      obtain ⟨i, _, rfl⟩ := List.mem_map.mp hφ
      have hsub_i : (ρ.prependVS f).V (boundVS i) ⊆ Finset.range L.graph.n := by
        rw [Env.prependVS_V_bound]; exact hf_sub i
      refine ⟨(sat_vSubset hsub_i).mpr (by rw [Env.prependVS_V_bound, Env.prependVS_V_shift]; exact hf_in_U i),
        (sat_vConnectedInE hsub_i).mpr ?_⟩
      rw [Env.prependVS_V_bound, Env.prependVS_E]
      have hset : (f i : Set ℕ) = M.branchSet i.1 := by ext v; exact hf_iff i v
      rw [hset]
      have hc := hM.2.2.2.1 i.1 i.2
      refine { nonempty := hc.nonempty, preconnected := fun a b => ?_ }
      obtain ⟨q⟩ := hc.preconnected a b
      exact ⟨q.map ⟨id, fun {u v} hab => (residualGraph_adj_iff.mp (show G_U.adj.Adj u.1 v.1 from hab)).2.2⟩⟩
    · intro φ hφ
      rw [List.mem_flatMap] at hφ
      obtain ⟨i, _, hφ⟩ := hφ
      rw [List.mem_filterMap] at hφ
      obtain ⟨j, _, hj⟩ := hφ
      split_ifs at hj with hij
      simp only [Option.some.injEq] at hj; subst hj
      have hsub_i : (ρ.prependVS f).V (boundVS i) ⊆ Finset.range L.graph.n := by
        rw [Env.prependVS_V_bound]; exact hf_sub i
      rw [sat_vDisjoint hsub_i, Env.prependVS_V_bound, Env.prependVS_V_bound, Finset.disjoint_left]
      intro v hvi hvj
      exact Set.disjoint_left.mp (hM.2.2.2.2.1 i.1 i.2 j.1 j.2 (by omega))
        ((hf_iff i v).mp hvi) ((hf_iff j v).mp hvj)
    · intro φ hφ
      rw [List.mem_filterMap] at hφ
      obtain ⟨e, he, hφ⟩ := hφ
      split_ifs at hφ with he_lt
      simp only [Option.some.injEq] at hφ; subst hφ
      obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp he
      obtain ⟨hgm, a, ha, b, hb, hjoin⟩ := hM.2.2.2.2.2 ⟨j, hj⟩
      have heq : (H.edges[j]'hj).1 ≠ (H.edges[j]'hj).2 := hH_irrefl _ (List.getElem_mem hj)
      have hab_ne : a ≠ b := fun h =>
        Set.disjoint_left.mp (hM.2.2.2.2.1 _ he_lt.1 _ he_lt.2 heq) ha (h ▸ hb)
      refine ⟨a, hM.2.2.1 _ he_lt.1 a ha, b, hM.2.2.1 _ he_lt.2 b hb,
        by simpa [Sat, Env.consV, Fin.cons_zero, Fin.cons_succ, Env.prependVS_V_bound] using (hf_iff ⟨_, he_lt.1⟩ a).mpr ha,
        by simpa [Sat, Env.consV, Fin.cons_zero, Fin.cons_succ, Env.prependVS_V_bound] using (hf_iff ⟨_, he_lt.2⟩ b).mpr hb, ?_⟩
      rw [sat_vAdjInE]
      simp only [Env.consV, Fin.cons_zero, Env.prependVS_E]
      have hG_e := TreeDecomp.mem_edgesIn.mp (List.getElem_mem hgm)
      exact ⟨hab_ne, G_U.edge ⟨M.edge.getD j 0, hgm⟩, hG_e.1, hjoin⟩

end Formula

end

end MinorDecomp.Mso
