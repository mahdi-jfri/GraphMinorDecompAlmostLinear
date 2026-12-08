/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MinorDecomp.Dyn.Interface
public import MinorDecomp.Folio.ApexGridDefs
public import MinorDecomp.Rim.MsoHelpers
public import WordRAM.Module
public import WordRAM.Sep.Layouts
public import WordRAM.Sep.Spec
import WordRAM.Sep.Tactic
import WordRAM.Syntax
import Mathlib.Data.Finset.Card
import MinorDecomp.Wram.FastArithHook

/-!
# Apex-Grid MSO₂ Query Formulas and Verified Runtime Emitter for the apex-or-folio step of Lemma
14.1

This file provides the apex-grid branch of the MSO₂ queries used by **the apex-or-folio step of
Lemma 14.1**:

1. **Dynamic one-free-vertex MSO₂ formula (`apexGridDynFormula p a : Dyn.MSO2Formula (a + 1)`):**
   Over an `(a + 1)`-colored simple graph where colors `0, …, a - 1` mark the named set `X` and
   color `a` marks the hidden-suffix vertex `y`, `apexGridDynFormula p a` holds at vertex `z`
   if and only if `z = y` and the graph minus `X` contains an `apexGrid p`-minor model
   (`apexGridDynFormula_isOneFreeVertex`, `apexGridDynFormula_holdsOne_iff`).
2. **Static `BagQuery` formula (`apexGridBagFormula p : Mso.Formula 2 1 0 0 (p * p + 1) 0`):**
   Over a `(2, 1)`-labelled graph where vertex label `1` marks `X`, `apexGridBagFormula p`
   selects `p^2 + 1` pairwise disjoint induced-connected branches in `Q - X` realizing every
   edge of `apexGrid p` (`apexGridBagFormula_satisfies_iff`), matching the part of the apex-or-folio
   step of Lemma 14.1 ("On a marker report read the grid on the quotient bags by `BagQuery`").
-/

namespace MinorDecomp

open WordRAM WordRAM.Sep

@[expose] public section

/-! ## Section 1: Reusable `Dyn.MSO2Formula` combinators -/

namespace FolioApexMso

variable {numColors : ℕ}

/-- Conjunction of a list of `Dyn.MSO2Formula`s (right-associated, empty = `¬ ⊥`). -/
def conj : List (Dyn.MSO2Formula numColors) → Dyn.MSO2Formula numColors
  | [] => .neg .bot
  | φ :: fs => .and φ (conj fs)

/-- `k`-fold existential quantification over vertex-set variables `base, base + 1, …, base + k - 1`. -/
def exVSRange (base : ℕ) : ℕ → Dyn.MSO2Formula numColors → Dyn.MSO2Formula numColors
  | 0, φ => φ
  | k + 1, φ => .existsVS base (exVSRange (base + 1) k φ)

/-- Adjacency between vertex variables `x` and `y` using edge variable `0`:
`x ≠ y ∧ ∃ e₀, inc(x, e₀) ∧ inc(y, e₀)`. -/
def adj (x y : ℕ) : Dyn.MSO2Formula numColors :=
  .and (.neg (.vEq x y)) (.existsE 0 (.and (.inc x 0) (.inc y 0)))

/-- Vertex-set nonemptiness: `∃ v₁, v₁ ∈ X`. -/
def vNonempty (X : ℕ) : Dyn.MSO2Formula numColors :=
  .existsV 1 (.vMem 1 X)

/-- Vertex-set inclusion: `¬ ∃ v₁, v₁ ∈ X ∧ v₁ ∉ Y`. -/
def vSubset (X Y : ℕ) : Dyn.MSO2Formula numColors :=
  .neg (.existsV 1 (.and (.vMem 1 X) (.neg (.vMem 1 Y))))

/-- Vertex-set disjointness: `¬ ∃ v₁, v₁ ∈ X ∧ v₁ ∈ Y`. -/
def vDisjoint (X Y : ℕ) : Dyn.MSO2Formula numColors :=
  .neg (.existsV 1 (.and (.vMem 1 X) (.vMem 1 Y)))

/-- Vertex-set `X` avoids color `c`: `¬ ∃ v₁, v₁ ∈ X ∧ col c v₁`. -/
def vAvoidsColor (c : Fin numColors) (X : ℕ) : Dyn.MSO2Formula numColors :=
  .neg (.existsV 1 (.and (.vMem 1 X) (.col c 1)))

/-- Edge between vertex sets `X` and `Y`: `∃ v₁, ∃ v₂, v₁ ∈ X ∧ v₂ ∈ Y ∧ adj(v₁, v₂)`. -/
def vJoin (X Y : ℕ) : Dyn.MSO2Formula numColors :=
  .existsV 1 (.existsV 2 (.and (.vMem 1 X) (.and (.vMem 2 Y) (adj 1 2))))

/-- Induced connectivity of vertex set `X` using cut-witness variable `S` (`S ≠ X`):
`X` is nonempty and no nonempty proper subset `S ⊊ X` has zero edges to `X \ S`. -/
def vConnected (X S : ℕ) : Dyn.MSO2Formula numColors :=
  .and (vNonempty X)
    (.neg (.existsVS S
      (.and (vSubset S X)
        (.and (vNonempty S)
          (.and (.existsV 1 (.and (.vMem 1 X) (.neg (.vMem 1 S))))
            (.neg (.existsV 1 (.existsV 2
              (.and (.vMem 1 S)
                (.and (.vMem 2 X)
                  (.and (.neg (.vMem 2 S)) (adj 1 2))))))))))))

/-! ## Section 2: `apexGridDynFormula` (Branch 1 of the apex-or-folio step's dynamic query) -/

/-- Branch-connectivity clauses for `b = 0, …, p^2`, using cut variable `S = p^2 + 1`. -/
def apexBranchConnClauses (p a : ℕ) : List (Dyn.MSO2Formula (a + 1)) :=
  (List.range (p * p + 1)).map fun b => vConnected b (p * p + 1)

/-- Color-avoidance clauses: for each `b < p^2 + 1` and each `c < a`, branch `b` avoids color `c`. -/
def apexBranchAvoidClauses (p a : ℕ) : List (Dyn.MSO2Formula (a + 1)) :=
  (List.range (p * p + 1)).flatMap fun b =>
    (List.finRange a).map fun c => vAvoidsColor ⟨c.1, Nat.lt_succ_of_lt c.2⟩ b

/-- Pairwise disjointness clauses for `0 ≤ b₁ < b₂ ≤ p^2`. -/
def apexBranchDisjClauses (p a : ℕ) : List (Dyn.MSO2Formula (a + 1)) :=
  (List.range (p * p + 1)).flatMap fun b₁ =>
    ((List.range (p * p + 1 - (b₁ + 1))).map fun d => vDisjoint b₁ (b₁ + 1 + d))

/-- Horizontal grid-join clauses for `r < p, c < p - 1`. -/
def apexHorizJoinClauses (p a : ℕ) : List (Dyn.MSO2Formula (a + 1)) :=
  (List.range p).flatMap fun r =>
    (List.range (p - 1)).map fun c => vJoin (r * p + c) (r * p + c + 1)

/-- Vertical grid-join clauses for `r < p - 1, c < p`. -/
def apexVertJoinClauses (p a : ℕ) : List (Dyn.MSO2Formula (a + 1)) :=
  (List.range (p - 1)).flatMap fun r =>
    (List.range p).map fun c => vJoin (r * p + c) ((r + 1) * p + c)

/-- Apex-spoke join clauses for `u < p^2`. -/
def apexSpokeJoinClauses (p a : ℕ) : List (Dyn.MSO2Formula (a + 1)) :=
  (List.range (p * p)).map fun u => vJoin u (p * p)

/-- The complete one-free-vertex MSO₂ formula for the marker-report branch of the apex-or-folio step
of Lemma 14.1: vertex `0` carries marker color `a` (`z = y`) and there exist `p^2 + 1` pairwise
disjoint induced-connected vertex sets avoiding colors `0, …, a - 1` (`X`) with edges realizing
`apexGrid p`. -/
def apexGridDynFormula (p a : ℕ) : Dyn.MSO2Formula (a + 1) :=
  .and (.col ⟨a, Nat.lt_succ_self a⟩ 0)
    (exVSRange 0 (p * p + 1)
      (.and (conj (apexBranchConnClauses p a))
        (.and (conj (apexBranchAvoidClauses p a))
          (.and (conj (apexBranchDisjClauses p a))
            (.and (conj (apexHorizJoinClauses p a))
              (.and (conj (apexVertJoinClauses p a))
                (conj (apexSpokeJoinClauses p a))))))))

/-! ## Section 3: Static `BagQuery` formula for reading the `apexGrid p`-minor on quotient bags -/

/-- Static `BagQuery` MSO₂ formula (`Mso.Formula 2 1 0 0 (p * p + 1) 0`):
on a `(2, 1)`-labelled graph where vertex label `1` marks `X`, an assignment to the `p^2 + 1`
free vertex-set variables satisfies `apexGridBagFormula p` iff those sets are pairwise disjoint,
nonempty, induced-connected, disjoint from `X`, and realize all edges of `apexGrid p`. -/
def apexGridBagFormula (p : ℕ) : Mso.Formula 2 1 0 0 (p * p + 1) 0 :=
  let N := p * p + 1
  .and
    (Mso.Formula.conj ((List.finRange N).map fun i =>
      .and (Mso.Formula.vConnected i)
        (Mso.Formula.allV (Mso.Formula.imp (.vMem 0 i) (.neg (.vLab ⟨1, by decide⟩ 0))))))
    (.and
      (Mso.Formula.conj ((List.finRange N).flatMap fun i =>
        (List.finRange N).filterMap fun j =>
          if i.1 < j.1 then some (Mso.Formula.vDisjoint i j) else none))
      (Mso.Formula.conj ((apexGrid p).edges.filterMap fun e =>
        if h : e.1 < N ∧ e.2 < N then
          some (.exV (.exV (.and (.vMem 1 ⟨e.1, h.1⟩)
            (.and (.vMem 0 ⟨e.2, h.2⟩) (Mso.Formula.adj 1 0)))))
        else none)))

end FolioApexMso

end

/-! ## Section 4: Semantics and free-variable proofs for `apexGridDynFormula` -/

namespace FolioApexMso

open Dyn

private lemma sat_conj {numColors : ℕ} {G : ColoredGraph numColors} {env : MSO2Formula.Env}
    (fs : List (MSO2Formula numColors)) :
    (conj fs).Sat G env ↔ ∀ φ ∈ fs, φ.Sat G env := by
  induction fs with
  | nil => simp [conj, MSO2Formula.Sat]
  | cons φ tl ih => simp [conj, MSO2Formula.Sat, ih]

private lemma sat_adj {numColors : ℕ} {G : ColoredGraph numColors} {env : MSO2Formula.Env}
    {x y : ℕ} :
    (adj x y).Sat G env ↔ G.adj.Adj (env.vEnv x) (env.vEnv y) := by
  simp only [adj, MSO2Formula.Sat, Function.update_self, ColoredGraph.adj]
  constructor
  · rintro ⟨hne, e, he, hx, hy⟩
    refine ⟨hne, ?_⟩
    have hEq : e = s(env.vEnv x, env.vEnv y) := by
      induction e using Sym2.ind with
      | _ a b =>
        simp only [Sym2.mem_iff] at hx hy
        rcases hx with rfl | rfl <;> rcases hy with hy | hy
        · exact absurd hy.symm hne
        · rw [hy]
        · rw [hy, Sym2.eq_swap]
        · exact absurd hy.symm hne
    exact hEq ▸ he
  · rintro ⟨hne, he⟩
    exact ⟨hne, s(env.vEnv x, env.vEnv y), he, Sym2.mem_mk_left _ _, Sym2.mem_mk_right _ _⟩

private lemma sat_vNonempty {numColors : ℕ} {G : ColoredGraph numColors} {env : MSO2Formula.Env}
    {X : ℕ} (hX : env.vsEnv X ⊆ Finset.range G.n) :
    (vNonempty X).Sat G env ↔ (env.vsEnv X).Nonempty := by
  simp only [vNonempty, MSO2Formula.Sat, Function.update_self]
  exact ⟨fun ⟨v, _, hv⟩ => ⟨v, hv⟩, fun ⟨v, hv⟩ => ⟨v, Finset.mem_range.mp (hX hv), hv⟩⟩

private lemma sat_vSubset {numColors : ℕ} {G : ColoredGraph numColors} {env : MSO2Formula.Env}
    {X Y : ℕ} (hX : env.vsEnv X ⊆ Finset.range G.n) :
    (vSubset X Y).Sat G env ↔ env.vsEnv X ⊆ env.vsEnv Y := by
  simp only [vSubset, MSO2Formula.Sat, Function.update_self, not_exists, not_and, not_not]
  exact ⟨fun h v hv => h v (Finset.mem_range.mp (hX hv)) hv, fun h v _ hv => h hv⟩

private lemma sat_vDisjoint {numColors : ℕ} {G : ColoredGraph numColors} {env : MSO2Formula.Env}
    {X Y : ℕ} (hX : env.vsEnv X ⊆ Finset.range G.n) :
    (vDisjoint X Y).Sat G env ↔ Disjoint (env.vsEnv X) (env.vsEnv Y) := by
  simp only [vDisjoint, MSO2Formula.Sat, Function.update_self, not_exists, not_and, Finset.disjoint_left]
  exact ⟨fun h v hv => h v (Finset.mem_range.mp (hX hv)) hv, fun h v _ hv => h hv⟩

private lemma sat_vAvoidsColor {numColors : ℕ} {G : ColoredGraph numColors} {env : MSO2Formula.Env}
    {c : Fin numColors} {X : ℕ} (hX : env.vsEnv X ⊆ Finset.range G.n) :
    (vAvoidsColor c X).Sat G env ↔ Disjoint (env.vsEnv X) (G.color c) := by
  simp only [vAvoidsColor, MSO2Formula.Sat, Function.update_self, not_exists, not_and, Finset.disjoint_left]
  exact ⟨fun h v hv => h v (Finset.mem_range.mp (hX hv)) hv, fun h v _ hv => h hv⟩

private lemma sat_vJoin {numColors : ℕ} {G : ColoredGraph numColors} {env : MSO2Formula.Env}
    {X Y : ℕ} (hX : env.vsEnv X ⊆ Finset.range G.n) (hY : env.vsEnv Y ⊆ Finset.range G.n) :
    (vJoin X Y).Sat G env ↔ ∃ u ∈ env.vsEnv X, ∃ v ∈ env.vsEnv Y, G.adj.Adj u v := by
  simp only [vJoin, MSO2Formula.Sat, sat_adj, Function.update_self,
    Function.update_of_ne (by decide : (1 : ℕ) ≠ 2)]
  constructor
  · rintro ⟨u, _, v, _, hu, hv, hadj⟩; exact ⟨u, hu, v, hv, hadj⟩
  · rintro ⟨u, hu, v, hv, hadj⟩
    exact ⟨u, Finset.mem_range.mp (hX hu), v, Finset.mem_range.mp (hY hv), hu, hv, hadj⟩

private lemma sat_vConnected {numColors : ℕ} {G : ColoredGraph numColors} {env : MSO2Formula.Env}
    {X S : ℕ} (hXS : S ≠ X) (hX : env.vsEnv X ⊆ Finset.range G.n) :
    (vConnected X S).Sat G env ↔ (G.adj.induce (env.vsEnv X : Set ℕ)).Connected := by
  classical
  have hmem_upd : ∀ (T : Finset ℕ), Function.update env.vsEnv S T X = env.vsEnv X := fun _ =>
    Function.update_of_ne hXS.symm _ _
  simp only [vConnected, MSO2Formula.Sat, sat_vNonempty hX]
  constructor
  · rintro ⟨⟨v₀, hv₀⟩, hcut⟩
    refine { nonempty := ⟨⟨v₀, hv₀⟩⟩, preconnected := fun a b => ?_ }
    by_contra hnr
    let T : Finset ℕ := (env.vsEnv X).filter fun w =>
      ∃ hw : w ∈ env.vsEnv X, (G.adj.induce (env.vsEnv X : Set ℕ)).Reachable a ⟨w, hw⟩
    have hTX : T ⊆ env.vsEnv X := Finset.filter_subset _ _
    have hTsub : T ⊆ Finset.range G.n := hTX.trans hX
    have haT : a.1 ∈ T := Finset.mem_filter.mpr ⟨a.2, a.2, SimpleGraph.Reachable.refl a⟩
    have hbnotT : b.1 ∉ T := fun hb => by
      obtain ⟨_, _, hreach⟩ := Finset.mem_filter.mp hb
      exact hnr hreach
    apply hcut
    refine ⟨T, hTsub, ?_, ?_, ?_, ?_⟩
    · rw [sat_vSubset (by simpa [Function.update_self] using hTsub)]
      simpa [Function.update_self, hmem_upd] using hTX
    · rw [sat_vNonempty (by simpa [Function.update_self] using hTsub)]
      exact ⟨a.1, by simpa [Function.update_self] using haT⟩
    · refine ⟨b.1, Finset.mem_range.mp (hX b.2), ?_, ?_⟩
      · simp [hmem_upd]
      · simpa [Function.update_self] using hbnotT
    · rintro ⟨u, hu, v, hv, huT, hvX, hvnT, hadj⟩
      simp only [Function.update_self, hmem_upd, sat_adj,
        Function.update_of_ne (by decide : (1 : ℕ) ≠ 2)] at huT hvX hvnT hadj
      obtain ⟨_, huX, hreach⟩ := Finset.mem_filter.mp huT
      apply hvnT
      refine Finset.mem_filter.mpr ⟨hvX, hvX, hreach.trans ?_⟩
      exact SimpleGraph.Adj.reachable (show (G.adj.induce (env.vsEnv X : Set ℕ)).Adj ⟨u, huX⟩ ⟨v, hvX⟩ from hadj)
  · intro hconn
    obtain ⟨⟨v₀, hv₀⟩⟩ := hconn.nonempty
    refine ⟨⟨v₀, hv₀⟩, ?_⟩
    rintro ⟨T, hT, hsub, hne, ⟨w, _, hwX, hwnT⟩, hnoedge⟩
    rw [sat_vSubset (by simpa [Function.update_self] using hT)] at hsub
    rw [sat_vNonempty (by simpa [Function.update_self] using hT)] at hne
    simp only [Function.update_self, hmem_upd] at hsub hne hwX hwnT
    obtain ⟨u₀, hu₀T⟩ := hne
    obtain ⟨q⟩ := hconn.preconnected ⟨u₀, hsub hu₀T⟩ ⟨w, hwX⟩
    have hstep : ∀ {a b : (env.vsEnv X : Set ℕ)} (p : (G.adj.induce (env.vsEnv X : Set ℕ)).Walk a b),
        a.1 ∈ T → b.1 ∉ T → ∃ s ∈ T, ∃ t ∈ env.vsEnv X, t ∉ T ∧ G.adj.Adj s t := by
      intro a b p
      induction p with
      | nil => intro ha hb; exact absurd ha hb
      | @cons x y _ hxy _ ih =>
        intro hx hb
        by_cases hy : y.1 ∈ T
        · exact ih hy hb
        · exact ⟨x.1, hx, y.1, y.2, hy, hxy⟩
    obtain ⟨s, hsT, t, htX, htnT, hst⟩ := hstep q hu₀T hwnT
    exact hnoedge ⟨s, Finset.mem_range.mp (hT hsT), t, Finset.mem_range.mp (hX htX),
      by simpa [Function.update_self] using hsT,
      by simpa [hmem_upd] using htX,
      by simpa [Function.update_self] using htnT,
      by simpa [sat_adj, Function.update_self, Function.update_of_ne (by decide : (1 : ℕ) ≠ 2)] using hst⟩

private lemma sat_exVSRange {numColors : ℕ} {G : ColoredGraph numColors} :
    ∀ (k base : ℕ) (env : MSO2Formula.Env) (φ : MSO2Formula numColors),
      (exVSRange base k φ).Sat G env ↔
        ∃ f : Fin k → Finset ℕ, (∀ i, f i ⊆ Finset.range G.n) ∧
          φ.Sat G { env with
            vsEnv := fun v =>
              if h : base ≤ v ∧ v < base + k then f ⟨v - base, by wr_omega⟩ else env.vsEnv v }
  | 0, base, env, φ => by
    simp only [exVSRange]
    constructor
    · intro h
      refine ⟨Fin.elim0, fun i => Fin.elim0 i, ?_⟩
      have heq : { env with vsEnv := fun v =>
          if h : base ≤ v ∧ v < base + 0 then Fin.elim0 ⟨v - base, by wr_omega⟩ else env.vsEnv v } = env := by
        cases env; congr; funext v; simp
      rwa [heq]
    · rintro ⟨f, _, h⟩
      have heq : { env with vsEnv := fun v =>
          if h : base ≤ v ∧ v < base + 0 then f ⟨v - base, by wr_omega⟩ else env.vsEnv v } = env := by
        cases env; congr; funext v; simp
      rwa [heq] at h
  | k + 1, base, env, φ => by
    simp only [exVSRange, MSO2Formula.Sat, sat_exVSRange k (base + 1)]
    constructor
    · rintro ⟨S, hS, g, hg, hsat⟩
      refine ⟨Fin.cons S g, Fin.cases hS hg, ?_⟩
      have heq : (fun v => if h : base + 1 ≤ v ∧ v < base + 1 + k then g ⟨v - (base + 1), by wr_omega⟩
          else Function.update env.vsEnv base S v) =
          (fun v => if h : base ≤ v ∧ v < base + (k + 1) then
              Fin.cons (α := fun _ => Finset ℕ) S g ⟨v - base, by wr_omega⟩
            else env.vsEnv v) := by
        funext v
        by_cases h1 : base + 1 ≤ v ∧ v < base + 1 + k
        · have h2 : base ≤ v ∧ v < base + (k + 1) := by wr_omega
          rw [dite_eq_left_of_eq_true (eq_true h1), dite_eq_left_of_eq_true (eq_true h2)]
          have hsub : (⟨v - base, by wr_omega⟩ : Fin (k + 1)) = (⟨v - (base + 1), by wr_omega⟩ : Fin k).succ := by
            ext; simp only [Fin.val_succ]; wr_omega
          rw [hsub, Fin.cons_succ]
        · by_cases h0 : v = base
          · subst h0
            simp only [h1, ↓reduceDIte, Function.update_self, le_refl, Nat.lt_add_of_pos_right (Nat.succ_pos k),
              and_self, Nat.sub_self]
            rfl
          · have h2 : ¬ (base ≤ v ∧ v < base + (k + 1)) := by wr_omega
            simp only [h1, h2, ↓reduceDIte, Function.update_of_ne h0]
      rwa [← heq]
    · rintro ⟨f, hf, hsat⟩
      refine ⟨f 0, hf 0, fun i => f i.succ, fun i => hf i.succ, ?_⟩
      have heq : (fun v => if h : base + 1 ≤ v ∧ v < base + 1 + k then f (⟨v - (base + 1), by wr_omega⟩ : Fin k).succ
          else Function.update env.vsEnv base (f 0) v) =
          (fun v => if h : base ≤ v ∧ v < base + (k + 1) then f ⟨v - base, by wr_omega⟩
            else env.vsEnv v) := by
        funext v
        by_cases h1 : base + 1 ≤ v ∧ v < base + 1 + k
        · have h2 : base ≤ v ∧ v < base + (k + 1) := by wr_omega
          rw [dite_eq_left_of_eq_true (eq_true h1), dite_eq_left_of_eq_true (eq_true h2)]
          congr 1; exact Fin.ext (by change v - (base + 1) + 1 = v - base; wr_omega)
        · by_cases h0 : v = base
          · subst h0
            simp only [h1, ↓reduceDIte, Function.update_self, le_refl, Nat.lt_add_of_pos_right (Nat.succ_pos k),
              and_self, Nat.sub_self]
            rfl
          · have h2 : ¬ (base ≤ v ∧ v < base + (k + 1)) := by wr_omega
            simp only [h1, h2, ↓reduceDIte, Function.update_of_ne h0]
      rwa [heq]

private lemma freeVars_conj {numColors : ℕ} (fs : List (MSO2Formula numColors))
    {vs : Finset ℕ} (hfs : ∀ φ ∈ fs,
      let f := φ.freeVars
      f.1 = ∅ ∧ f.2.1 = ∅ ∧ f.2.2.1 ⊆ vs ∧ f.2.2.2 = ∅) :
    let f := (conj fs).freeVars
    f.1 = ∅ ∧ f.2.1 = ∅ ∧ f.2.2.1 ⊆ vs ∧ f.2.2.2 = ∅ := by
  induction fs with
  | nil => simp [conj, MSO2Formula.freeVars]
  | cons φ tl ih =>
    have h1 := hfs φ List.mem_cons_self
    have h2 := ih fun ψ hψ => hfs ψ (List.mem_cons_of_mem _ hψ)
    simp only [conj, MSO2Formula.freeVars]
    exact ⟨by simp [h1.1, h2.1], by simp [h1.2.1, h2.2.1],
      Finset.union_subset h1.2.2.1 h2.2.2.1, by simp [h1.2.2.2, h2.2.2.2]⟩

private lemma freeVars_exVSRange {numColors : ℕ} :
    ∀ (k base : ℕ) (φ : MSO2Formula numColors),
      (exVSRange base k φ).freeVars =
        (φ.freeVars.1, φ.freeVars.2.1,
         φ.freeVars.2.2.1.filter (fun v => !(base ≤ v ∧ v < base + k)),
         φ.freeVars.2.2.2)
  | 0, base, φ => by
    simp only [exVSRange, Nat.add_zero]
    ext1
    · rfl
    · ext1
      · rfl
      · ext1
        · ext x; simp; wr_omega
        · rfl
  | k + 1, base, φ => by
    simp only [exVSRange, MSO2Formula.freeVars, freeVars_exVSRange k (base + 1) φ]
    ext1
    · rfl
    · ext1
      · rfl
      · ext1
        · ext x; simp only [Finset.mem_erase, Finset.mem_filter, Bool.not_eq_true',
            decide_eq_false_iff_not]
          constructor
          · rintro ⟨hne, hx, hnot⟩; exact ⟨hx, by wr_omega⟩
          · rintro ⟨hx, hnot⟩; exact ⟨by wr_omega, hx, by wr_omega⟩
        · rfl

/-- `apexGridDynFormula p a` has only free vertex variable `0` (`IsOneFreeVertex`). -/
public theorem apexGridDynFormula_isOneFreeVertex (p a : ℕ) :
    (apexGridDynFormula p a).IsOneFreeVertex := by
  let vs := Finset.range (p * p + 1)
  have h1 : ∀ φ ∈ apexBranchConnClauses p a,
      let f := φ.freeVars; f.1 = ∅ ∧ f.2.1 = ∅ ∧ f.2.2.1 ⊆ vs ∧ f.2.2.2 = ∅ := by
    intro φ hφ
    obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hφ
    have hb' : b ∈ vs := Finset.mem_range.mpr (List.mem_range.mp hb)
    simp only [vConnected, vNonempty, vSubset, adj, MSO2Formula.freeVars]
    refine ⟨by ext x; simp; tauto, by ext x; simp, fun x hx => ?_, by ext x; simp⟩
    simp only [Finset.mem_union, Finset.mem_erase, Finset.mem_singleton, Finset.notMem_empty,
      or_false] at hx
    rcases hx with rfl | ⟨hne, hmem⟩
    · exact hb'
    · rcases hmem with (rfl | rfl) | (rfl | ((rfl | rfl) | (rfl | rfl | rfl))) <;>
        first | exact hb' | exact absurd rfl hne
  have h2 : ∀ φ ∈ apexBranchAvoidClauses p a,
      let f := φ.freeVars; f.1 = ∅ ∧ f.2.1 = ∅ ∧ f.2.2.1 ⊆ vs ∧ f.2.2.2 = ∅ := by
    intro φ hφ
    obtain ⟨b, hb, hφ'⟩ := List.mem_flatMap.mp hφ
    obtain ⟨c, _, rfl⟩ := List.mem_map.mp hφ'
    have hb' : b ∈ vs := Finset.mem_range.mpr (List.mem_range.mp hb)
    simp only [vAvoidsColor, MSO2Formula.freeVars]
    exact ⟨by ext x; simp, by ext x; simp, fun x hx => by
      simp only [Finset.mem_union, Finset.mem_singleton, Finset.notMem_empty, or_false] at hx
      exact hx ▸ hb', by ext x; simp⟩
  have h3 : ∀ φ ∈ apexBranchDisjClauses p a,
      let f := φ.freeVars; f.1 = ∅ ∧ f.2.1 = ∅ ∧ f.2.2.1 ⊆ vs ∧ f.2.2.2 = ∅ := by
    intro φ hφ
    obtain ⟨b₁, hb₁, hφ'⟩ := List.mem_flatMap.mp hφ
    obtain ⟨d, hd, rfl⟩ := List.mem_map.mp hφ'
    rw [List.mem_range] at hb₁ hd
    simp only [vDisjoint, MSO2Formula.freeVars]
    refine ⟨by ext x; simp, by ext x; simp, fun x hx => ?_, by ext x; simp⟩
    simp only [Finset.mem_union, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl <;> exact Finset.mem_range.mpr (by wr_omega)
  have h4 : ∀ φ ∈ apexHorizJoinClauses p a,
      let f := φ.freeVars; f.1 = ∅ ∧ f.2.1 = ∅ ∧ f.2.2.1 ⊆ vs ∧ f.2.2.2 = ∅ := by
    intro φ hφ
    obtain ⟨r, hr, hφ'⟩ := List.mem_flatMap.mp hφ
    obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hφ'
    rw [List.mem_range] at hr hc
    simp only [vJoin, adj, MSO2Formula.freeVars]
    refine ⟨by ext x; simp; tauto, by ext x; simp, fun x hx => ?_, by ext x; simp⟩
    simp only [Finset.mem_union, Finset.mem_singleton, Finset.notMem_empty, or_false] at hx
    have h1 := gridVertex_lt hr (by wr_omega : c < p)
    have h2 := gridVertex_lt hr (by wr_omega : c + 1 < p)
    unfold gridVertex at h1 h2
    rcases hx with rfl | rfl <;> exact Finset.mem_range.mpr (by wr_omega)
  have h5 : ∀ φ ∈ apexVertJoinClauses p a,
      let f := φ.freeVars; f.1 = ∅ ∧ f.2.1 = ∅ ∧ f.2.2.1 ⊆ vs ∧ f.2.2.2 = ∅ := by
    intro φ hφ
    obtain ⟨r, hr, hφ'⟩ := List.mem_flatMap.mp hφ
    obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hφ'
    rw [List.mem_range] at hr hc
    simp only [vJoin, adj, MSO2Formula.freeVars]
    refine ⟨by ext x; simp; tauto, by ext x; simp, fun x hx => ?_, by ext x; simp⟩
    simp only [Finset.mem_union, Finset.mem_singleton, Finset.notMem_empty, or_false] at hx
    have h1 := gridVertex_lt (by wr_omega : r < p) hc
    have h2 := gridVertex_lt (by wr_omega : r + 1 < p) hc
    unfold gridVertex at h1 h2
    rcases hx with rfl | rfl <;> exact Finset.mem_range.mpr (by wr_omega)
  have h6 : ∀ φ ∈ apexSpokeJoinClauses p a,
      let f := φ.freeVars; f.1 = ∅ ∧ f.2.1 = ∅ ∧ f.2.2.1 ⊆ vs ∧ f.2.2.2 = ∅ := by
    intro φ hφ
    obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hφ
    rw [List.mem_range] at hu
    simp only [vJoin, adj, MSO2Formula.freeVars]
    refine ⟨by ext x; simp; tauto, by ext x; simp, fun x hx => ?_, by ext x; simp⟩
    simp only [Finset.mem_union, Finset.mem_singleton, Finset.notMem_empty, or_false] at hx
    rcases hx with rfl | rfl <;> exact Finset.mem_range.mpr (by wr_omega)
  have hc1 := freeVars_conj _ h1
  have hc2 := freeVars_conj _ h2
  have hc3 := freeVars_conj _ h3
  have hc4 := freeVars_conj _ h4
  have hc5 := freeVars_conj _ h5
  have hc6 := freeVars_conj _ h6
  unfold MSO2Formula.IsOneFreeVertex apexGridDynFormula
  simp only [MSO2Formula.freeVars, freeVars_exVSRange]
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp [hc1.1, hc2.1, hc3.1, hc4.1, hc5.1, hc6.1]
  · simp [hc1.2.1, hc2.2.1, hc3.2.1, hc4.2.1, hc5.2.1, hc6.2.1]
  · ext v
    simp only [Finset.empty_union, Finset.mem_filter, Finset.mem_union, Bool.not_eq_true',
      decide_eq_false_iff_not, Finset.notMem_empty, iff_false, not_and]
    intro hmem hnot
    have hvs : v ∈ vs := by
      rcases hmem with h | h | h | h | h | h
      · exact hc1.2.2.1 h
      · exact hc2.2.2.1 h
      · exact hc3.2.2.1 h
      · exact hc4.2.2.1 h
      · exact hc5.2.2.1 h
      · exact hc6.2.2.1 h
    exact hnot (Nat.zero_le v) (by simpa [vs] using hvs)
  · simp [hc1.2.2.2, hc2.2.2.2, hc3.2.2.2, hc4.2.2.2, hc5.2.2.2, hc6.2.2.2]

/-- Exact semantic equivalence for `apexGridDynFormula p a`: on any `(a + 1)`-colored simple graph
`C` realizing a valid graph `Q` with `X` given by colors `0, …, a - 1` and marker `y` given by
color `a`, `apexGridDynFormula p a` holds at `z` iff `z = y` and `HasApexGridMinorOff Q X p`. -/
public theorem apexGridDynFormula_holdsOne_iff {p a : ℕ} {Q : Graph} {C : ColoredGraph (a + 1)}
    {X : Finset ℕ} {y z : ℕ}
    (hn : C.n = Q.n) (hadj : C.adj = Q.adj)
    (hcolX : ∀ v, v ∈ X ↔ ∃ c : Fin a, v ∈ C.color ⟨c.1, Nat.lt_succ_of_lt c.2⟩)
    (hcolY : ∀ v, v ∈ C.color ⟨a, Nat.lt_succ_self a⟩ ↔ v = y) :
    (apexGridDynFormula p a).HoldsOne C z ↔ z = y ∧ HasApexGridMinorOff Q X p := by
  classical
  have hapex_n : (apexGrid p).n = p * p + 1 := rfl
  unfold MSO2Formula.HoldsOne apexGridDynFormula
  simp only [MSO2Formula.Sat, hcolY, sat_exVSRange]
  refine and_congr_right fun _ => ?_
  let envOf (f : Fin (p * p + 1) → Finset ℕ) : MSO2Formula.Env :=
    { vEnv := fun _ => z, eEnv := fun _ => s(0, 0),
      vsEnv := fun v => if h : 0 ≤ v ∧ v < 0 + (p * p + 1) then f ⟨v - 0, by wr_omega⟩ else ∅,
      esEnv := fun _ => ∅ }
  have hvs_lt : ∀ (f : Fin (p * p + 1) → Finset ℕ) (b : ℕ) (hb : b < p * p + 1),
      (envOf f).vsEnv b = f ⟨b, hb⟩ := fun f b hb => by
    simp [envOf, hb]
  constructor
  · rintro ⟨f, hf, hsat⟩
    simp only [sat_conj] at hsat
    obtain ⟨hconn, hav, hdisj, hhoriz, hvert, hspoke⟩ := hsat
    let B (x : ℕ) : Finset ℕ := if hx : x < p * p + 1 then f ⟨x, hx⟩ else ∅
    have hB_lt : ∀ x (hx : x < p * p + 1), B x = f ⟨x, hx⟩ := fun x hx =>
      dite_eq_left hx
    have hB_sub : ∀ x < (apexGrid p).n, ∀ v ∈ B x, v < Q.n := by
      intro x hx v hv
      have hx' : x < p * p + 1 := hapex_n ▸ hx
      rw [hB_lt x hx'] at hv
      exact hn ▸ Finset.mem_range.mp (hf ⟨x, hx'⟩ hv)
    have hB_conn : ∀ x < (apexGrid p).n, Q.IsConnectedSet (B x : Set ℕ) := by
      intro x hx
      have hx' : x < p * p + 1 := hapex_n ▸ hx
      have hc := hconn (vConnected x (p * p + 1))
        (List.mem_map.mpr ⟨x, List.mem_range.mpr hx', rfl⟩)
      rw [sat_vConnected (by wr_omega) (by rw [hvs_lt f x hx']; exact hf ⟨x, hx'⟩)] at hc
      rw [hB_lt x hx']
      rw [hvs_lt f x hx', hadj] at hc
      exact hc
    have hB_disj : ∀ x < (apexGrid p).n, ∀ y' < (apexGrid p).n, x ≠ y' → Disjoint (B x) (B y') := by
      intro x hx y' hy' hxy
      have hx' : x < p * p + 1 := hapex_n ▸ hx; have hy'' : y' < p * p + 1 := hapex_n ▸ hy'
      rw [hB_lt x hx', hB_lt y' hy'']
      rcases lt_or_gt_of_ne hxy with hlt | hgt
      · have hd := hdisj (vDisjoint x y') (by
          refine List.mem_flatMap.mpr ⟨x, List.mem_range.mpr hx', List.mem_map.mpr ⟨y' - (x + 1),
            List.mem_range.mpr (by wr_omega), ?_⟩⟩
          congr 1; wr_omega)
        rw [sat_vDisjoint (by rw [hvs_lt f x hx']; exact hf ⟨x, hx'⟩), hvs_lt f x hx', hvs_lt f y' hy''] at hd
        exact hd
      · have hd := hdisj (vDisjoint y' x) (by
          refine List.mem_flatMap.mpr ⟨y', List.mem_range.mpr hy'', List.mem_map.mpr ⟨x - (y' + 1),
            List.mem_range.mpr (by wr_omega), ?_⟩⟩
          congr 1; wr_omega)
        rw [sat_vDisjoint (by rw [hvs_lt f y' hy'']; exact hf ⟨y', hy''⟩), hvs_lt f y' hy'', hvs_lt f x hx'] at hd
        exact hd.symm
    have hB_join : ∀ j : Fin (apexGrid p).m,
        ∃ u ∈ B ((apexGrid p).edge j).1, ∃ v ∈ B ((apexGrid p).edge j).2, Q.adj.Adj u v := by
      intro j
      have he : (apexGrid p).edge j ∈ (apexGrid p).edges := List.getElem_mem j.2
      simp only [apexGrid, grid, List.mem_append, List.mem_flatMap, List.mem_map, List.mem_range] at he
      rcases he with (⟨r, hr, c, hc, heq⟩ | ⟨r, hr, c, hc, heq⟩) | ⟨u, hu, heq⟩
      · have h1 := gridVertex_lt hr (by wr_omega : c < p)
        have h2 := gridVertex_lt hr (by wr_omega : c + 1 < p)
        have hj := hhoriz (vJoin (r * p + c) (r * p + c + 1))
          (List.mem_flatMap.mpr ⟨r, List.mem_range.mpr hr,
            List.mem_map.mpr ⟨c, List.mem_range.mpr hc, rfl⟩⟩)
        rw [sat_vJoin (by rw [hvs_lt f _ (by unfold gridVertex at h1; wr_omega)]; exact hf _)
          (by rw [hvs_lt f _ (by unfold gridVertex at h2; wr_omega)]; exact hf _),
          hvs_lt f _ (by unfold gridVertex at h1; wr_omega),
          hvs_lt f _ (by unfold gridVertex at h2; wr_omega), hadj] at hj
        have heq' : (apexGrid p).edge j = (r * p + c, r * p + c + 1) := heq.symm
        rw [heq']; dsimp only
        rwa [hB_lt _ (by unfold gridVertex at h1; wr_omega), hB_lt _ (by unfold gridVertex at h2; wr_omega)]
      · have h1 := gridVertex_lt (by wr_omega : r < p) hc
        have h2 := gridVertex_lt (by wr_omega : r + 1 < p) hc
        have hj := hvert (vJoin (r * p + c) ((r + 1) * p + c))
          (List.mem_flatMap.mpr ⟨r, List.mem_range.mpr hr,
            List.mem_map.mpr ⟨c, List.mem_range.mpr hc, rfl⟩⟩)
        rw [sat_vJoin (by rw [hvs_lt f _ (by unfold gridVertex at h1; wr_omega)]; exact hf _)
          (by rw [hvs_lt f _ (by unfold gridVertex at h2; wr_omega)]; exact hf _),
          hvs_lt f _ (by unfold gridVertex at h1; wr_omega),
          hvs_lt f _ (by unfold gridVertex at h2; wr_omega), hadj] at hj
        have heq' : (apexGrid p).edge j = (r * p + c, (r + 1) * p + c) := heq.symm
        rw [heq']; dsimp only
        rwa [hB_lt _ (by unfold gridVertex at h1; wr_omega), hB_lt _ (by unfold gridVertex at h2; wr_omega)]
      · have hj := hspoke (vJoin u (p * p))
          (List.mem_map.mpr ⟨u, List.mem_range.mpr hu, rfl⟩)
        rw [sat_vJoin (by rw [hvs_lt f _ (by wr_omega)]; exact hf _)
          (by rw [hvs_lt f _ (by wr_omega)]; exact hf _),
          hvs_lt f _ (by wr_omega), hvs_lt f _ (by wr_omega), hadj] at hj
        have heq' : (apexGrid p).edge j = (u, p * p) := heq.symm
        rw [heq']; dsimp only
        rwa [hB_lt _ (by wr_omega), hB_lt _ (by wr_omega)]
    obtain ⟨M, hM, hMb⟩ := mkMinorModelOfAdj (apexGrid_isValid p) B hB_sub hB_conn hB_disj hB_join
    refine ⟨M, hM, fun x hx => ?_⟩
    rw [hMb x hx, Set.disjoint_left]
    intro v hv hvX
    obtain ⟨c, hvc⟩ := (hcolX v).mp hvX
    have hx' : x < p * p + 1 := hapex_n ▸ hx
    have ha' := hav (vAvoidsColor ⟨c.1, Nat.lt_succ_of_lt c.2⟩ x)
      (List.mem_flatMap.mpr ⟨x, List.mem_range.mpr hx',
        List.mem_map.mpr ⟨c, List.mem_finRange c, rfl⟩⟩)
    rw [sat_vAvoidsColor (by rw [hvs_lt f x hx']; exact hf ⟨x, hx'⟩), hvs_lt f x hx'] at ha'
    rw [hB_lt x hx'] at hv
    exact Finset.disjoint_left.mp ha' hv hvc
  · rintro ⟨M, hM, hMdisj⟩
    let f : Fin (p * p + 1) → Finset ℕ := fun i => (M.branch.getD i.1 []).toFinset
    have hf_mem : ∀ (i : Fin (p * p + 1)) (v : ℕ), v ∈ f i ↔ v ∈ M.branchSet i.1 :=
      fun _ _ => List.mem_toFinset
    have hf_sub : ∀ i : Fin (p * p + 1), f i ⊆ Finset.range C.n := fun i v hv =>
      Finset.mem_range.mpr (hn.symm ▸ hM.2.2.1 i.1 (hapex_n.symm ▸ i.2) v ((hf_mem i v).mp hv))
    refine ⟨f, hf_sub, ?_⟩
    simp only [sat_conj]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro φ hφ
      obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hφ
      have hb' : b < p * p + 1 := List.mem_range.mp hb
      rw [sat_vConnected (by wr_omega) (by rw [hvs_lt f b hb']; exact hf_sub ⟨b, hb'⟩),
        hvs_lt f b hb', hadj]
      have hcoe : (f ⟨b, hb'⟩ : Set ℕ) = M.branchSet b := Set.ext (hf_mem ⟨b, hb'⟩)
      rw [hcoe]; exact hM.2.2.2.1 b (hapex_n.symm ▸ hb')
    · intro φ hφ
      obtain ⟨b, hb, hφ'⟩ := List.mem_flatMap.mp hφ
      obtain ⟨c, _, rfl⟩ := List.mem_map.mp hφ'
      have hb' : b < p * p + 1 := List.mem_range.mp hb
      rw [sat_vAvoidsColor (by rw [hvs_lt f b hb']; exact hf_sub ⟨b, hb'⟩), hvs_lt f b hb',
        Finset.disjoint_left]
      intro v hvb hvc
      exact Set.disjoint_left.mp (hMdisj b (hapex_n.symm ▸ hb'))
        ((hf_mem ⟨b, hb'⟩ v).mp hvb) ((hcolX v).mpr ⟨c, hvc⟩)
    · intro φ hφ
      obtain ⟨b₁, hb₁, hφ'⟩ := List.mem_flatMap.mp hφ
      obtain ⟨d, hd, rfl⟩ := List.mem_map.mp hφ'
      rw [List.mem_range] at hb₁ hd
      rw [sat_vDisjoint (by rw [hvs_lt f b₁ hb₁]; exact hf_sub _),
        hvs_lt f b₁ hb₁, hvs_lt f (b₁ + 1 + d) (by wr_omega), Finset.disjoint_left]
      intro v hv1 hv2
      exact Set.disjoint_left.mp
        (hM.2.2.2.2.1 b₁ (hapex_n.symm ▸ hb₁) (b₁ + 1 + d) (hapex_n.symm ▸ (by wr_omega)) (by wr_omega))
        ((hf_mem ⟨b₁, hb₁⟩ v).mp hv1) ((hf_mem ⟨b₁ + 1 + d, by wr_omega⟩ v).mp hv2)
    · intro φ hφ
      obtain ⟨r, hr, hφ'⟩ := List.mem_flatMap.mp hφ
      obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hφ'
      rw [List.mem_range] at hr hc
      have h1 := gridVertex_lt hr (by wr_omega : c < p)
      have h2 := gridVertex_lt hr (by wr_omega : c + 1 < p)
      rw [sat_vJoin (by rw [hvs_lt f _ (by unfold gridVertex at h1; wr_omega)]; exact hf_sub _)
        (by rw [hvs_lt f _ (by unfold gridVertex at h2; wr_omega)]; exact hf_sub _),
        hvs_lt f _ (by unfold gridVertex at h1; wr_omega),
        hvs_lt f _ (by unfold gridVertex at h2; wr_omega), hadj]
      have he : (gridVertex p r c, gridVertex p r (c + 1)) ∈ (apexGrid p).edges := by
        simp only [apexGrid, grid, List.mem_append, List.mem_flatMap, List.mem_map, List.mem_range]
        exact Or.inl (Or.inl ⟨r, hr, c, hc, rfl⟩)
      obtain ⟨idx, hidx, heq⟩ := List.mem_iff_getElem.mp he
      obtain ⟨hm, u, hu, v, hv, hj⟩ := hM.2.2.2.2.2 ⟨idx, hidx⟩
      change u ∈ M.branchSet ((apexGrid p).edges[idx]'hidx).1 at hu
      change v ∈ M.branchSet ((apexGrid p).edges[idx]'hidx).2 at hv
      rw [heq] at hu hv
      have h1' : gridVertex p r c < p * p + 1 := by wr_omega
      have h2' : gridVertex p r (c + 1) < p * p + 1 := by wr_omega
      have hne : u ≠ v := fun h => Set.disjoint_left.mp
        (hM.2.2.2.2.1 _ (hapex_n.symm ▸ h1') _ (hapex_n.symm ▸ h2') (by unfold gridVertex; wr_omega))
        hu (h ▸ hv)
      exact ⟨u, (hf_mem _ u).mpr hu, v, (hf_mem _ v).mpr hv,
        ⟨hne, Q.edge ⟨M.edge.getD idx 0, hm⟩, List.getElem_mem hm, hj⟩⟩
    · intro φ hφ
      obtain ⟨r, hr, hφ'⟩ := List.mem_flatMap.mp hφ
      obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hφ'
      rw [List.mem_range] at hr hc
      have h1 := gridVertex_lt (by wr_omega : r < p) hc
      have h2 := gridVertex_lt (by wr_omega : r + 1 < p) hc
      rw [sat_vJoin (by rw [hvs_lt f _ (by unfold gridVertex at h1; wr_omega)]; exact hf_sub _)
        (by rw [hvs_lt f _ (by unfold gridVertex at h2; wr_omega)]; exact hf_sub _),
        hvs_lt f _ (by unfold gridVertex at h1; wr_omega),
        hvs_lt f _ (by unfold gridVertex at h2; wr_omega), hadj]
      have he : (gridVertex p r c, gridVertex p (r + 1) c) ∈ (apexGrid p).edges := by
        simp only [apexGrid, grid, List.mem_append, List.mem_flatMap, List.mem_map, List.mem_range]
        exact Or.inl (Or.inr ⟨r, hr, c, hc, rfl⟩)
      obtain ⟨idx, hidx, heq⟩ := List.mem_iff_getElem.mp he
      obtain ⟨hm, u, hu, v, hv, hj⟩ := hM.2.2.2.2.2 ⟨idx, hidx⟩
      change u ∈ M.branchSet ((apexGrid p).edges[idx]'hidx).1 at hu
      change v ∈ M.branchSet ((apexGrid p).edges[idx]'hidx).2 at hv
      rw [heq] at hu hv
      have h1' : gridVertex p r c < p * p + 1 := by wr_omega
      have h2' : gridVertex p (r + 1) c < p * p + 1 := by wr_omega
      have hne : u ≠ v := fun h => Set.disjoint_left.mp
        (hM.2.2.2.2.1 _ (hapex_n.symm ▸ h1') _ (hapex_n.symm ▸ h2') (by unfold gridVertex; wr_nlinarith))
        hu (h ▸ hv)
      exact ⟨u, (hf_mem _ u).mpr hu, v, (hf_mem _ v).mpr hv,
        ⟨hne, Q.edge ⟨M.edge.getD idx 0, hm⟩, List.getElem_mem hm, hj⟩⟩
    · intro φ hφ
      obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hφ
      rw [List.mem_range] at hu
      rw [sat_vJoin (by rw [hvs_lt f _ (by wr_omega)]; exact hf_sub _)
        (by rw [hvs_lt f _ (by wr_omega)]; exact hf_sub _),
        hvs_lt f _ (by wr_omega), hvs_lt f _ (by wr_omega), hadj]
      have he : (u, p * p) ∈ (apexGrid p).edges := by
        simp only [apexGrid, List.mem_append, List.mem_map, List.mem_range]
        exact Or.inr ⟨u, hu, rfl⟩
      obtain ⟨idx, hidx, heq⟩ := List.mem_iff_getElem.mp he
      obtain ⟨hm, a', ha', b', hb', hj⟩ := hM.2.2.2.2.2 ⟨idx, hidx⟩
      change a' ∈ M.branchSet ((apexGrid p).edges[idx]'hidx).1 at ha'
      change b' ∈ M.branchSet ((apexGrid p).edges[idx]'hidx).2 at hb'
      rw [heq] at ha' hb'
      have hne : a' ≠ b' := fun h => Set.disjoint_left.mp
        (hM.2.2.2.2.1 _ (hapex_n.symm ▸ (by wr_omega)) _ (hapex_n.symm ▸ (by wr_omega)) (by wr_omega))
        ha' (h ▸ hb')
      exact ⟨a', (hf_mem _ a').mpr ha', b', (hf_mem _ b').mpr hb',
        ⟨hne, Q.edge ⟨M.edge.getD idx 0, hm⟩, List.getElem_mem hm, hj⟩⟩

/-! ## Section 5: Semantics of `apexGridBagFormula` (for `BagQuery` on a marker stop) -/

/-- Exact semantic equivalence for `apexGridBagFormula p`: on a valid `(2, 1)`-labelled graph `L`
whose vertices with label `1` are `X`, an assignment `A` satisfies `apexGridBagFormula p` iff
`A.vSets` are `p^2 + 1` pairwise disjoint induced-connected subsets of `V(L) \ X` with joining
edges realizing `apexGrid p`. -/
public theorem apexGridBagFormula_satisfies_iff {p : ℕ} {L : Mso.LabelledGraph} {X : Finset ℕ}
    (hL : L.IsValid 2 1)
    (hLab : ∀ v (hv : v < L.graph.n), L.vLabAt v (hL.2.1.symm ▸ hv) = 1 ↔ v ∈ X)
    (A : Mso.Assignment (p * p + 1) 0) :
    (apexGridBagFormula p).Satisfies L A ↔
      A.Valid L.graph ∧
      (∀ i : Fin (p * p + 1), L.graph.IsConnectedSet (A.vSets i : Set ℕ) ∧ Disjoint (A.vSets i) X) ∧
      (∀ i j : Fin (p * p + 1), i ≠ j → Disjoint (A.vSets i) (A.vSets j)) ∧
      (∀ j : Fin (apexGrid p).m,
        let e := (apexGrid p).edge j
        let hlt := apexGrid_isValid p e (List.getElem_mem j.2)
        ∃ u ∈ A.vSets ⟨e.1, hlt.1⟩, ∃ v ∈ A.vSets ⟨e.2, hlt.2⟩, L.graph.adj.Adj u v) := by
  unfold Mso.Formula.Satisfies apexGridBagFormula
  refine and_congr_right fun hA => ?_
  simp only [Mso.Formula.Sat, Mso.Formula.sat_conj]
  constructor
  · rintro ⟨h1, h2, h3⟩
    refine ⟨fun i => ?_, fun i j hij => ?_, fun j => ?_⟩
    · have hi := h1 _ (List.mem_map.mpr ⟨i, List.mem_finRange i, rfl⟩)
      simp only [Mso.Formula.Sat, Mso.Formula.sat_allV, Mso.Formula.sat_imp] at hi
      refine ⟨(Mso.Formula.sat_vConnected (hA.1 i)).mp hi.1, Finset.disjoint_left.mpr fun v hvi hvX => ?_⟩
      have hvlt : v < L.graph.n := Finset.mem_range.mp (hA.1 i hvi)
      have hnot := hi.2 v hvlt hvi
      exact hnot ⟨hL.2.1.symm ▸ hvlt, (hLab v hvlt).mpr hvX⟩
    · rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hij) with hlt | hgt
      · have hd := h2 (Mso.Formula.vDisjoint i j) (List.mem_flatMap.mpr ⟨i, List.mem_finRange i,
          List.mem_filterMap.mpr ⟨j, List.mem_finRange j, by simp [hlt]⟩⟩)
        exact (Mso.Formula.sat_vDisjoint (hA.1 i)).mp hd
      · have hd := h2 (Mso.Formula.vDisjoint j i) (List.mem_flatMap.mpr ⟨j, List.mem_finRange j,
          List.mem_filterMap.mpr ⟨i, List.mem_finRange i, by simp [hgt]⟩⟩)
        exact ((Mso.Formula.sat_vDisjoint (hA.1 j)).mp hd).symm
    · have hlt := apexGrid_isValid p _ (List.getElem_mem j.2)
      have h1 : ((apexGrid p).edge j).1 < p * p + 1 := hlt.1
      have h2 : ((apexGrid p).edge j).2 < p * p + 1 := hlt.2
      have hj := h3 (.exV (.exV (.and (.vMem 1 ⟨((apexGrid p).edge j).1, h1⟩)
            (.and (.vMem 0 ⟨((apexGrid p).edge j).2, h2⟩) (Mso.Formula.adj 1 0)))))
        (List.mem_filterMap.mpr ⟨(apexGrid p).edge j, List.getElem_mem j.2, by
          simp only [h1, h2, and_self, ↓reduceDIte]⟩)
      simp only [Mso.Formula.Sat, Mso.Formula.sat_adj, Mso.Env.consV, Fin.cons_zero] at hj
      obtain ⟨u, _, v, _, hu, hv, hadj⟩ := hj
      exact ⟨u, hu, v, hv, hadj⟩
  · rintro ⟨h1, h2, h3⟩
    refine ⟨?_, ?_, ?_⟩
    · intro φ hφ
      obtain ⟨i, _, rfl⟩ := List.mem_map.mp hφ
      simp only [Mso.Formula.Sat, Mso.Formula.sat_allV, Mso.Formula.sat_imp]
      refine ⟨(Mso.Formula.sat_vConnected (hA.1 i)).mpr (h1 i).1, fun v hv hvi ⟨_, hlab⟩ => ?_⟩
      exact Finset.disjoint_left.mp (h1 i).2 hvi ((hLab v hv).mp hlab)
    · intro φ hφ
      obtain ⟨i, _, hφ'⟩ := List.mem_flatMap.mp hφ
      obtain ⟨j, _, hopt⟩ := List.mem_filterMap.mp hφ'
      split_ifs at hopt with hij
      simp only [Option.some.injEq] at hopt; subst hopt
      exact (Mso.Formula.sat_vDisjoint (hA.1 i)).mpr (h2 i j (fun h => by subst h; wr_omega))
    · intro φ hφ
      obtain ⟨e, he, hopt⟩ := List.mem_filterMap.mp hφ
      split_ifs at hopt with hlt
      simp only [Option.some.injEq] at hopt; subst hopt
      obtain ⟨idx, hidx, rfl⟩ := List.mem_iff_getElem.mp he
      obtain ⟨u, hu, v, hv, hadj⟩ := h3 ⟨idx, hidx⟩
      simp only [Mso.Formula.Sat, Mso.Formula.sat_adj, Mso.Env.consV, Fin.cons_zero]
      exact ⟨u, Finset.mem_range.mp (hA.1 _ hu), v, Finset.mem_range.mp (hA.1 _ hv), hu, hv, hadj⟩

section WramEmitter

end WramEmitter

end FolioApexMso

end MinorDecomp
