module

public import WordRAM.DataStructure
public import MinorDecomp.Lean.Defs
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Computability.Partrec

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import MinorDecomp.Wram.FastArithHook

/-!
# Colored graphs, MSO₂ formulas, and the time bound for Lemma 11.4

This file gives the objects in which the dynamic data structure of **Lemma 11.4** (One
bounded-width sweep) is stated, in the promise
setting (**[Dyn2023, Lemma 3.9]** paired with **[KPS, Theorem 4.4 and Appendix B]**). The
contract itself is `DynMSO2Contract` (`MinorDecomp/Dyn/Contract.lean`).

* **State (`ColoredGraph numColors`):** a simple undirected graph on a fixed vertex set
  `{0, …, n - 1}` equipped with `numColors` unary vertex-colour predicates (subsets of vertices,
  not necessarily disjoint, as in `[KPS, Section 4.1]`).
* **Treewidth promise (`ColoredGraph.HasTreewidthAtMost k`):** at every step, the underlying graph
  has a tree decomposition (`MinorDecomp.TreeDecomp`) of width at most `k` (`max(b, 2)` in
  Lemma 11.4).
* **Operations** (specified in `MinorDecomp/Dyn/Contract.lean`):
  - `init`: an edgeless, colourless graph on `n` vertices, in linear time `c · (n + 1)`;
  - `addEdge`: insert edge `uv` under the promise that the resulting graph has treewidth at
    most `k`;
  - `delEdge`: delete edge `uv`;
  - `flipColor`: toggle vertex `u` in colour `col`;
  - `query`: return a vertex `a < n` satisfying the fixed one-free-variable MSO₂ formula `φ(a)`,
    or `n` if no such vertex exists.
* **Amortized time bound (`dynBoundReal`, `dynAmortizedCost`):**
  `c · 2^{c √ℓ log₂(2 + ℓ)}` with `ℓ = log₂(2(n + 1))` and `c` computable from
  `(k, numColors, φ.encode)`. We also prove `dynBoundReal_le_rpow`,
  formalizing the derivation, in the proof of Lemma 11.4, of `C(c, r) · (n + 1)^{1 / (r + 1)}`
  with explicit computable `C`.

## MSO₂ formulas

This file defines its own `MSO2Formula numColors` type (four sorts: vertex, edge, vertex set,
edge set; atomic equality, incidence, membership, and unary vertex colour; boolean connectives and
quantifiers over all four sorts; computable prefix encoding `encode`). `Dyn/WitnessAutomaton.lean`
translates it into the formula type `Mso.Formula` of `MinorDecomp/Mso/Formula.lean`.
-/

@[expose] public section

namespace MinorDecomp.Dyn

open WordRAM

/-! ## Dynamic vertex-colored simple graphs -/

/-- A simple undirected graph on the fixed vertex set `{0, …, n - 1}` with `numColors` unary
vertex-colour predicates (matching `[KPS, Section 4.1]` and Lemma 11.4). -/
structure ColoredGraph (numColors : ℕ) where
  /-- Fixed number of vertices `0, …, n - 1`. -/
  n : ℕ
  /-- Simple undirected edge set (no loops, all endpoints `< n`). -/
  edges : Finset (Sym2 ℕ)
  /-- Every edge is non-diagonal and has both endpoints in `{0, …, n - 1}`. -/
  edges_valid : ∀ e ∈ edges, ¬ e.IsDiag ∧ ∀ v ∈ e, v < n
  /-- Unary vertex-colour predicates `U^G ⊆ {0, …, n - 1}` (not necessarily disjoint). -/
  color : Fin numColors → Finset ℕ
  /-- Every coloured vertex lies in `{0, …, n - 1}`. -/
  color_valid : ∀ c, color c ⊆ Finset.range n

namespace ColoredGraph

variable {numColors : ℕ}

/-- The edgeless, colourless graph on `n` vertices (initial state of Lemma 11.4). -/
def empty (numColors n : ℕ) : ColoredGraph numColors where
  n := n
  edges := ∅
  edges_valid := fun _ h => absurd h (Finset.notMem_empty _)
  color := fun _ => ∅
  color_valid := fun _ => Finset.empty_subset _

/-- The underlying simple adjacency relation on `ℕ`. -/
def adj (G : ColoredGraph numColors) : SimpleGraph ℕ where
  Adj u v := u ≠ v ∧ s(u, v) ∈ G.edges
  symm := ⟨fun _ _ ⟨hne, he⟩ => ⟨hne.symm, Sym2.eq_swap ▸ he⟩⟩
  loopless := ⟨fun _ ⟨h, _⟩ => h rfl⟩

/-- Insert the undirected edge `{u, v}` into `G` (requiring `u, v < G.n` and `u ≠ v`). -/
def addEdge (G : ColoredGraph numColors) {u v : ℕ} (hu : u < G.n) (hv : v < G.n)
    (hne : u ≠ v) : ColoredGraph numColors where
  n := G.n
  edges := insert s(u, v) G.edges
  edges_valid := by
    intro e he
    rcases Finset.mem_insert.mp he with rfl | he'
    · refine ⟨by simpa [Sym2.mk_isDiag_iff] using hne, ?_⟩
      intro x hx
      rw [Sym2.mem_iff] at hx
      rcases hx with rfl | rfl <;> assumption
    · exact G.edges_valid e he'
  color := G.color
  color_valid := G.color_valid

/-- Delete the undirected edge `{u, v}` from `G`. -/
def delEdge (G : ColoredGraph numColors) (u v : ℕ) : ColoredGraph numColors where
  n := G.n
  edges := G.edges.erase s(u, v)
  edges_valid := fun e he => G.edges_valid e (Finset.mem_of_mem_erase he)
  color := G.color
  color_valid := G.color_valid

/-- Flip the membership of vertex `u < G.n` in colour `c` (`[KPS, Theorem 4.4]`). -/
def flipColor (G : ColoredGraph numColors) {u : ℕ} (hu : u < G.n) (c : Fin numColors) :
    ColoredGraph numColors where
  n := G.n
  edges := G.edges
  edges_valid := G.edges_valid
  color := fun c' =>
    if c' = c then
      if u ∈ G.color c then (G.color c).erase u else insert u (G.color c)
    else G.color c'
  color_valid := by
    intro c'
    split_ifs with h1 h2
    · exact (Finset.erase_subset u _).trans (G.color_valid c)
    · exact Finset.insert_subset (Finset.mem_range.mpr hu) (G.color_valid c)
    · exact G.color_valid c'

/-- The promise `tw(G) ≤ k` in terms of `MinorDecomp.TreeDecomp`: some `MinorDecomp.Graph`
realizing `G`'s vertex count and adjacency admits a tree decomposition of width at most `k`. -/
def HasTreewidthAtMost (G : ColoredGraph numColors) (k : ℕ) : Prop :=
  ∃ (G₀ : Graph) (D : TreeDecomp),
    G₀.n = G.n ∧ G₀.adj = G.adj ∧ D.IsTreeDecomposition G₀ ∧ D.WidthAtMost k

/-- `HasTreewidthAtMost` agrees with the statement's treewidth on any valid `MinorDecomp.Graph`
with the same vertex count and adjacency. -/
theorem hasTreewidthAtMost_iff_of_graph {G : ColoredGraph numColors} {G₀ : Graph}
    (hvalid : G₀.IsValid) (hn : G₀.n = G.n) (hadj : G₀.adj = G.adj) (k : ℕ) :
    G.HasTreewidthAtMost k ↔ ∃ D : TreeDecomp, D.IsTreeDecomposition G₀ ∧ D.WidthAtMost k := by
  constructor
  · rintro ⟨G₁, D, hn₁, hadj₁, hD, hw⟩
    refine ⟨D, ?_, hw⟩
    refine ⟨hD.1, hD.2.1, hD.2.2.1, ?_, ?_, ?_, ?_, ?_⟩
    · intro h0; exact hD.2.2.2.1 (by omega)
    · intro t v hv; have := hD.2.2.2.2.1 t v hv; omega
    · intro v hv; exact hD.2.2.2.2.2.1 v (by omega)
    · intro e he
      by_cases heq : e.1 = e.2
      · obtain ⟨t, ht⟩ := hD.2.2.2.2.2.1 e.1 (by have := (hvalid e he).1; omega)
        exact ⟨t, ht, heq ▸ ht⟩
      · have h0adj : G₀.adj.Adj e.1 e.2 := ⟨heq, e, he, Or.inl ⟨rfl, rfl⟩⟩
        have h1adj : G₁.adj.Adj e.1 e.2 := by rw [hadj₁, ← hadj]; exact h0adj
        rcases h1adj with ⟨_, e', he', ⟨h1, h2⟩ | ⟨h1, h2⟩⟩
        · obtain ⟨t, ht1, ht2⟩ := hD.2.2.2.2.2.2.1 e' he'
          exact ⟨t, h1 ▸ ht1, h2 ▸ ht2⟩
        · obtain ⟨t, ht1, ht2⟩ := hD.2.2.2.2.2.2.1 e' he'
          exact ⟨t, h2 ▸ ht2, h1 ▸ ht1⟩
    · intro v hv; exact hD.2.2.2.2.2.2.2 v (by omega)
  · rintro ⟨D, hD, hw⟩
    exact ⟨G₀, D, hn, hadj, hD, hw⟩

/-- `HasTreewidthAtMost` is equivalent to `¬ G₀.TreewidthGt k` for any realizing valid graph `G₀`. -/
theorem hasTreewidthAtMost_iff_not_treewidthGt {G : ColoredGraph numColors} {G₀ : Graph}
    (hvalid : G₀.IsValid) (hn : G₀.n = G.n) (hadj : G₀.adj = G.adj) (k : ℕ) :
    G.HasTreewidthAtMost k ↔ ¬ G₀.TreewidthGt k := by
  rw [hasTreewidthAtMost_iff_of_graph hvalid hn hadj,
    Graph.treewidthGt_iff_not_exists_widthAtMost, not_not]

end ColoredGraph

/-! ## MSO₂ formulas over vertex-colored simple graphs

This section provides the formula syntax, semantics, and computable AST encoding used by the
interface.
-/

/-- An MSO₂ formula over `numColors`-vertex-colored simple graphs, with variables of four sorts
(indexed by `ℕ`): single vertex (`v`), single edge (`e`), vertex subset (`vs`), edge subset (`es`). -/
inductive MSO2Formula (numColors : ℕ) : Type
  | bot : MSO2Formula numColors
  | vEq (x y : ℕ) : MSO2Formula numColors
  | eEq (e₁ e₂ : ℕ) : MSO2Formula numColors
  | inc (x e : ℕ) : MSO2Formula numColors
  | vMem (x X : ℕ) : MSO2Formula numColors
  | eMem (e Y : ℕ) : MSO2Formula numColors
  | col (c : Fin numColors) (x : ℕ) : MSO2Formula numColors
  | neg (φ : MSO2Formula numColors) : MSO2Formula numColors
  | and (φ₁ φ₂ : MSO2Formula numColors) : MSO2Formula numColors
  | existsV (x : ℕ) (φ : MSO2Formula numColors) : MSO2Formula numColors
  | existsE (e : ℕ) (φ : MSO2Formula numColors) : MSO2Formula numColors
  | existsVS (X : ℕ) (φ : MSO2Formula numColors) : MSO2Formula numColors
  | existsES (Y : ℕ) (φ : MSO2Formula numColors) : MSO2Formula numColors
  deriving DecidableEq

namespace MSO2Formula

variable {numColors : ℕ}

/-- A variable assignment in a `ColoredGraph`. -/
structure Env where
  vEnv : ℕ → ℕ
  eEnv : ℕ → Sym2 ℕ
  vsEnv : ℕ → Finset ℕ
  esEnv : ℕ → Finset (Sym2 ℕ)

/-- Satisfaction `G, env ⊨ φ` in a `ColoredGraph numColors`. Quantifiers range over vertices
`< G.n`, edges `∈ G.edges`, vertex subsets `⊆ Finset.range G.n`, and edge subsets `⊆ G.edges`. -/
def Sat (G : ColoredGraph numColors) : Env → MSO2Formula numColors → Prop
  | _, .bot => False
  | env, .vEq x y => env.vEnv x = env.vEnv y
  | env, .eEq e₁ e₂ => env.eEnv e₁ = env.eEnv e₂
  | env, .inc x e => env.vEnv x ∈ env.eEnv e
  | env, .vMem x X => env.vEnv x ∈ env.vsEnv X
  | env, .eMem e Y => env.eEnv e ∈ env.esEnv Y
  | env, .col c x => env.vEnv x ∈ G.color c
  | env, .neg φ => ¬ Sat G env φ
  | env, .and φ₁ φ₂ => Sat G env φ₁ ∧ Sat G env φ₂
  | env, .existsV x φ => ∃ v < G.n, Sat G { env with vEnv := Function.update env.vEnv x v } φ
  | env, .existsE e φ => ∃ ed ∈ G.edges, Sat G { env with eEnv := Function.update env.eEnv e ed } φ
  | env, .existsVS X φ =>
      ∃ S : Finset ℕ, S ⊆ Finset.range G.n ∧
        Sat G { env with vsEnv := Function.update env.vsEnv X S } φ
  | env, .existsES Y φ =>
      ∃ E : Finset (Sym2 ℕ), E ⊆ G.edges ∧
        Sat G { env with esEnv := Function.update env.esEnv Y E } φ

/-- Free variables of each of the four sorts `(v, e, vs, es)`. -/
def freeVars : MSO2Formula numColors → Finset ℕ × Finset ℕ × Finset ℕ × Finset ℕ
  | .bot => (∅, ∅, ∅, ∅)
  | .vEq x y => ({x, y}, ∅, ∅, ∅)
  | .eEq e₁ e₂ => (∅, {e₁, e₂}, ∅, ∅)
  | .inc x e => ({x}, {e}, ∅, ∅)
  | .vMem x X => ({x}, ∅, {X}, ∅)
  | .eMem e Y => (∅, {e}, ∅, {Y})
  | .col _ x => ({x}, ∅, ∅, ∅)
  | .neg φ => freeVars φ
  | .and φ₁ φ₂ =>
      let f₁ := freeVars φ₁
      let f₂ := freeVars φ₂
      (f₁.1 ∪ f₂.1, f₁.2.1 ∪ f₂.2.1, f₁.2.2.1 ∪ f₂.2.2.1, f₁.2.2.2 ∪ f₂.2.2.2)
  | .existsV x φ => let f := freeVars φ; (f.1.erase x, f.2.1, f.2.2.1, f.2.2.2)
  | .existsE e φ => let f := freeVars φ; (f.1, f.2.1.erase e, f.2.2.1, f.2.2.2)
  | .existsVS X φ => let f := freeVars φ; (f.1, f.2.1, f.2.2.1.erase X, f.2.2.2)
  | .existsES Y φ => let f := freeVars φ; (f.1, f.2.1, f.2.2.1, f.2.2.2.erase Y)

/-- A formula has at most one free variable, namely vertex variable `0` (`φ(x)` in
`[KPS, Theorem 4.4]` and Lemma 11.4). -/
def IsOneFreeVertex (φ : MSO2Formula numColors) : Prop :=
  let f := φ.freeVars
  f.1 ⊆ {0} ∧ f.2.1 = ∅ ∧ f.2.2.1 = ∅ ∧ f.2.2.2 = ∅

/-- Evaluate a one-free-vertex formula `φ(x)` at vertex `a` in `G`. -/
def HoldsOne (G : ColoredGraph numColors) (φ : MSO2Formula numColors) (a : ℕ) : Prop :=
  φ.Sat G ⟨fun _ => a, fun _ => s(0, 0), fun _ => ∅, fun _ => ∅⟩

/-- Prefix encoding of an `MSO2Formula` as a list of natural numbers (for `Computable` parameter
constants). -/
def encode : MSO2Formula numColors → List ℕ
  | .bot => [0]
  | .vEq x y => [1, x, y]
  | .eEq e₁ e₂ => [2, e₁, e₂]
  | .inc x e => [3, x, e]
  | .vMem x X => [4, x, X]
  | .eMem e Y => [5, e, Y]
  | .col c x => [6, c.1, x]
  | .neg φ => 7 :: encode φ
  | .and φ₁ φ₂ => 8 :: (encode φ₁ ++ encode φ₂)
  | .existsV x φ => 9 :: x :: encode φ
  | .existsE e φ => 10 :: e :: encode φ
  | .existsVS X φ => 11 :: X :: encode φ
  | .existsES Y φ => 12 :: Y :: encode φ

end MSO2Formula

/-! ## Amortized time bound (`c · 2^{c √ℓ log₂(2 + ℓ)}`) -/

/-- `ℓ = log₂(2(n + 1))` (for `n` sites, so `ℓ ≥ 1` for all `n : ℕ`; paper). -/
noncomputable def dynLog (n : ℕ) : ℝ :=
  Real.logb 2 (2 * ((n : ℝ) + 1))

/-- The paper's amortized update bound `c · 2^{c √ℓ log₂(2 + ℓ)}` (Lemma 11.4). -/
noncomputable def dynBoundReal (c n : ℕ) : ℝ :=
  let ℓ := dynLog n
  (c : ℝ) * (2 : ℝ) ^ ((c : ℝ) * Real.sqrt ℓ * Real.logb 2 (2 + ℓ))

/-- Natural-number ceiling of `dynBoundReal c n`, used as `DataStructure.cost`. -/
noncomputable def dynAmortizedCost (c n : ℕ) : ℕ :=
  Nat.ceil (dynBoundReal c n)

lemma one_le_dynLog (n : ℕ) : (1 : ℝ) ≤ dynLog n := by
  unfold dynLog
  have h2 : (2 : ℝ) ≤ 2 * ((n : ℝ) + 1) := by
    have : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
    linarith
  have hlog : Real.logb 2 2 ≤ Real.logb 2 (2 * ((n : ℝ) + 1)) :=
    Real.logb_le_logb_of_le (by norm_num) (by norm_num) h2
  rw [Real.logb_self_eq_one (by norm_num)] at hlog
  exact hlog

/-- Elementary inequality from Lemma 11.4: `log₂(2 + ℓ) ≤ 5 · ℓ^{1/4}` for `ℓ ≥ 1`. -/
lemma logb_two_add_le_five_rpow {ℓ : ℝ} (hℓ : 1 ≤ ℓ) :
    Real.logb 2 (2 + ℓ) ≤ 5 * ℓ ^ ((1 : ℝ) / 4) := by
  have hℓpos : 0 < ℓ := by linarith
  set t : ℝ := ℓ ^ ((1 : ℝ) / 4) with ht_def
  have ht1 : 1 ≤ t := Real.one_le_rpow hℓ (by norm_num)
  have htpos : 0 < t := by linarith
  have ht4 : t ^ (4 : ℕ) = ℓ := by
    rw [ht_def, ← Real.rpow_natCast, ← Real.rpow_mul hℓpos.le]
    norm_num
  -- Show `2 + ℓ ≤ 2 ^ (5 * t)` via `exp(3t) ≤ 2^(5t)` (since `e^3 < 27 < 32 = 2^5`).
  have hlog2 : (3 : ℝ) ≤ 5 * Real.log 2 := by
    have he3 : Real.exp 3 ≤ 32 := by
      have he1 : Real.exp 1 ≤ 3 := by linarith [Real.exp_one_lt_d9]
      have : Real.exp 3 = (Real.exp 1) ^ 3 := by
        rw [← Real.exp_nat_mul]; norm_num
      rw [this]
      calc (Real.exp 1) ^ 3 ≤ (3 : ℝ) ^ 3 := pow_le_pow_left₀ (Real.exp_pos 1).le he1 3
        _ ≤ 32 := by norm_num
    have hlog := Real.log_le_log (Real.exp_pos 3) he3
    rw [Real.log_exp] at hlog
    have h32 : Real.log (32 : ℝ) = 5 * Real.log 2 := by
      have : (32 : ℝ) = (2 : ℝ) ^ (5 : ℕ) := by norm_num
      rw [this, Real.log_pow]; norm_num
    linarith
  have h3t : 3 * t ≤ 5 * t * Real.log 2 := by nlinarith
  have hexp_le : Real.exp (3 * t) ≤ (2 : ℝ) ^ (5 * t) := by
    rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
    exact Real.exp_le_exp.mpr (by linarith)
  have hpoly_le : 2 + t ^ 4 ≤ Real.exp (3 * t) := by
    have hsum := Real.sum_le_exp_of_nonneg (show (0 : ℝ) ≤ 3 * t by linarith) 5
    simp [Finset.sum_range_succ, Nat.factorial] at hsum
    have ht2 : 1 ≤ t ^ 2 := by nlinarith
    have ht3 : t ^ 2 ≤ t ^ 3 := by nlinarith
    have ht4' : t ^ 3 ≤ t ^ 4 := by nlinarith
    nlinarith
  have hmain : 2 + ℓ ≤ (2 : ℝ) ^ (5 * t) := by
    rw [← ht4]; exact le_trans hpoly_le hexp_le
  have hlog_le := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) (by linarith) hmain
  rw [Real.logb_rpow (by norm_num) (by norm_num)] at hlog_le
  exact hlog_le

/-- Explicit computable constant `C(c, r)` turning `dynBoundReal c n` into
`C(c, r) · (n + 1)^{1 / (r + 1)}` (Lemma 11.4). -/
def dynAlmostLinearConst (c r : ℕ) : ℕ :=
  2 * c * 2 ^ (5 * c * (10 * c * (r + 1)) ^ 3)

theorem dynAlmostLinearConst_computable : Computable₂ dynAlmostLinearConst := by
  unfold dynAlmostLinearConst
  have hpow : Primrec₂ ((· ^ ·) : ℕ → ℕ → ℕ) := Primrec₂.unpaired'.1 Nat.Primrec.pow
  have hp : Primrec (fun p : ℕ × ℕ => 2 * p.1 * 2 ^ (5 * p.1 * (10 * p.1 * (p.2 + 1)) ^ 3)) := by
    have h1 : Primrec (fun p : ℕ × ℕ => p.1) := Primrec.fst
    have h2 : Primrec (fun p : ℕ × ℕ => p.2) := Primrec.snd
    have hadd1 : Primrec (fun p : ℕ × ℕ => p.2 + 1) :=
      Primrec.nat_add.comp h2 (Primrec.const 1)
    have h10c : Primrec (fun p : ℕ × ℕ => 10 * p.1) :=
      Primrec.nat_mul.comp (Primrec.const 10) h1
    have hbase : Primrec (fun p : ℕ × ℕ => 10 * p.1 * (p.2 + 1)) :=
      Primrec.nat_mul.comp h10c hadd1
    have hcube : Primrec (fun p : ℕ × ℕ => (10 * p.1 * (p.2 + 1)) ^ 3) :=
      hpow.comp hbase (Primrec.const 3)
    have h5c : Primrec (fun p : ℕ × ℕ => 5 * p.1) :=
      Primrec.nat_mul.comp (Primrec.const 5) h1
    have hexp : Primrec (fun p : ℕ × ℕ => 5 * p.1 * (10 * p.1 * (p.2 + 1)) ^ 3) :=
      Primrec.nat_mul.comp h5c hcube
    have h2pow : Primrec (fun p : ℕ × ℕ => 2 ^ (5 * p.1 * (10 * p.1 * (p.2 + 1)) ^ 3)) :=
      hpow.comp (Primrec.const 2) hexp
    have h2c : Primrec (fun p : ℕ × ℕ => 2 * p.1) :=
      Primrec.nat_mul.comp (Primrec.const 2) h1
    exact Primrec.nat_mul.comp h2c h2pow
  exact hp.to_comp

/-- Lemma 11.4: for every `c` and `r` (giving exponent `ε = 1 / (r + 1)`),
`dynBoundReal c n ≤ dynAlmostLinearConst c r · (n + 1)^{1 / (r + 1)}`. -/
theorem dynBoundReal_le_rpow (c r n : ℕ) :
    dynBoundReal c n ≤
      (dynAlmostLinearConst c r : ℝ) * ((n : ℝ) + 1) ^ (1 / ((r : ℝ) + 1)) := by
  unfold dynBoundReal
  set ℓ : ℝ := dynLog n with hℓ_def
  have hℓ1 : 1 ≤ ℓ := one_le_dynLog n
  have hℓpos : 0 < ℓ := by linarith
  have hεpos : (0 : ℝ) < 1 / ((r : ℝ) + 1) := by positivity
  have hn1 : (1 : ℝ) ≤ (n : ℝ) + 1 := by
    have : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
    linarith
  have hrpow_ge1 : (1 : ℝ) ≤ ((n : ℝ) + 1) ^ (1 / ((r : ℝ) + 1)) :=
    Real.one_le_rpow hn1 hεpos.le
  -- Bound the exponent `c * √ℓ * log₂(2 + ℓ) ≤ 5 * c * ℓ^{3/4}`.
  have hexp_bound : (c : ℝ) * Real.sqrt ℓ * Real.logb 2 (2 + ℓ) ≤
      5 * (c : ℝ) * ℓ ^ ((3 : ℝ) / 4) := by
    have hlog := logb_two_add_le_five_rpow hℓ1
    have hsqrt : Real.sqrt ℓ = ℓ ^ ((1 : ℝ) / 2) := Real.sqrt_eq_rpow ℓ
    have h34 : ℓ ^ ((1 : ℝ) / 2) * ℓ ^ ((1 : ℝ) / 4) = ℓ ^ ((3 : ℝ) / 4) := by
      rw [← Real.rpow_add hℓpos]; norm_num
    have hc0 : (0 : ℝ) ≤ (c : ℝ) * Real.sqrt ℓ := by positivity
    calc (c : ℝ) * Real.sqrt ℓ * Real.logb 2 (2 + ℓ)
        ≤ (c : ℝ) * Real.sqrt ℓ * (5 * ℓ ^ ((1 : ℝ) / 4)) :=
          mul_le_mul_of_nonneg_left hlog hc0
      _ = 5 * (c : ℝ) * (ℓ ^ ((1 : ℝ) / 2) * ℓ ^ ((1 : ℝ) / 4)) := by rw [hsqrt]; ring
      _ = 5 * (c : ℝ) * ℓ ^ ((3 : ℝ) / 4) := by rw [h34]
  set T : ℝ := 10 * (c : ℝ) * ((r : ℝ) + 1) with hT_def
  by_cases hbig : T ≤ ℓ ^ ((1 : ℝ) / 4)
  · -- Large regime `ℓ^{1/4} ≥ 10 c (r + 1)`: `5 c ℓ^{3/4} ≤ (1 / (2(r+1))) * ℓ`.
    have hexp_le_eps : (c : ℝ) * Real.sqrt ℓ * Real.logb 2 (2 + ℓ) ≤
        (1 / ((r : ℝ) + 1)) * ℓ := by
      have h14_34 : ℓ ^ ((3 : ℝ) / 4) * ℓ ^ ((1 : ℝ) / 4) = ℓ := by
        rw [← Real.rpow_add hℓpos]; norm_num
      have hrpos : (0 : ℝ) < (r : ℝ) + 1 := by positivity
      have hmul : 5 * (c : ℝ) * ℓ ^ ((3 : ℝ) / 4) ≤ (1 / ((r : ℝ) + 1)) * ℓ := by
        have hstep : 5 * (c : ℝ) * ((r : ℝ) + 1) ≤ ℓ ^ ((1 : ℝ) / 4) := by
          have : 0 ≤ (c : ℝ) * ((r : ℝ) + 1) := by positivity
          linarith
        have h34_nn : 0 ≤ ℓ ^ ((3 : ℝ) / 4) := Real.rpow_nonneg hℓpos.le _
        have hmul' := mul_le_mul_of_nonneg_left hstep h34_nn
        have hprod : 5 * (c : ℝ) * ℓ ^ ((3 : ℝ) / 4) * ((r : ℝ) + 1) ≤
            ℓ ^ ((3 : ℝ) / 4) * ℓ ^ ((1 : ℝ) / 4) := by linarith
        calc 5 * (c : ℝ) * ℓ ^ ((3 : ℝ) / 4)
            = (5 * (c : ℝ) * ℓ ^ ((3 : ℝ) / 4) * ((r : ℝ) + 1)) / ((r : ℝ) + 1) := by
              field_simp
          _ ≤ (ℓ ^ ((3 : ℝ) / 4) * ℓ ^ ((1 : ℝ) / 4)) / ((r : ℝ) + 1) :=
              div_le_div_of_nonneg_right hprod hrpos.le
          _ = (1 / ((r : ℝ) + 1)) * ℓ := by rw [h14_34]; ring
      exact le_trans hexp_bound hmul
    have hpow_le : (2 : ℝ) ^ ((c : ℝ) * Real.sqrt ℓ * Real.logb 2 (2 + ℓ)) ≤
        2 * ((n : ℝ) + 1) ^ (1 / ((r : ℝ) + 1)) := by
      calc (2 : ℝ) ^ ((c : ℝ) * Real.sqrt ℓ * Real.logb 2 (2 + ℓ))
          ≤ (2 : ℝ) ^ ((1 / ((r : ℝ) + 1)) * ℓ) :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp_le_eps
        _ = ((2 : ℝ) ^ ℓ) ^ (1 / ((r : ℝ) + 1)) := by
            rw [mul_comm, Real.rpow_mul (by norm_num)]
        _ = (2 * ((n : ℝ) + 1)) ^ (1 / ((r : ℝ) + 1)) := by
            rw [hℓ_def, dynLog, Real.rpow_logb (by norm_num) (by norm_num) (by positivity)]
        _ = (2 : ℝ) ^ (1 / ((r : ℝ) + 1)) * ((n : ℝ) + 1) ^ (1 / ((r : ℝ) + 1)) :=
            Real.mul_rpow (by norm_num) (by positivity)
        _ ≤ 2 * ((n : ℝ) + 1) ^ (1 / ((r : ℝ) + 1)) := by
            have h2le : (2 : ℝ) ^ (1 / ((r : ℝ) + 1)) ≤ 2 := by
              have hle1 : 1 / ((r : ℝ) + 1) ≤ 1 := by
                rw [div_le_one (by positivity)]
                linarith [Nat.cast_nonneg (α := ℝ) r]
              calc (2 : ℝ) ^ (1 / ((r : ℝ) + 1))
                  ≤ (2 : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) hle1
                _ = 2 := Real.rpow_one 2
            exact mul_le_mul_of_nonneg_right h2le (by positivity)
    have hconst_ge : (2 * c : ℝ) ≤ (dynAlmostLinearConst c r : ℝ) := by
      unfold dynAlmostLinearConst
      push_cast
      have h2pow : (1 : ℝ) ≤ (2 : ℝ) ^ (5 * c * (10 * c * (r + 1)) ^ 3) := by
        exact_mod_cast Nat.one_le_two_pow
      nlinarith [Nat.cast_nonneg (α := ℝ) c]
    calc (c : ℝ) * (2 : ℝ) ^ ((c : ℝ) * Real.sqrt ℓ * Real.logb 2 (2 + ℓ))
        ≤ (c : ℝ) * (2 * ((n : ℝ) + 1) ^ (1 / ((r : ℝ) + 1))) :=
          mul_le_mul_of_nonneg_left hpow_le (Nat.cast_nonneg c)
      _ = (2 * (c : ℝ)) * ((n : ℝ) + 1) ^ (1 / ((r : ℝ) + 1)) := by ring
      _ ≤ (dynAlmostLinearConst c r : ℝ) * ((n : ℝ) + 1) ^ (1 / ((r : ℝ) + 1)) := by
          exact mul_le_mul_of_nonneg_right (by simpa using hconst_ge) (by positivity)
  · -- Small regime `ℓ^{1/4} < 10 c (r + 1)`: `5 c ℓ^{3/4} ≤ 5 c (10 c (r + 1))^3`.
    push Not at hbig
    have h34_le : ℓ ^ ((3 : ℝ) / 4) ≤ T ^ (3 : ℕ) := by
      have h14_nn : 0 ≤ ℓ ^ ((1 : ℝ) / 4) := Real.rpow_nonneg hℓpos.le _
      have heq : ℓ ^ ((3 : ℝ) / 4) = (ℓ ^ ((1 : ℝ) / 4)) ^ (3 : ℕ) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hℓpos.le]; norm_num
      rw [heq]
      exact pow_le_pow_left₀ h14_nn hbig.le 3
    have hexp_le_M : (c : ℝ) * Real.sqrt ℓ * Real.logb 2 (2 + ℓ) ≤
        ((5 * c * (10 * c * (r + 1)) ^ 3 : ℕ) : ℝ) := by
      have hTcast : T ^ (3 : ℕ) = (((10 * c * (r + 1)) ^ 3 : ℕ) : ℝ) := by
        rw [hT_def]; push_cast; ring
      have hle : 5 * (c : ℝ) * ℓ ^ ((3 : ℝ) / 4) ≤ 5 * (c : ℝ) * T ^ (3 : ℕ) :=
        mul_le_mul_of_nonneg_left h34_le (by positivity)
      refine le_trans hexp_bound (le_trans hle ?_)
      rw [hTcast]; push_cast; linarith
    have hpow_le : (2 : ℝ) ^ ((c : ℝ) * Real.sqrt ℓ * Real.logb 2 (2 + ℓ)) ≤
        ((2 ^ (5 * c * (10 * c * (r + 1)) ^ 3) : ℕ) : ℝ) := by
      calc (2 : ℝ) ^ ((c : ℝ) * Real.sqrt ℓ * Real.logb 2 (2 + ℓ))
          ≤ (2 : ℝ) ^ ((5 * c * (10 * c * (r + 1)) ^ 3 : ℕ) : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp_le_M
        _ = ((2 ^ (5 * c * (10 * c * (r + 1)) ^ 3) : ℕ) : ℝ) := by
            rw [Real.rpow_natCast]; push_cast; rfl
    have hc_le : (c : ℝ) * ((2 ^ (5 * c * (10 * c * (r + 1)) ^ 3) : ℕ) : ℝ) ≤
        (dynAlmostLinearConst c r : ℝ) := by
      unfold dynAlmostLinearConst
      push_cast
      have : (0 : ℝ) ≤ (c : ℝ) * (2 : ℝ) ^ (5 * c * (10 * c * (r + 1)) ^ 3) := by positivity
      linarith
    calc (c : ℝ) * (2 : ℝ) ^ ((c : ℝ) * Real.sqrt ℓ * Real.logb 2 (2 + ℓ))
        ≤ (c : ℝ) * ((2 ^ (5 * c * (10 * c * (r + 1)) ^ 3) : ℕ) : ℝ) :=
          mul_le_mul_of_nonneg_left hpow_le (Nat.cast_nonneg c)
      _ ≤ (dynAlmostLinearConst c r : ℝ) := hc_le
      _ ≤ (dynAlmostLinearConst c r : ℝ) * ((n : ℝ) + 1) ^ (1 / ((r : ℝ) + 1)) :=
          le_mul_of_one_le_right (Nat.cast_nonneg _) hrpow_ge1


end MinorDecomp.Dyn
