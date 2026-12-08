module

public import MinorDecomp.Dyn.Interface
public import MinorDecomp.Drivers.Contracts
import MinorDecomp.Wram.FastArithHook

/-!
# Layer-2 module contract of the dynamic bounded-treewidth MSO₂ structure

This file states the uniform, one-program Layer-2 module contract `DynMSO2Contract` for the
promise-setting dynamic bounded-treewidth MSO₂ data structure (`[Dyn2023, Lemma 3.9]` paired with
`[KPS, Theorem 4.4 and Appendix B]`, used by Lemma 11.4 and Theorem 9.1).

The contract has the uniform shape of `MinorDecomp/Drivers/Contracts.lean` that Theorem 9.1's
`FindRimContract` requires:

* **One deterministic `Module String`** with distinct procedure names for all treewidth bounds `k`,
  colour counts `numColors`, and one-free-vertex MSO₂ formulas `φ` (passed at run time via
  `φ.encode` in memory).
* **Bounded-heap ownership (`Assn.free`) with amortized almost-linear space and time.** Initialization
  takes a single contiguous free block of size `dynTotalSpace c₀ n maxOps` (linear in `n` plus
  `maxOps` amortized steps, hence `AlmostLinear` whenever `maxOps = O(N)`) and encapsulates its
  footprint, remaining workspace, and amortized potential inside `Rep b s remOps` (`Assn.NoDebt`).
  Operations never read or write outside this owned block, so caller frames are preserved by the
  separation-logic frame rule.
* **Capped-evaluation threshold tester (`dynFitsSpec`).** Tests `θ (k, numColors, code) ≤ N` in
  polynomial space `dynFitsSpace dFits k numColors code.length N` and `AlmostLinear` time `T_f`,
  guaranteeing `c₀ * (N + 1) ≤ (N + 2) ^ e` and `dynAmortizedCost c₀ N ≤ (N + 2) ^ e` once
  `θ (k, numColors, code) ≤ N`.

The first section also proves `dynAmortizedCost_le_rpow` and `dynTotalSpace_almostLinear`.
-/

@[expose] public section

open WordRAM WordRAM.Sep

namespace MinorDecomp.Dyn

/-! ## Total workspace budget and almost-linear bound -/

/-- Total contiguous heap workspace supplied at initialization for a dynamic `n`-vertex graph
undergoing at most `maxOps` operations (each edit or query consumes at most
`dynAmortizedCost c₀ n + c₀ + 1` amortized space). -/
noncomputable def dynTotalSpace (c₀ n maxOps : ℕ) : ℕ :=
  c₀ * (n + 1) + maxOps * (dynAmortizedCost c₀ n + c₀ + 1)

/-- Space budget of the capped-evaluation threshold tester for the dynamic MSO₂ structure:
polynomial in `k + numColors + codeLen + N + 2` with fixed exponent `dFits + 1`. -/
def dynFitsSpace (dFits k numColors codeLen N : ℕ) : ℕ :=
  (k + numColors + codeLen + N + 2) ^ (dFits + 1)

/-- `dynAmortizedCost c N` is bounded by `(dynAlmostLinearConst c r + 1) * (N + 2)^{1/(r+1)}`. -/
theorem dynAmortizedCost_le_rpow (c r N : ℕ) :
    (dynAmortizedCost c N : ℝ) ≤
      ((dynAlmostLinearConst c r + 1 : ℕ) : ℝ) * ((N : ℝ) + 2) ^ (1 / ((r : ℝ) + 1)) := by
  have hbound := dynBoundReal_le_rpow c r N
  have h1 : (1 : ℝ) ≤ (N : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) N]
  have h12 : (N : ℝ) + 1 ≤ (N : ℝ) + 2 := by linarith
  have hexp : (0 : ℝ) ≤ 1 / ((r : ℝ) + 1) := by positivity
  have hrpow_mono : ((N : ℝ) + 1) ^ (1 / ((r : ℝ) + 1)) ≤ ((N : ℝ) + 2) ^ (1 / ((r : ℝ) + 1)) :=
    Real.rpow_le_rpow (by linarith) h12 hexp
  have hrpow_ge1 : (1 : ℝ) ≤ ((N : ℝ) + 2) ^ (1 / ((r : ℝ) + 1)) :=
    Real.one_le_rpow (by linarith) hexp
  have hceil : (dynAmortizedCost c N : ℝ) ≤ dynBoundReal c N + 1 := by
    unfold dynAmortizedCost
    have hnn : (0 : ℝ) ≤ dynBoundReal c N := by unfold dynBoundReal; positivity
    exact le_of_lt (Nat.ceil_lt_add_one hnn)
  have hstep : dynBoundReal c N ≤
      (dynAlmostLinearConst c r : ℝ) * ((N : ℝ) + 2) ^ (1 / ((r : ℝ) + 1)) :=
    le_trans hbound (mul_le_mul_of_nonneg_left hrpow_mono (Nat.cast_nonneg _))
  push_cast
  nlinarith

/-- Any linear-number-of-ops workspace `dynTotalSpace (c p) (a * N + b) (m * N + d)` is
`AlmostLinear` in `N` whenever `c : α → ℕ` is computable. -/
theorem dynTotalSpace_almostLinear {α : Type*} [Primcodable α] {c : α → ℕ} (hc : Computable c)
    (a b m d : ℕ) :
    AlmostLinear (fun p N => dynTotalSpace (c p) (a * N + b) (m * N + d)) := by
  have hscale : ∀ N, a * N + b + 2 ≤ (a + b + 1) * (N + 2) := fun N => by
    have : a * N ≤ a * (N + 2) := Nat.mul_le_mul_left a (by omega)
    nlinarith
  let M : ℕ := a + b + 1
  let K : α → ℕ → ℕ := fun p r =>
    (m + d + 1) * ((dynAlmostLinearConst (c p) r + 1) * M + c p + 1) + c p * M
  have hK : Computable₂ K := by
    have hc1 : Computable (fun q : α × ℕ => c q.1) := hc.comp Computable.fst
    have hdal : Computable (fun q : α × ℕ => dynAlmostLinearConst (c q.1) q.2) :=
      dynAlmostLinearConst_computable.comp hc1 Computable.snd
    have h1 := Primrec.nat_add.to_comp.comp hdal (Computable.const 1)
    have h2 := Primrec.nat_mul.to_comp.comp h1 (Computable.const M)
    have h3 := Primrec.nat_add.to_comp.comp (Primrec.nat_add.to_comp.comp h2 hc1) (Computable.const 1)
    have h4 := Primrec.nat_mul.to_comp.comp (Computable.const (m + d + 1)) h3
    have h5 := Primrec.nat_mul.to_comp.comp hc1 (Computable.const M)
    exact Primrec.nat_add.to_comp.comp h4 h5
  refine ⟨K, hK, fun p N r => ?_⟩
  have hcost := dynAmortizedCost_le_rpow (c p) r (a * N + b)
  have hexp_pos : (0 : ℝ) ≤ 1 / ((r : ℝ) + 1) := by positivity
  have hexp_le1 : 1 / ((r : ℝ) + 1) ≤ 1 := by
    rw [div_le_one (by positivity)]; linarith [Nat.cast_nonneg (α := ℝ) r]
  have hM1 : (1 : ℝ) ≤ (M : ℝ) := by simp only [M]; push_cast; linarith
  have hbase : ((a * N + b : ℕ) : ℝ) + 2 ≤ (M : ℝ) * ((N : ℝ) + 2) := by
    exact_mod_cast hscale N
  have hN2_ge1 : (1 : ℝ) ≤ (N : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) N]
  have hrpow_N : (1 : ℝ) ≤ ((N : ℝ) + 2) ^ (1 / ((r : ℝ) + 1)) := Real.one_le_rpow hN2_ge1 hexp_pos
  have hM_rpow : (M : ℝ) ^ (1 / ((r : ℝ) + 1)) ≤ (M : ℝ) := by
    calc (M : ℝ) ^ (1 / ((r : ℝ) + 1))
        ≤ (M : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hM1 hexp_le1
      _ = (M : ℝ) := Real.rpow_one _
  have hpow_le : (((a * N + b : ℕ) : ℝ) + 2) ^ (1 / ((r : ℝ) + 1)) ≤
      (M : ℝ) * ((N : ℝ) + 2) ^ (1 / ((r : ℝ) + 1)) := by
    calc (((a * N + b : ℕ) : ℝ) + 2) ^ (1 / ((r : ℝ) + 1))
        ≤ ((M : ℝ) * ((N : ℝ) + 2)) ^ (1 / ((r : ℝ) + 1)) :=
          Real.rpow_le_rpow (by positivity) hbase hexp_pos
      _ = (M : ℝ) ^ (1 / ((r : ℝ) + 1)) * ((N : ℝ) + 2) ^ (1 / ((r : ℝ) + 1)) :=
          Real.mul_rpow (by positivity) (by positivity)
      _ ≤ (M : ℝ) * ((N : ℝ) + 2) ^ (1 / ((r : ℝ) + 1)) :=
          mul_le_mul_of_nonneg_right hM_rpow (by positivity)
  have hcost' : (dynAmortizedCost (c p) (a * N + b) : ℝ) ≤
      (((dynAlmostLinearConst (c p) r + 1 : ℕ) : ℝ) * (M : ℝ)) *
        ((N : ℝ) + 2) ^ (1 / ((r : ℝ) + 1)) := by
    calc (dynAmortizedCost (c p) (a * N + b) : ℝ)
        ≤ ((dynAlmostLinearConst (c p) r + 1 : ℕ) : ℝ) *
            (((a * N + b : ℕ) : ℝ) + 2) ^ (1 / ((r : ℝ) + 1)) := hcost
      _ ≤ ((dynAlmostLinearConst (c p) r + 1 : ℕ) : ℝ) *
            ((M : ℝ) * ((N : ℝ) + 2) ^ (1 / ((r : ℝ) + 1))) :=
          mul_le_mul_of_nonneg_left hpow_le (Nat.cast_nonneg _)
      _ = (((dynAlmostLinearConst (c p) r + 1 : ℕ) : ℝ) * (M : ℝ)) *
            ((N : ℝ) + 2) ^ (1 / ((r : ℝ) + 1)) := by ring
  have hrpow_split : ((N : ℝ) + 2) ^ (1 + 1 / ((r : ℝ) + 1)) =
      ((N : ℝ) + 2) * ((N : ℝ) + 2) ^ (1 / ((r : ℝ) + 1)) := by
    rw [Real.rpow_add (by linarith), Real.rpow_one]
  have hops : ((m * N + d : ℕ) : ℝ) ≤ ((m + d + 1 : ℕ) : ℝ) * ((N : ℝ) + 2) := by
    have : m * N + d ≤ (m + d + 1) * (N + 2) := by nlinarith
    exact_mod_cast this
  have hinit : ((a * N + b + 1 : ℕ) : ℝ) ≤ (M : ℝ) * ((N : ℝ) + 2) := by
    have : a * N + b + 1 ≤ M * (N + 2) := by have := hscale N; dsimp only [M]; omega
    exact_mod_cast this
  rw [hrpow_split]
  unfold dynTotalSpace
  simp only [K]
  push_cast
  have hterm1 : (c p : ℝ) * (((a : ℝ) * (N : ℝ) + (b : ℝ)) + 1) ≤
      ((c p : ℝ) * (M : ℝ)) * (((N : ℝ) + 2) * ((N : ℝ) + 2) ^ (1 / ((r : ℝ) + 1))) := by
    have h1' : (c p : ℝ) * (((a : ℝ) * (N : ℝ) + (b : ℝ)) + 1) ≤
        (c p : ℝ) * ((M : ℝ) * ((N : ℝ) + 2)) := by
      exact mul_le_mul_of_nonneg_left (by simpa using hinit) (Nat.cast_nonneg _)
    have h2' : (c p : ℝ) * ((M : ℝ) * ((N : ℝ) + 2)) ≤
        (c p : ℝ) * ((M : ℝ) * ((N : ℝ) + 2)) * ((N : ℝ) + 2) ^ (1 / ((r : ℝ) + 1)) :=
      le_mul_of_one_le_right (by positivity) hrpow_N
    linarith
  have hterm2_inner : (dynAmortizedCost (c p) (a * N + b) : ℝ) + (c p : ℝ) + 1 ≤
      ((((dynAlmostLinearConst (c p) r : ℝ) + 1) * (M : ℝ)) + (c p : ℝ) + 1) *
        ((N : ℝ) + 2) ^ (1 / ((r : ℝ) + 1)) := by
    have hc1 : (c p : ℝ) + 1 ≤ ((c p : ℝ) + 1) * ((N : ℝ) + 2) ^ (1 / ((r : ℝ) + 1)) :=
      le_mul_of_one_le_right (by positivity) hrpow_N
    have hcost'' : (dynAmortizedCost (c p) (a * N + b) : ℝ) ≤
        (((dynAlmostLinearConst (c p) r : ℝ) + 1) * (M : ℝ)) *
          ((N : ℝ) + 2) ^ (1 / ((r : ℝ) + 1)) := by
      simpa [Nat.cast_add, Nat.cast_one] using hcost'
    linarith
  have hterm2 : (((m : ℝ) * (N : ℝ) + (d : ℝ)) *
      ((dynAmortizedCost (c p) (a * N + b) : ℝ) + (c p : ℝ) + 1)) ≤
      (((m : ℝ) + (d : ℝ) + 1) * ((((dynAlmostLinearConst (c p) r : ℝ) + 1) * (M : ℝ)) +
        (c p : ℝ) + 1)) * (((N : ℝ) + 2) * ((N : ℝ) + 2) ^ (1 / ((r : ℝ) + 1))) := by
    have hmul := mul_le_mul (by simpa using hops) hterm2_inner (by positivity) (by positivity)
    linarith
  linarith

/-! ## Layer-2 operation specifications -/

/-- Named argument bundle for `addEdge`. -/
structure DynAddArg (numColors : ℕ) where
  hp : ℕ
  cap : ℕ
  handle : ℕ
  state : ColoredGraph numColors
  remOps : ℕ
  u : ℕ
  v : ℕ
  hu : u < state.n
  hv : v < state.n
  hne : u ≠ v

/-- Named argument bundle for `delEdge`. -/
structure DynDelArg (numColors : ℕ) where
  hp : ℕ
  cap : ℕ
  handle : ℕ
  state : ColoredGraph numColors
  remOps : ℕ
  u : ℕ
  v : ℕ

/-- Named argument bundle for `flipColor`. -/
structure DynFlipArg (numColors : ℕ) where
  hp : ℕ
  cap : ℕ
  handle : ℕ
  state : ColoredGraph numColors
  remOps : ℕ
  u : ℕ
  hu : u < state.n
  col : Fin numColors

/-- Named argument bundle for `query`. -/
structure DynQueryArg (numColors : ℕ) where
  hp : ℕ
  cap : ℕ
  handle : ℕ
  state : ColoredGraph numColors
  remOps : ℕ

/-- Initialization specification: given `[n, maxOps, k, numColors, phiAddr, φ.encode.length, hp]`,
owns `Assn.list phiAddr φ.encode`, `Assn.free hp (1 + dynTotalSpace c₀ n maxOps + r)`, and
`c₀ * (n + 1)` credits; writes the handle `b` at `hp`, initializes
`Rep (hp + 1) (v - (hp + 1)) b (ColoredGraph.empty numColors n) maxOps`, leaves `Assn.free v r`
intact, and returns the bump-allocator end pointer `v ≤ hp + 1 + dynTotalSpace c₀ n maxOps`. -/
noncomputable def dynInitSpec (w k numColors : ℕ) (φ : MSO2Formula numColors) (c₀ : ℕ)
    (Rep : ℕ → ℕ → ℕ → ColoredGraph numColors → ℕ → Assn) : Spec (ℕ × ℕ × ℕ) where
  pre := fun (n, maxOps, r) args => ⨆ (phiAddr : ℕ) (hp : ℕ),
    ⌜args = [n, maxOps, k, numColors, phiAddr, φ.encode.length, hp] ∧
      phiAddr + φ.encode.length < 2 ^ w ∧
      hp + (1 + dynTotalSpace c₀ n maxOps) + r < 2 ^ w⌝ *
    Assn.list phiAddr φ.encode *
    Assn.free hp (1 + dynTotalSpace c₀ n maxOps + r) *
    $ ((c₀ * (n + 1) : ℕ) : ℤ)
  post := fun (n, maxOps, r) args v => ⨆ (phiAddr : ℕ) (hp : ℕ) (b : ℕ),
    ⌜args = [n, maxOps, k, numColors, phiAddr, φ.encode.length, hp] ∧
      hp + 1 ≤ v ∧ v ≤ hp + 1 + dynTotalSpace c₀ n maxOps⌝ *
    Assn.list phiAddr φ.encode *
    (hp ↦ b) *
    Rep (hp + 1) (v - (hp + 1)) b (ColoredGraph.empty numColors n) maxOps *
    Assn.free v r

/-- Edge insertion specification under the treewidth-`≤ k` promise. -/
noncomputable def dynAddEdgeSpec (k numColors c₀ : ℕ)
    (Rep : ℕ → ℕ → ℕ → ColoredGraph numColors → ℕ → Assn) : Spec (DynAddArg numColors) where
  pre := fun a args =>
    ⌜args = [a.handle, a.u, a.v] ∧
      a.state.HasTreewidthAtMost k ∧
      0 < a.remOps ∧
      s(a.u, a.v) ∉ a.state.edges ∧
      (a.state.addEdge a.hu a.hv a.hne).HasTreewidthAtMost k⌝ *
    Rep a.hp a.cap a.handle a.state a.remOps *
    $ (dynAmortizedCost c₀ a.state.n : ℤ)
  post := fun a args _ =>
    ⌜args = [a.handle, a.u, a.v]⌝ *
    Rep a.hp a.cap a.handle (a.state.addEdge a.hu a.hv a.hne) (a.remOps - 1)

/-- Edge deletion specification. -/
noncomputable def dynDelEdgeSpec (k numColors c₀ : ℕ)
    (Rep : ℕ → ℕ → ℕ → ColoredGraph numColors → ℕ → Assn) : Spec (DynDelArg numColors) where
  pre := fun a args =>
    ⌜args = [a.handle, a.u, a.v] ∧
      a.state.HasTreewidthAtMost k ∧
      0 < a.remOps ∧
      a.u < a.state.n ∧ a.v < a.state.n ∧
      s(a.u, a.v) ∈ a.state.edges⌝ *
    Rep a.hp a.cap a.handle a.state a.remOps *
    $ (dynAmortizedCost c₀ a.state.n : ℤ)
  post := fun a args _ =>
    ⌜args = [a.handle, a.u, a.v]⌝ *
    Rep a.hp a.cap a.handle (a.state.delEdge a.u a.v) (a.remOps - 1)

/-- Vertex colour flip specification. -/
noncomputable def dynFlipColorSpec (k numColors c₀ : ℕ)
    (Rep : ℕ → ℕ → ℕ → ColoredGraph numColors → ℕ → Assn) : Spec (DynFlipArg numColors) where
  pre := fun a args =>
    ⌜args = [a.handle, a.u, a.col.1] ∧
      a.state.HasTreewidthAtMost k ∧
      0 < a.remOps⌝ *
    Rep a.hp a.cap a.handle a.state a.remOps *
    $ (dynAmortizedCost c₀ a.state.n : ℤ)
  post := fun a args _ =>
    ⌜args = [a.handle, a.u, a.col.1]⌝ *
    Rep a.hp a.cap a.handle (a.state.flipColor a.hu a.col) (a.remOps - 1)

/-- One-free-vertex MSO₂ query specification: returns a vertex `v < s.n` satisfying `φ(v)`, or
`s.n` if no such vertex exists. -/
noncomputable def dynQuerySpec (k numColors : ℕ) (φ : MSO2Formula numColors) (c₀ : ℕ)
    (Rep : ℕ → ℕ → ℕ → ColoredGraph numColors → ℕ → Assn) : Spec (DynQueryArg numColors) where
  pre := fun a args =>
    ⌜args = [a.handle] ∧
      a.state.HasTreewidthAtMost k ∧
      0 < a.remOps⌝ *
    Rep a.hp a.cap a.handle a.state a.remOps *
    $ (c₀ : ℤ)
  post := fun a args v =>
    ⌜args = [a.handle] ∧
      v ≤ a.state.n ∧
      (v < a.state.n → φ.HoldsOne a.state v) ∧
      (v = a.state.n → ∀ x < a.state.n, ¬ φ.HoldsOne a.state x)⌝ *
    Rep a.hp a.cap a.handle a.state (a.remOps - 1)

/-- Capped-evaluation threshold tester specification for the dynamic MSO₂ module:
tests `θ (k, numColors, code) ≤ N` in space `dynFitsSpace dFits k numColors code.length N`
and `AlmostLinear` time `T_f (k, numColors, code) N`. -/
def dynFitsSpec (w : ℕ) (θ : ℕ × ℕ × List ℕ → ℕ) (dFits : ℕ)
    (T_f : ℕ × ℕ × List ℕ → ℕ → ℕ) : Spec (ℕ × ℕ × List ℕ × ℕ × ℕ) where
  pre := fun (k, numColors, code, N, r) args => ⨆ (phiAddr : ℕ) (h : ℕ),
    let budget := dynFitsSpace dFits k numColors code.length N
    ⌜args = [k, numColors, phiAddr, code.length, N, h] ∧
      phiAddr + code.length < 2 ^ w ∧
      h + budget + r < 2 ^ w⌝ *
    Assn.list phiAddr code * Assn.free h (budget + r) * $ (T_f (k, numColors, code) N : ℤ)
  post := fun (k, numColors, code, N, r) args v => ⨆ (phiAddr : ℕ) (h : ℕ),
    ⌜args = [k, numColors, phiAddr, code.length, N, h] ∧
      h + 1 ≤ v ∧ v ≤ h + dynFitsSpace dFits k numColors code.length N⌝ *
    Assn.list phiAddr code *
    (h ↦ (if θ (k, numColors, code) ≤ N then 1 else 0)) *
    Assn.block (h + 1) (v - (h + 1)) *
    Assn.free v r

/-- **Layer-2 module contract of the dynamic bounded-treewidth MSO₂ structure**
(`[Dyn2023, Lemma 3.9]` paired with `[KPS, Theorem 4.4 and Appendix B]`, for Lemma 11.4 and Theorem
9.1).

There are one deterministic `Module String` `m` (independent of `k`, `numColors`, and `φ`),
computable parameter constant `c` and threshold `θ`, fixed exponents `e dFits dT`, and an
`AlmostLinear` tester time bound `T_f` such that:
* for all `k`, `numColors`, `code`, and `N`, the tester time satisfies
  `T_f (k, numColors, code) N ≤ dynFitsSpace dT k numColors code.length N`;
* whenever `θ (k, numColors, code) ≤ N`, both `c₀ * (N + 1) ≤ (N + 2) ^ e` and
  `dynAmortizedCost c₀ N ≤ (N + 2) ^ e` (where `c₀ = c (k, numColors, code)`);
* in every program placing `m` and at every word size `w`, for every `(k, numColors, φ)` with
  `φ.IsOneFreeVertex`, there is a debt-free representation `Rep` implementing `init`, `addEdge`,
  `delEdge`, `flipColor`, and `query` within the bounded workspace `dynTotalSpace`, and
  `fitsEntry` meets `dynFitsSpec w θ dFits T_f`. -/
def DynMSO2Contract : Prop :=
  ∃ (c θ : ℕ × ℕ × List ℕ → ℕ) (e dFits dT : ℕ) (T_f : ℕ × ℕ × List ℕ → ℕ → ℕ),
    Computable c ∧ Computable θ ∧ AlmostLinear T_f ∧
    (∀ k numColors code N, T_f (k, numColors, code) N ≤ dynFitsSpace dT k numColors code.length N) ∧
    (∀ k numColors code N, θ (k, numColors, code) ≤ N →
      let c₀ := c (k, numColors, code)
      c₀ * (N + 1) ≤ (N + 2) ^ e ∧ dynAmortizedCost c₀ N ≤ (N + 2) ^ e) ∧
    ∃ (m : Module String) (initEntry addEntry delEntry flipEntry queryEntry fitsEntry : String),
      m.NoRand ∧ m.names.Nodup ∧
      initEntry ∈ m.names ∧ addEntry ∈ m.names ∧ delEntry ∈ m.names ∧
      flipEntry ∈ m.names ∧ queryEntry ∈ m.names ∧ fitsEntry ∈ m.names ∧
      ∀ (w : ℕ) (p : Program) (idx : String → ℕ), m.Placed p idx →
        (∀ (k numColors : ℕ) (φ : MSO2Formula numColors), φ.IsOneFreeVertex →
          let c₀ := c (k, numColors, φ.encode)
          ∃ Rep : ℕ → ℕ → ℕ → ColoredGraph numColors → ℕ → Assn,
            (∀ hp cap b s rem, Assn.NoDebt (Rep hp cap b s rem)) ∧
            (∀ hp cap b s rem, Rep hp cap b s rem ≤ Assn.block hp cap * Assn.gc) ∧
            Meets w p (idx initEntry) (dynInitSpec w k numColors φ c₀ Rep) ∧
            Meets w p (idx addEntry) (dynAddEdgeSpec k numColors c₀ Rep) ∧
            Meets w p (idx delEntry) (dynDelEdgeSpec k numColors c₀ Rep) ∧
            Meets w p (idx flipEntry) (dynFlipColorSpec k numColors c₀ Rep) ∧
            Meets w p (idx queryEntry) (dynQuerySpec k numColors φ c₀ Rep)) ∧
        Meets w p (idx fitsEntry) (dynFitsSpec w θ dFits T_f)


end MinorDecomp.Dyn
