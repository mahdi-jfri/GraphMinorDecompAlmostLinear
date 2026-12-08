module

public import MinorDecomp.Drivers.Contracts
public import MinorDecomp.Lean.Defs
import MinorDecomp.Lean.Existence
import MinorDecomp.Wram.FastArithHook

/-!
# Module contract for `[Lean]` (Korhonen's linear-time `h`-lean tree decomposition)

This file defines the word-RAM module contract `LeanContract` for Korhonen's linear-time
`h`-lean tree decomposition algorithm (Section 5.1, "A linkage condition on the bags"; T.
Korhonen, *Linear-Time Algorithms for `k`-Edge-Connected Components, `k`-Lean Tree Decompositions,
and More*, STOC 2025 / arXiv:2411.02658v1, Theorem 1.2):

> For a positive integer `h`, Korhonen's main Theorem 1.2 (arXiv:2411.02658v1) constructs a tree
> decomposition in `O_h(|V(G)| + 1) + O(|E(G)| + 1)` time, with a computable factor depending on
> `h` `[Lean]`. Its adhesions have order below `h`, and its bags satisfy the following linkage
> condition.

`leanContract` (`Lean/TubrAlgoLeanContract.lean`) proves `LeanContract`. Lemma 8.2, Lemma 5.3,
Lemma 5.1 and the rows-or-clique step of Lemma 14.1 take `LeanContract` as a parameter.

## Calling convention and word size

Following the universal contract form in `MinorDecomp/Drivers/Contracts.lean`:
* One deterministic `Module String` (`m.NoRand ∧ m.names.Nodup`) serves all `h ≥ 1`, with entry
  `entry ∈ m.names` and threshold tester `fitsEntry ∈ m.names`, linkable into any host program
  via `renameModule`.
* Arguments to `entry` are `[h, a, G.encode.length, hp]`, where `h ≥ 1` is read at run time, `a`
  holds `G.encode` (read-only, the statement's `Graph` layout), and `hp` is a bump-allocator heap
  pointer owning `leanBudget (C h) C' G + r` free cells and `leanBudget (C h) C' G` time credits,
  where `leanBudget (C h) C' G = C h * (G.n + 1) + C' * (G.m + 1)`.
* No parameter-dependent word-size constant appears in the precondition; it requires directly that
  `1 ≤ h`, `G.IsValid`, `a + G.encode.length < 2 ^ w`, and `hp + leanBudget (C h) C' G + r < 2 ^ w`.
* On return `entry` yields a new heap pointer `v ≤ hp + leanBudget (C h) C' G`, preserves
  `Assn.list a G.encode` and `Assn.free v r`, writes a 2-word header `(outPtr, D.encode.length)`
  at `hp, hp + 1`, and writes `D.encode` (the statement's `TreeDecomp` layout) at `outPtr` inside
  `[hp + 2, v)` for an `h`-lean tree decomposition `D` of `G` (`D.IsLean G h`).
* `fitsEntry` meets `thresholdFitsSpec w θ dFits T_f` for a computable threshold `θ : ℕ → ℕ` such
  that `θ h ≤ N → C h * (N + 1) + C' * (N + 1) ≤ (N + 2) ^ d` for a fixed `d : ℕ`.

## Satisfiability

The final section proves that the precondition and postcondition of `leanSpec` are satisfiable
for every `h ≥ 1` (and indeed every valid graph admits an `h`-lean decomposition via
`exists_isLean`, and the empty graph `⟨0, []⟩` admits the explicit single-empty-bag `h`-lean
decomposition `⟨[[]], []⟩` of encoded length `3`).
-/

@[expose] public section

namespace MinorDecomp

open WordRAM WordRAM.Sep

/-! ## Budget and specification of `[Lean]` (Claim 5.A) -/

/-- Time and space budget `cV * (|V(G)| + 1) + cE * (|E(G)| + 1)` of Korhonen's `h`-lean tree
decomposition algorithm (Claim 5.A), where `cV = C h` depends computably on `h`
and `cE = C'` is a constant independent of `h`. -/
def leanBudget (cV cE : ℕ) (G : Graph) : ℕ :=
  cV * (G.n + 1) + cE * (G.m + 1)

/-- Word-RAM specification of Korhonen's `h`-lean tree decomposition algorithm (Claim 5.A) at
machine word size `w` with linear time/space coefficients `(C, C')`. The leanness parameter `h ≥ 1`
is passed at run time.

* **Arguments:** `[h, a, G.encode.length, hp]`, where `h ≥ 1`, `a` holds `G.encode` (preserved
  read-only), and `hp` is the heap pointer.
* **Precondition:** `1 ≤ h`, `G.IsValid`, `a + G.encode.length < 2 ^ w`,
  `hp + leanBudget (C h) C' G + r < 2 ^ w`, owning `Assn.list a G.encode`,
  `Assn.free hp (leanBudget (C h) C' G + r)`, and `leanBudget (C h) C' G` time credits.
* **Postcondition:** returns the new heap pointer `v ≤ hp + leanBudget (C h) C' G`, leaves
  `Assn.list a G.encode` and `Assn.free v r` intact, writes a 2-word header
  `(outPtr, D.encode.length)` at `hp, hp + 1`, and writes `D.encode` at `outPtr` inside
  `[hp + 2, v)` for an `h`-lean tree decomposition `D` of `G` (`D.IsLean G h`). -/
def leanSpec (w : ℕ) (C : ℕ → ℕ) (C' : ℕ) : Spec (ℕ × Graph × ℕ) where
  pre := fun (h, G, r) args => ⨆ (a : ℕ) (hp : ℕ),
    ⌜args = [h, a, G.encode.length, hp] ∧ 1 ≤ h ∧ G.IsValid ∧
      a + G.encode.length < 2 ^ w ∧
      hp + leanBudget (C h) C' G + r < 2 ^ w⌝ *
    Assn.list a G.encode * Assn.free hp (leanBudget (C h) C' G + r) *
    $ (leanBudget (C h) C' G : ℤ)
  post := fun (h, G, r) args v => ⨆ (a : ℕ) (hp : ℕ) (outPtr : ℕ) (D : TreeDecomp),
    ⌜args = [h, a, G.encode.length, hp] ∧
      hp + 2 ≤ outPtr ∧ outPtr + D.encode.length ≤ v ∧
      v ≤ hp + leanBudget (C h) C' G ∧
      D.IsLean G h⌝ *
    Assn.list a G.encode *
    (hp ↦ outPtr) * (hp + 1 ↦ D.encode.length) *
    Assn.block (hp + 2) (outPtr - (hp + 2)) *
    Assn.list outPtr D.encode *
    Assn.block (outPtr + D.encode.length) (v - (outPtr + D.encode.length)) *
    Assn.free v r

/-- **Module contract of `[Lean]`** (Claim 5.A, Section 5; Korhonen,
arXiv:2411.02658v1, Theorem 1.2).

There are one deterministic `Module String` `m` (independent of `h`), a computable vertex-linear
coefficient `C : ℕ → ℕ`, an edge-linear constant `C' : ℕ`, a computable threshold `θ : ℕ → ℕ`,
fixed exponents `d dFits dT : ℕ`, and an `AlmostLinear` tester time bound `T_f : ℕ → ℕ → ℕ` such
that:
* for all `h` and `N`, the tester time satisfies `T_f h N ≤ fitsSpace dT h N`;
* whenever `1 ≤ h` and `θ h ≤ N`, `C h * (N + 1) + C' * (N + 1) ≤ (N + 2) ^ d`;
* `entry` meets `leanSpec w C C'` and `fitsEntry` meets `thresholdFitsSpec w θ dFits T_f` in
  every program placing `m` and at every word size `w`. -/
def LeanContract : Prop :=
  ∃ (C : ℕ → ℕ) (C' : ℕ) (θ : ℕ → ℕ) (d dFits dT : ℕ) (T_f : ℕ → ℕ → ℕ),
    Computable C ∧ Computable θ ∧ AlmostLinear T_f ∧
    (∀ h N, T_f h N ≤ fitsSpace dT h N) ∧
    (∀ h N, 1 ≤ h → θ h ≤ N → C h * (N + 1) + C' * (N + 1) ≤ (N + 2) ^ d) ∧
    ∃ (m : Module String) (entry fitsEntry : String),
      m.NoRand ∧ m.names.Nodup ∧ entry ∈ m.names ∧ fitsEntry ∈ m.names ∧
      ∀ (w : ℕ) (p : Program) (idx : String → ℕ), m.Placed p idx →
        Meets w p (idx entry) (leanSpec w C C') ∧
        Meets w p (idx fitsEntry) (thresholdFitsSpec w θ dFits T_f)

/-! ## Satisfiability of the `LeanContract` hypotheses and outputs -/

/-- The empty graph (no vertices, no edges). -/
def emptyGraph : Graph := ⟨0, []⟩

/-- The trivial single-empty-bag tree decomposition of `emptyGraph`. -/
def emptyTreeDecomp : TreeDecomp := ⟨[[]], []⟩

theorem emptyTreeDecomp_encode_length : emptyTreeDecomp.encode.length = 3 := by
  decide

/-- `emptyTreeDecomp` is an `h`-lean tree decomposition of `emptyGraph` for every `h ≥ 1`. -/
theorem emptyTreeDecomp_isLean {h : ℕ} (_hh : 1 ≤ h) :
    emptyTreeDecomp.IsLean emptyGraph h := by
  have hk : emptyTreeDecomp.k = 1 := rfl
  have htree : emptyTreeDecomp.tree.IsTree := by
    refine ⟨{ preconnected := fun u v => ?_, nonempty := ⟨⟨0, by omega⟩⟩ }, fun u p hp => ?_⟩
    · have : u = v := Fin.ext (by omega)
      subst this; exact SimpleGraph.Reachable.refl _
    · cases p with
      | nil => exact hp.ne_nil rfl
      | cons hadj _ =>
        rcases hadj with ⟨_, e, he, _⟩
        simp [emptyTreeDecomp] at he
  have hTD : emptyTreeDecomp.IsTreeDecomposition emptyGraph := by
    refine ⟨fun _ h => by simp [emptyTreeDecomp] at h,
      List.nodup_nil, htree, fun _ => rfl,
      fun t v hv => by
        have ht : t.1 = 0 := by omega
        simp [emptyTreeDecomp, TreeDecomp.bag, ht] at hv,
      fun v hv => by simp [emptyGraph] at hv,
      fun e he => by simp [emptyGraph] at he,
      fun v hv => by simp [emptyGraph] at hv⟩
  refine ⟨hTD, fun s t hst => by
    rcases hst with ⟨_, e, he, _⟩
    simp [emptyTreeDecomp] at he,
    fun t₁ t₂ X₁ X₂ h₁ _ S _ hlt => ?_⟩
  have ht₁ : t₁.1 = 0 := by omega
  have hX₁ : X₁ = ∅ := by
    rw [Finset.eq_empty_iff_forall_notMem]
    intro v hv
    have := h₁ hv
    simp [emptyTreeDecomp, TreeDecomp.bag, ht₁] at this
  simp [hX₁] at hlt

end MinorDecomp
