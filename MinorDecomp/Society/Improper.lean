module

public import MinorDecomp.Statement.Society
import MinorDecomp.Wram.FastArithHook

/-!
# Improper transactions (allowing internal visits to `Ω`)

In `MinorDecomp/Statement/Society.lean`, `Transaction.IsTransaction` requires paths to be *proper*:
internal vertices must avoid `S.sites`. By contrast, Robertson and Seymour's *Graph Minors IX*
(`GraphMinor.GM09.Society.IsOmegaPath`) defines an `Ω`-path by its ends only, allowing internal
vertices in `Ω`. Likewise, the proof of Lemma 12.1 (`CrookedPaths`) certifies on
a negative outcome that `(G, Ω)` has no *improper* crooked transaction of order `2q - 2`:

> Every eligible original family extends, even with internal society visits, since the added arms
> meet `G` only at their own ends. A negative outcome therefore excludes crooked transactions of
> order `u`, even one whose paths may have internal vertices in `Ω`.

This lightweight module defines `Transaction.IsImproperTransactionIn` and
`Transaction.IsImproperTransaction` without loading the `GraphMinor` package, so both the word-RAM
contracts (`MinorDecomp/Drivers/Contracts.lean`) and the Graph Minors IX bridge
(`MinorDecomp/Bridge/RS9.lean`, `MinorDecomp/Bridge/Society.lean`) can share them.
-/

@[expose] public section

namespace MinorDecomp

namespace Transaction

/-- An improper (`GM09`-style) transaction of the society on `Ω` in the subgraph of `G` with
vertices `V` and edge numbers `E`: the same as `Transaction.IsTransactionIn` except that paths are
allowed to visit vertices of `Ω` internally. This matches `GraphMinor.GM09.Society.IsTransaction`
and the miss certificate proved in Section 12, Lemma 12.1. -/
def IsImproperTransactionIn (G : Graph) (V E : Set ℕ) (Ω : List ℕ) (T : Transaction) : Prop :=
  (∀ P ∈ T.paths, P.IsPathIn G V E) ∧
  (∀ i j : Fin T.paths.length, i ≠ j → ∀ v ∈ T.paths[i].verts, v ∉ T.paths[j].verts) ∧
  ∃ A B, IsSegment Ω A ∧ IsSegment Ω B ∧ Disjoint A B ∧
    ∀ P ∈ T.paths, (P.first ∈ A ∧ P.last ∈ B) ∨ (P.first ∈ B ∧ P.last ∈ A)

/-- `T` is an improper (`GM09`-style) transaction of the society `S`. -/
def IsImproperTransaction (S : Society) (T : Transaction) : Prop :=
  T.IsImproperTransactionIn S.graph {v | v < S.graph.n} {j | j < S.graph.m} S.sites

/-- Every proper transaction is an improper transaction. -/
theorem IsTransactionIn.toImproper {G : Graph} {V E : Set ℕ} {Ω : List ℕ} {T : Transaction}
    (h : T.IsTransactionIn G V E Ω) : T.IsImproperTransactionIn G V E Ω :=
  ⟨fun P hP => (h.1 P hP).1, h.2.1, h.2.2⟩

/-- Every proper transaction of `S` is an improper transaction of `S`. -/
theorem IsTransaction.toImproper {S : Society} {T : Transaction} (h : T.IsTransaction S) :
    T.IsImproperTransaction S :=
  IsTransactionIn.toImproper h

end Transaction

end MinorDecomp
