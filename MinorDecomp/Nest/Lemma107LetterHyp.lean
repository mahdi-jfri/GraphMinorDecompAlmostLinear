module

public import MinorDecomp.Wall.Lemma106
import MinorDecomp.Wram.FastArithHook

/-!
# Lemma 10.6 for one crosscap family, as a statement

Lemma 10.7 (`lem:band-step`) of M. Hajiaghayi and M. JafariRaviz, *Graph Minor
Decomposition in Almost-Linear Time* (version of November 27, 2026) draws a crosscap `AA` from one
path family whose ends come in equal order: path `j` joins radial path `j` to radial path `r + j`.
Its proof calls Lemma 10.6 (`lem:strip-cuts`) on that family. Lemma 10.6 takes monotone families,
"in equal or reverse order". `Wall.lemma_10_6_single` proves it for the reverse order (a planar
family). This file states the equal order, for one family, in the same form, so that Lemma 10.7 for
a crosscap can use it.

* `Wall.IsCrosscapWithSegments`: a transaction whose ends lie on two disjoint boundary intervals `X`
  and `Y` of the society, both read in path order. It is `Wall.IsPlanarWithSegments` with the
  ends on `Y` in path order instead of reverse path order.
* `Wall.IsOrthogonalCrosscapTransaction`: such a transaction whose paths are orthogonal to the
  nest with their middles inside its first cycle, as in `Wall.IsOrthogonalPlanarTransaction`.
* `Wall.Lemma106CrosscapStatement`: the conclusion of `Wall.lemma_10_6_single` for such a family.
  The strip of a family has its two boundary intervals as opposite sides, each read in path order.
  For a crosscap family this reads `Y` against the order of the society, so the disk rendition of
  the strip is on the boundary `X ++ Y.reverse`.
-/

namespace MinorDecomp

namespace Wall

@[expose] public section

/-- A transaction `T` of a society `S` with its ends on two disjoint boundary intervals `X` and `Y`,
read in the same order (a crosscap family): path `i` joins its end `xs[i]` on `X` to
its end `ys[i]` on `Y`, and both `xs` and `ys` follow the order of the society. -/
def IsCrosscapWithSegments (S : Society) (T : Transaction) (X Y : List ℕ) : Prop :=
  T.IsTransaction S ∧
  0 < T.paths.length ∧
  IsSegmentList S.sites X ∧
  IsSegmentList S.sites Y ∧
  Disjoint {v | v ∈ X} {v | v ∈ Y} ∧
  (CyclicSublist (X ++ Y) S.sites ∨ CyclicSublist (X ++ Y) S.sites.reverse) ∧
  ∃ (xs ys : List ℕ) (hxs : xs.length = T.paths.length) (hys : ys.length = T.paths.length),
    (∀ i : Fin T.paths.length,
      (T.paths[i].first = xs[i.1]'(hxs.symm ▸ i.2) ∧ T.paths[i].last = ys[i.1]'(hys.symm ▸ i.2)) ∨
      (T.paths[i].first = ys[i.1]'(hys.symm ▸ i.2) ∧ T.paths[i].last = xs[i.1]'(hxs.symm ▸ i.2))) ∧
    xs.Sublist X ∧ ys.Sublist Y

/-- A crosscap family whose paths are orthogonal to the nest `C`, with their middles strictly
inside its first cycle. -/
def IsOrthogonalCrosscapTransaction {S : Society} {R : Rendition} (T : TracedMap S R)
    (hR : R.IsRendition S) (arcChoice : Fin R.cells.length → Bool)
    {s : ℕ} (hs : 0 < s) {C : Fin s → Cycle} (hN : T.IsNest hR C)
    (P : Transaction) (X Y : List ℕ) : Prop :=
  IsCrosscapWithSegments S P X Y ∧
  ∀ p ∈ P.paths, IsOrthogonalTransactionPath T hR arcChoice hs hN p

/-- **Lemma 10.6 for one crosscap family** (`lem:strip-cuts`), in the form of
`Wall.lemma_10_6_single`, with the same constants `L = lemma106L p` and `a = lemma106A p`.

Take a `K_p`-minor-free society `S` (`p ≥ 5`) with a cylindrical rendition, a nest of `L` cycles,
and a crosscap family `P` of at least `a n` paths (`n ≥ 2`) orthogonal to the nest, with boundary
intervals `X` and `Y`. Take guards: pairwise disjoint proper society paths, disjoint from `P`,
with both ends outside `X` and `Y`. Then there are at most `a` deletions `Z`, none a society vertex,
none on the penultimate cycle or outside it, and `n` original paths `Q` with boundary intervals
`XQ ⊆ X` and `YQ ⊆ Y`, such that in `S - Z` the family `Q` is a crosscap family, its strip is
isolated, its strip has a disk rendition with no vortex on the boundary `XQ ++ YQ.reverse`, and its
strip misses the guards. -/
def Lemma106CrosscapStatement : Prop :=
  ∀ {S : Society} {R : Rendition} (T : TracedMap S R),
    S.IsValid → ∀ (hR : R.IsRendition S), R.IsCylindrical →
    ∀ (arcChoice : Fin R.cells.length → Bool) {p n : ℕ}, 5 ≤ p → 2 ≤ n →
    ∀ {C : Fin (lemma106L p) → Cycle} (hN : T.IsNest hR C) {P : Transaction} {X Y : List ℕ},
    IsOrthogonalCrosscapTransaction T hR arcChoice (by simp [lemma106L]) hN P X Y →
    lemma106A p * n ≤ P.paths.length →
    ¬ (Wall.completeGraph p).HasMinor S.graph →
    ∀ (guards : List Path),
    (∀ g ∈ guards,
      g.IsPathIn S.graph {v | v < S.graph.n} {e | e < S.graph.m} ∧
      g.first ∈ S.sites ∧ g.last ∈ S.sites ∧ ∀ v ∈ g.inner, v ∉ S.sites) →
    (∀ i j : Fin guards.length, i ≠ j → ∀ v ∈ guards[i].verts, v ∉ guards[j].verts) →
    (∀ g ∈ guards, ∀ q ∈ P.paths, Disjoint {v | v ∈ g.verts} {v | v ∈ q.verts}) →
    (∀ g ∈ guards, g.first ∉ X ∧ g.first ∉ Y ∧ g.last ∉ X ∧ g.last ∉ Y) →
    let r_pen : Fin (lemma106L p) := ⟨p + 17, by simp [lemma106L]⟩
    ∃ (Z : Finset ℕ) (Q : Transaction) (XQ YQ : List ℕ),
      Z.card ≤ lemma106A p ∧
      (∀ z ∈ Z, z ∉ S.sites ∧ z ∉ (C r_pen).verts ∧
        z ∉ (T.outerSubgraph arcChoice
          (T.fullTrace hR (hN.grounded r_pen) (hN.avoids_center r_pen))).verts) ∧
      Q.paths.length = n ∧
      (∀ q ∈ Q.paths, ∃ p₀ ∈ P.paths, q.verts = p₀.verts ∨ q.verts = p₀.verts.reverse) ∧
      XQ.Sublist X ∧ YQ.Sublist Y ∧
      IsCrosscapWithSegments (deleteVertsSociety S Z) Q XQ YQ ∧
      IsIsolatedTransaction (deleteVertsSociety S Z) Q XQ YQ ∧
      IsFlatTransaction (deleteVertsSociety S Z) Q XQ YQ.reverse ∧
      (∀ g ∈ guards, ∀ v ∈ g.verts,
        v ∉ (stripSubgraph (deleteVertsSociety S Z) Q XQ YQ).verts)

end

end Wall

end MinorDecomp
