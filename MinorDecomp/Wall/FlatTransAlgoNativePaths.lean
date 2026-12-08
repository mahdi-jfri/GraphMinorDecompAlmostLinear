module

public import MinorDecomp.Wall.FlatTransAlgoGraphIsoOn
public import MinorDecomp.Wram.Induced
import MinorDecomp.Wram.FastArithHook

/-!
# Bounding the vertices of a native linkage

A positive-length path in a valid encoded graph has all vertices below the
graph's order: each vertex is incident with an edge of the path. This lets
the induced-graph isomorphism transport every path in a forest linkage.
-/

namespace MinorDecomp.Wall

public section

/-- Every vertex of a simple path with at least two vertices is represented
by the valid native graph. -/
theorem flatSimplePath_native_bounded {G : Graph} (hG : G.IsValid)
    {P : List ℕ} (hP : IsSimplePath G.adj P) (hlen : 2 ≤ P.length) :
    ∀ x ∈ P, x < G.n := by
  have hadj : ∀ {u v}, G.adj.Adj u v → u < G.n ∧ v < G.n := by
    rintro u v ⟨_, e, he, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
    · exact hG e he
    · exact ⟨(hG e he).2, (hG e he).1⟩
  intro x hx
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hx
  by_cases hn : i + 1 < P.length
  · exact (hadj (hP.2.2 i hn)).1
  · have hprev : i - 1 + 1 = i := by wr_omega
    have h := (hadj (hP.2.2 (i - 1) (by wr_omega))).2
    simpa only [hprev] using h

/-- A linkage in the encoded graph is bounded on every path. -/
theorem flatFamilyLinkage_native_bounded {G : Graph} (hG : G.IsValid)
    {𝒜 : Finset (Finset ℕ)} {ℛ : Finset (List ℕ)}
    (hℛ : IsFamilyLinkage G.adj 𝒜 ℛ) :
    ∀ P ∈ ℛ, ∀ x ∈ P, x < G.n := by
  intro P hP
  exact flatSimplePath_native_bounded hG (hℛ.1 P hP).1 (hℛ.1 P hP).2.1

/-- A finite-graph exclusion transfers to the native graph with no extra
hypothesis on the paths returned by its forest pass. -/
theorem flatNoFamilyLinkage_native_iso {W : Type*} [DecidableEq W]
    {G : Graph} (hG : G.IsValid) {H : SimpleGraph W}
    (e : G.adj.induce {v : ℕ | v < G.n} ≃g H) (d : W)
    {𝒜 : Finset (Finset ℕ)} (hA : ∀ X ∈ 𝒜, ∀ x ∈ X, x < G.n)
    {q : ℕ}
    (hno : ¬ ∃ ℛ : Finset (List W),
      IsFamilyLinkage H (𝒜.image (fun X => X.image (flatGraphIsoOnMap e d))) ℛ ∧
        ℛ.card = q) :
    ¬ ∃ ℛ : Finset (List ℕ), IsFamilyLinkage G.adj 𝒜 ℛ ∧ ℛ.card = q := by
  classical
  rintro ⟨ℛ, hℛ, hcard⟩
  obtain ⟨hmap, hsize⟩ := flatFamilyLinkage_iso_on e d hA hℛ
    (flatFamilyLinkage_native_bounded hG hℛ)
  exact hno ⟨ℛ.image (List.map (flatGraphIsoOnMap e d)), hmap, hsize.trans hcard⟩

end

end MinorDecomp.Wall
