module

public import MinorDecomp.Wall.FlatTransAlgoInnerGraph
public import MinorDecomp.Wall.FlatTransAlgoGraphIsoOn
import MinorDecomp.Wram.FastArithHook

/-!
# Column sets under native vertex renumbering

In GSW Lemma 7.1 the forest terminals are the inner column vertices.
The induced-subgraph program returns the original vertex number of every
new vertex. Filtering those numbers by column membership gives exactly the
same column in the finite inner graph.
-/

namespace MinorDecomp.Wall

@[expose] public section

/-- A column vertex set in the renumbered induced graph. -/
noncomputable def flatNativeColumnVerts (G : Graph) (marks : List ℕ) (K : Set ℕ) :
    Finset ℕ := by
  classical
  exact (Finset.range (Wram.inducedGraph G marks).n).filter
    (fun i => (Wram.inducedOrigV G marks).getD i 0 ∈ K)

/-- A column vertex set in the finite region graph. -/
noncomputable def flatFiniteColumnVerts (G : Graph) (U K : Set ℕ) :
    Finset {v : Fin G.n // v.1 ∈ U} := by
  classical
  exact Finset.univ.filter (fun v => v.1.1 ∈ K)

/-- The native column has only represented vertices. -/
theorem flatNativeColumnVerts_bounded (G : Graph) (marks : List ℕ) (K : Set ℕ)
    {i : ℕ} (hi : i ∈ flatNativeColumnVerts G marks K) :
    i < (Wram.inducedGraph G marks).n := by
  classical
  exact Finset.mem_range.mp (Finset.mem_filter.mp hi).1

/-- Transporting the native column gives exactly the finite inner column. -/
theorem flatNativeColumnVerts_image {G : Graph} (hG : G.IsValid)
    (marks : List ℕ) (U K : Set ℕ)
    (hmarks : ∀ v, v < G.n → (marks.getD v 0 ≠ 0 ↔ v ∈ U))
    (d : {v : Fin G.n // v.1 ∈ U}) :
    (flatNativeColumnVerts G marks K).image
        (flatGraphIsoOnMap (flatNativeInducedGraphIso hG marks U hmarks) d) =
      flatFiniteColumnVerts G U K := by
  classical
  let e := flatNativeInducedGraphIso hG marks U hmarks
  ext y
  constructor
  · intro hy
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hy
    have hb := flatNativeColumnVerts_bounded G marks K hi
    have hk := (Finset.mem_filter.mp hi).2
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ _, ?_⟩
    rw [flatGraphIsoOnMap_eq e d hb]
    exact hk
  · intro hy
    have hk := (Finset.mem_filter.mp hy).2
    let x := e.symm y
    have hxy : e x = y := e.apply_symm_apply y
    have hval : (Wram.inducedOrigV G marks).getD x.1 0 = y.1.1 :=
      congrArg (fun z => z.1.1) hxy
    refine Finset.mem_image.mpr ⟨x.1, ?_, ?_⟩
    · apply Finset.mem_filter.mpr
      exact ⟨Finset.mem_range.mpr x.2, hval.symm ▸ hk⟩
    · exact (flatGraphIsoOnMap_eq e d x.2).trans hxy

end

end MinorDecomp.Wall
