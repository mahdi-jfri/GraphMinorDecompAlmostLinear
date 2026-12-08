module

public import MinorDecomp.Wall.FlatTransAlgoNoJumpPacking
public import MinorDecomp.Wall.FlatTransAlgoInnerColumnMap
public import MinorDecomp.Wall.FlatTransAlgoInnerColumns
public import MinorDecomp.Wall.FlatTransAlgoNativePaths
import MinorDecomp.Wram.FastArithHook

/-!
# The negative-linkage hypothesis for the native forest pass

In GSW Lemma 7.1 the RAM pass runs in the standard induced-subgraph
program's output. Its column sets are the original inner columns read through
the original-vertex array. Transporting a hypothetical large linkage to the
finite inner graph contradicts the mesh argument. The proof covers every
surviving column subsequence, as needed in the two-pass jump elimination.
-/

namespace MinorDecomp.Wall

public section

/-- The native forest pass cannot contain a family linkage of order `p³`.
Its representation conditions identify the region mask and column vertex
sets with the cylinder input of GSW Lemma 7.1. -/
theorem OrthTransData.flatNative_no_family_linkage
    {S : Society} (hS : S.IsValid) {R : Rendition} {T : TracedMap S R}
    {hR : R.IsRendition S} (hCyl : R.IsCylindrical)
    {arcChoice : Fin R.cells.length → Bool}
    {s : ℕ} {hs : 0 < s} {C : Fin s → Cycle} {hN : T.IsNest hR C}
    {P : Transaction} {X Y : List ℕ} {w : ℕ}
    (D : OrthTransData T hR arcChoice hs hN P X Y w)
    {p : ℕ} (hp : 5 ≤ p) (hps : p < s)
    (hnoKp : ¬ (completeGraph p).HasMinor S.graph) (marks : List ℕ) :
    let r0 : Fin s := ⟨0, hs⟩
    let U := (T.closedInnerSubgraph arcChoice
      (T.fullTrace hR (hN.grounded r0) (hN.avoids_center r0)) (C r0)).verts
    ∀ (_hmarks : ∀ v, v < S.graph.n → (marks.getD v 0 ≠ 0 ↔ v ∈ U)),
    let H := Wram.inducedGraph S.graph marks
    ∀ (𝒢 : Fin w → FinSubgraph H.adj),
      (∀ i, (𝒢 i).verts = flatNativeColumnVerts S.graph marks (D.innerHVerts i)) →
      ∀ {w_sub : ℕ} (f : Fin w_sub → Fin w), StrictMono f →
      ∀ (hw_sub : 2 ≤ w_sub),
      ¬ ∃ ℛ : Finset (List ℕ),
        IsFamilyLinkage H.adj (flatConsecutiveFamily hw_sub (fun k => 𝒢 (f k))) ℛ ∧
          ℛ.card = p ^ 3 := by
  classical
  intro r0 U hmarks H 𝒢 hverts w_sub f hf hw_sub
  let e := flatNativeInducedGraphIso hS.1 marks U hmarks
  obtain ⟨v, hv⟩ := D.flatInnerColumnVerts_nonempty ⟨0, D.hw_pos⟩
  obtain ⟨hvbound, hvcol⟩ := (D.mem_flatInnerColumnVerts _ v).mp hv
  let d : {v : Fin S.graph.n // v.1 ∈ U} :=
    ⟨⟨v, hvbound⟩, ft_innerHVerts_sub_CI0 D _ v hvcol⟩
  let cols : Fin w → FinSubgraph (flatFiniteInducedGraph S.graph U) := fun i => {
    verts := flatFiniteColumnVerts S.graph U (D.innerHVerts i)
    adj := ⊥
    le := bot_le
    mem_of_adj := fun h => False.elim h }
  have hcols : ∀ i u, u ∈ (cols i).verts ↔ u.1.1 ∈ D.innerHVerts i := by
    intro i u
    simp only [cols, flatFiniteColumnVerts, Finset.mem_filter, Finset.mem_univ, true_and]
  have hdisj : ∀ i j : Fin w, i ≠ j → Disjoint (cols i).verts (cols j).verts := by
    intro i j hne
    apply Finset.disjoint_left.mpr
    intro x hx hy
    exact (ft_innerHVerts_disj_col D i j hne x.1.1 ((hcols i x).mp hx)).2
      ((hcols j x).mp hy)
  have hno := D.flatInner_no_family_linkage hCyl hp hps hnoKp
    cols hcols hdisj f hf hw_sub
  have himage : ∀ i,
      ((𝒢 i).verts).image (flatGraphIsoOnMap e d) = (cols i).verts := by
    intro i
    rw [hverts i]
    exact flatNativeColumnVerts_image hS.1 marks U (D.innerHVerts i) hmarks d
  have hfamily := flatConsecutiveFamily_image hw_sub (fun k => 𝒢 (f k))
    (fun k => cols (f k)) (flatGraphIsoOnMap e d) (fun k => himage (f k))
  have hbound : ∀ A ∈ flatConsecutiveFamily hw_sub (fun k => 𝒢 (f k)),
      ∀ x ∈ A, x < H.n := by
    intro A hA x hx
    obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hA
    rcases Finset.mem_union.mp hx with hx | hx
    · rw [hverts] at hx
      exact flatNativeColumnVerts_bounded S.graph marks _ hx
    · rw [hverts] at hx
      exact flatNativeColumnVerts_bounded S.graph marks _ hx
  apply flatNoFamilyLinkage_native_iso (Wram.inducedGraph_isValid hS.1 marks) e d hbound
  rw [hfamily]
  exact hno

end

end MinorDecomp.Wall
