module

public import MinorDecomp.Wall.FlatTransAlgoInnerColumnMap
import Mathlib.Data.List.GetD
import MinorDecomp.Wram.FastArithHook

/-!
# Inner-region embeddings after a cut

The second jump-elimination pass deletes the first cut before searching the
surviving columns. Its native graph embeds in the original finite inner graph.
A column that misses the cut is retained in full, so its transported vertex
set is unchanged. This file proves these facts for the standard induced graph.
-/

namespace MinorDecomp.Wall

@[expose] public section

/-- Map represented vertices of a selected subregion to the original region.
A default is used only outside the native vertex range. -/
noncomputable def flatNativeRegionMap (G : Graph) (marks : List ℕ) (U : Set ℕ)
    (hsub : ∀ v, v < G.n → marks.getD v 0 ≠ 0 → v ∈ U)
    (d : {v : Fin G.n // v.1 ∈ U}) (i : ℕ) : {v : Fin G.n // v.1 ∈ U} := by
  classical
  exact if hi : i < (Wram.inducedGraph G marks).n then
    let hb := Wram.subOrigV_getD_lt_and_pred (P := Wram.markPred marks) hi
    ⟨⟨(Wram.inducedOrigV G marks).getD i 0, hb.1⟩,
      hsub _ hb.1 (by simpa only [Wram.inducedOrigV, Wram.markPred, decide_eq_true_eq] using hb.2)⟩
    else d

/-- On represented vertices the map reads the standard original-vertex array. -/
theorem flatNativeRegionMap_val (G : Graph) (marks : List ℕ) (U : Set ℕ)
    (hsub : ∀ v, v < G.n → marks.getD v 0 ≠ 0 → v ∈ U)
    (d : {v : Fin G.n // v.1 ∈ U}) {i : ℕ}
    (hi : i < (Wram.inducedGraph G marks).n) :
    (flatNativeRegionMap G marks U hsub d i).1.1 =
      (Wram.inducedOrigV G marks).getD i 0 := by
  simp only [flatNativeRegionMap, dite_eq_left hi]

/-- Renumbering is injective on the represented native vertices. -/
theorem flatNativeRegionMap_injOn (G : Graph) (marks : List ℕ) (U : Set ℕ)
    (hsub : ∀ v, v < G.n → marks.getD v 0 ≠ 0 → v ∈ U)
    (d : {v : Fin G.n // v.1 ∈ U}) :
    Set.InjOn (flatNativeRegionMap G marks U hsub d)
      {i : ℕ | i < (Wram.inducedGraph G marks).n} := by
  intro i hi j hj heq
  have hv := congrArg (fun z => z.1.1) heq
  rw [flatNativeRegionMap_val G marks U hsub d hi,
    flatNativeRegionMap_val G marks U hsub d hj] at hv
  change (Wram.subOrigV G.n (Wram.markPred marks)).getD i 0 =
    (Wram.subOrigV G.n (Wram.markPred marks)).getD j 0 at hv
  rw [List.getD_eq_getElem _ _ hi, List.getD_eq_getElem _ _ hj] at hv
  exact (Wram.subOrigV_nodup G.n (Wram.markPred marks)).getElem_inj_iff.mp hv

/-- Native edges map to edges of the original region graph. -/
theorem flatNativeRegionMap_adj {G : Graph} (hG : G.IsValid)
    (marks : List ℕ) (U : Set ℕ)
    (hsub : ∀ v, v < G.n → marks.getD v 0 ≠ 0 → v ∈ U)
    (d : {v : Fin G.n // v.1 ∈ U}) {i j : ℕ}
    (hi : i < (Wram.inducedGraph G marks).n)
    (hj : j < (Wram.inducedGraph G marks).n)
    (hadj : (Wram.inducedGraph G marks).adj.Adj i j) :
    (flatFiniteInducedGraph G U).Adj (flatNativeRegionMap G marks U hsub d i)
      (flatNativeRegionMap G marks U hsub d j) := by
  change G.adj.Adj _ _
  rw [flatNativeRegionMap_val G marks U hsub d hi,
    flatNativeRegionMap_val G marks U hsub d hj]
  exact (Wram.inducedGraph_adj_iff hG marks hi hj).mp hadj

/-- A column retained in full has the same finite vertex set after a cut. -/
theorem flatNativeRegionMap_column (G : Graph) (marks : List ℕ) (U K : Set ℕ)
    (hsub : ∀ v, v < G.n → marks.getD v 0 ≠ 0 → v ∈ U)
    (d : {v : Fin G.n // v.1 ∈ U})
    (hkeep : ∀ v, v < G.n → v ∈ K → marks.getD v 0 ≠ 0) :
    (flatNativeColumnVerts G marks K).image (flatNativeRegionMap G marks U hsub d) =
      flatFiniteColumnVerts G U K := by
  classical
  ext y
  constructor
  · intro hy
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hy
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ _, ?_⟩
    rw [flatNativeRegionMap_val G marks U hsub d
      (flatNativeColumnVerts_bounded G marks K hi)]
    exact (Finset.mem_filter.mp hi).2
  · intro hy
    have hk := (Finset.mem_filter.mp hy).2
    have hm : Wram.markPred marks y.1.1 = true := by
      simpa only [Wram.markPred, decide_eq_true_eq] using hkeep _ y.1.2 hk
    let i := Wram.subNewId (Wram.markPred marks) y.1.1
    have hi : i < (Wram.inducedGraph G marks).n := Wram.subNewId_lt y.1.2 hm
    have hval : (Wram.inducedOrigV G marks).getD i 0 = y.1.1 :=
      Wram.subOrigV_getD_subNewId y.1.2 hm
    refine Finset.mem_image.mpr ⟨i, ?_, ?_⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hi, hval.symm ▸ hk⟩
    · apply Subtype.ext
      apply Fin.ext
      exact (flatNativeRegionMap_val G marks U hsub d hi).trans hval

end

end MinorDecomp.Wall
