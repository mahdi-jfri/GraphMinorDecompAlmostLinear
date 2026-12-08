module

public import MinorDecomp.Wall.StripCutsCrosscapNoJump
public import MinorDecomp.Wall.StripCutsCrosscapLabels
public import MinorDecomp.Wall.FlatTransAlgoJumpElimMath
import MinorDecomp.Wram.FastArithHook

/-!
# Native Forest-Pass Preconditions and Component Bound for Crosscap Jump Elimination

Thin wrappers delegating all crosscap inner-column, negative-linkage, component-count, and
Pass 1 / Pass 2 precondition theorems to `OrthFullView` in `FlatTransAlgoJumpElimMath.lean`.
-/

namespace MinorDecomp.Wall

open MinorDecomp.Wram

@[expose] public section

/-- The finite vertex set of an inner column of a `CrosscapOrthTransData`. -/
noncomputable def CrosscapOrthTransData.ccStripInnerColumnVerts
    {S : Society} {R : Rendition} {T : TracedMap S R}
    {hR : R.IsRendition S} {arcChoice : Fin R.cells.length → Bool}
    {s : ℕ} {hs : 0 < s} {C : Fin s → Cycle} {hN : T.IsNest hR C}
    {P : Transaction} {X Y : List ℕ} {w : ℕ}
    (D : CrosscapOrthTransData T hR arcChoice hs hN P X Y w) (i : Fin w) : Finset ℕ := by
  classical
  exact (Finset.range S.graph.n).filter (fun v => v ∈ D.innerHVerts i)

end

public section

theorem CrosscapOrthTransData.mem_ccStripInnerColumnVerts
    {S : Society} {R : Rendition} {T : TracedMap S R}
    {hR : R.IsRendition S} {arcChoice : Fin R.cells.length → Bool}
    {s : ℕ} {hs : 0 < s} {C : Fin s → Cycle} {hN : T.IsNest hR C}
    {P : Transaction} {X Y : List ℕ} {w : ℕ}
    (D : CrosscapOrthTransData T hR arcChoice hs hN P X Y w) (i : Fin w) (v : ℕ) :
    v ∈ D.ccStripInnerColumnVerts i ↔ v < S.graph.n ∧ v ∈ D.innerHVerts i :=
  D.toFullView.mem_innerColumnVerts i v

theorem CrosscapOrthTransData.ccStripInnerColumnVerts_disjoint
    {S : Society} {R : Rendition} {T : TracedMap S R}
    {hR : R.IsRendition S} {arcChoice : Fin R.cells.length → Bool}
    {s : ℕ} {hs : 0 < s} {C : Fin s → Cycle} {hN : T.IsNest hR C}
    {P : Transaction} {X Y : List ℕ} {w : ℕ}
    (D : CrosscapOrthTransData T hR arcChoice hs hN P X Y w)
    (i j : Fin w) (hne : i ≠ j) :
    Disjoint (D.ccStripInnerColumnVerts i) (D.ccStripInnerColumnVerts j) :=
  D.toFullView.innerColumnVerts_disjoint i j hne

theorem CrosscapOrthTransData.ccStripInnerColumnVerts_nonempty
    {S : Society} {R : Rendition} {T : TracedMap S R}
    {hR : R.IsRendition S} {arcChoice : Fin R.cells.length → Bool}
    {s : ℕ} {hs : 0 < s} {C : Fin s → Cycle} {hN : T.IsNest hR C}
    {P : Transaction} {X Y : List ℕ} {w : ℕ}
    (D : CrosscapOrthTransData T hR arcChoice hs hN P X Y w) (i : Fin w) :
    (D.ccStripInnerColumnVerts i).Nonempty :=
  D.toFullView.innerColumnVerts_nonempty i

theorem CrosscapOrthTransData.ccStripNative_no_family_linkage
    {S : Society} (hS : S.IsValid) {R : Rendition} {T : TracedMap S R}
    {hR : R.IsRendition S} (hCyl : R.IsCylindrical)
    {arcChoice : Fin R.cells.length → Bool}
    {s : ℕ} {hs : 0 < s} {C : Fin s → Cycle} {hN : T.IsNest hR C}
    {P : Transaction} {X Y : List ℕ} {w : ℕ}
    (D : CrosscapOrthTransData T hR arcChoice hs hN P X Y w)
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
          ℛ.card = p ^ 3 :=
  D.toFullView.native_no_family_linkage hS hCyl hp hps hnoKp marks

theorem CrosscapOrthTransData.ccStripNativeSubregion_no_family_linkage
    {S : Society} (hS : S.IsValid) {R : Rendition} {T : TracedMap S R}
    {hR : R.IsRendition S} (hCyl : R.IsCylindrical)
    {arcChoice : Fin R.cells.length → Bool}
    {s : ℕ} {hs : 0 < s} {C : Fin s → Cycle} {hN : T.IsNest hR C}
    {P : Transaction} {X Y : List ℕ} {w : ℕ}
    (D : CrosscapOrthTransData T hR arcChoice hs hN P X Y w)
    {p : ℕ} (hp : 5 ≤ p) (hps : p < s)
    (hnoKp : ¬ (completeGraph p).HasMinor S.graph) (marks : List ℕ) :
    let r0 : Fin s := ⟨0, hs⟩
    let U := (T.closedInnerSubgraph arcChoice
      (T.fullTrace hR (hN.grounded r0) (hN.avoids_center r0)) (C r0)).verts
    ∀ (_hsub : ∀ v, v < S.graph.n → marks.getD v 0 ≠ 0 → v ∈ U),
    let H := Wram.inducedGraph S.graph marks
    ∀ (𝒢 : Fin w → FinSubgraph H.adj),
      (∀ i, (𝒢 i).verts = flatNativeColumnVerts S.graph marks (D.innerHVerts i)) →
      ∀ {w_sub : ℕ} (f : Fin w_sub → Fin w), StrictMono f →
      (∀ k v, v < S.graph.n → v ∈ D.innerHVerts (f k) → marks.getD v 0 ≠ 0) →
      ∀ (hw_sub : 2 ≤ w_sub),
      ¬ ∃ ℛ : Finset (List ℕ),
        IsFamilyLinkage H.adj (flatConsecutiveFamily hw_sub (fun k => 𝒢 (f k))) ℛ ∧
          ℛ.card = p ^ 3 :=
  D.toFullView.nativeSubregion_no_family_linkage hS hCyl hp hps hnoKp marks

theorem ccStripInnerHVerts_minus_Z_comp_bound
    {S : Society} {R : Rendition} {T : TracedMap S R}
    {hR : R.IsRendition S} {arcChoice : Fin R.cells.length → Bool}
    {s : ℕ} {hs : 0 < s} {C : Fin s → Cycle} {hN : T.IsNest hR C}
    {P : Transaction} {X Y : List ℕ} {w : ℕ}
    (D : CrosscapOrthTransData T hR arcChoice hs hN P X Y w)
    (i : Fin w) (Z : Finset ℕ) (compOf : ℕ → ℕ)
    (hcomp : ∀ u v, u ∈ D.innerHVerts i → v ∈ D.innerHVerts i →
      u ∉ Z → v ∉ Z → S.graph.adj.Adj u v → compOf u = compOf v) :
    ((D.ccStripInnerColumnVerts i \ Z).image compOf).card ≤
      1 + 3 * (D.ccStripInnerColumnVerts i ∩ Z).card :=
  ov_innerHVerts_minus_Z_comp_bound D.toFullView i Z compOf hcomp

theorem ccStripNativeInnerColumns_count_le
    {S : Society} {R : Rendition} {T : TracedMap S R}
    {hR : R.IsRendition S} {arcChoice : Fin R.cells.length → Bool}
    {s : ℕ} {hs : 0 < s} {C : Fin s → Cycle} {hN : T.IsNest hR C}
    {P : Transaction} {X Y : List ℕ} {w : ℕ}
    (D : CrosscapOrthTransData T hR arcChoice hs hN P X Y w)
    (M_CI0 : List ℕ)
    (hM_CI0 : ∀ v < S.graph.n, M_CI0.getD v 0 ≠ 0 ↔
      v ∈ (T.closedInnerSubgraph arcChoice
        (T.fullTrace hR (hN.grounded ⟨0, hs⟩) (hN.avoids_center ⟨0, hs⟩)) (C ⟨0, hs⟩)).verts) :
    w ≤ (inducedGraph S.graph M_CI0).n :=
  ov_flatNativeInnerColumns_count_le D.toFullView M_CI0 hM_CI0

theorem ccStripNativeSubColumns_count_le
    {S : Society} {R : Rendition} {T : TracedMap S R}
    {hR : R.IsRendition S} {arcChoice : Fin R.cells.length → Bool}
    {s : ℕ} {hs : 0 < s} {C : Fin s → Cycle} {hN : T.IsNest hR C}
    {P : Transaction} {X Y : List ℕ} {w : ℕ}
    (D : CrosscapOrthTransData T hR arcChoice hs hN P X Y w)
    (M_sub : List ℕ) {w_sub : ℕ} (f₁ : Fin w_sub → Fin w) (hf₁ : StrictMono f₁)
    (hkeep : ∀ k v, v < S.graph.n → v ∈ D.innerHVerts (f₁ k) → M_sub.getD v 0 ≠ 0) :
    w_sub ≤ (inducedGraph S.graph M_sub).n :=
  ov_flatNativeSubColumns_count_le D.toFullView M_sub f₁ hf₁ hkeep

theorem ccStripPass1_pre
    {S : Society} (hS : S.IsValid) {R : Rendition} {T : TracedMap S R}
    {hR : R.IsRendition S} (hCyl : R.IsCylindrical)
    {arcChoice : Fin R.cells.length → Bool}
    {s : ℕ} {hs : 0 < s} {C : Fin s → Cycle} {hN : T.IsNest hR C}
    {P : Transaction} {X Y : List ℕ} {w : ℕ}
    (D : CrosscapOrthTransData T hR arcChoice hs hN P X Y w)
    {p : ℕ} (hp : 5 ≤ p) (hps : p < s) (hw2 : 2 ≤ w)
    (hnoKp : ¬ (completeGraph p).HasMinor S.graph)
    (M_CI0 labels₁ : List ℕ)
    (hM_CI0 : ∀ v < S.graph.n, M_CI0.getD v 0 ≠ 0 ↔
      v ∈ (T.closedInnerSubgraph arcChoice
        (T.fullTrace hR (hN.grounded ⟨0, hs⟩) (hN.avoids_center ⟨0, hs⟩)) (C ⟨0, hs⟩)).verts)
    (hlab_len : labels₁.length = (inducedGraph S.graph M_CI0).n)
    (hlab_val : ∀ u < (inducedGraph S.graph M_CI0).n,
      labels₁.getD u 0 = D.ccStripInnerColumnLabels.getD ((inducedOrigV S.graph M_CI0).getD u 0) 0) :
    let H₁ := inducedGraph S.graph M_CI0
    let parts₁ : Fin w → Finset ℕ := fun i => flatNativeColumnVerts S.graph M_CI0 (D.innerHVerts i)
    let 𝒜₁ := flatConsecutiveFamily hw2 (fun i : Fin w => flatNativeColSubgraph S.graph M_CI0 (D.innerHVerts i))
    H₁.IsValid ∧ 0 < w ∧ labels₁.length = H₁.n ∧
    (∀ u < H₁.n, labels₁.getD u 0 ≤ w) ∧
    (∀ u < H₁.n, ∀ i : Fin w, u ∈ parts₁ i ↔ labels₁.getD u 0 = i.1 + 1) ∧
    (∀ i j : Fin w, i ≠ j → Disjoint (parts₁ i) (parts₁ j)) ∧
    (∀ X ∈ 𝒜₁, ∃ k : Fin (w - 1), X = parts₁ ⟨k.1, by wr_omega⟩ ∪ parts₁ ⟨k.1 + 1, by wr_omega⟩) ∧
    (∀ u < H₁.n, labels₁.getD u 0 ≠ 0 ↔ u ∈ unionFamily 𝒜₁) ∧
    (¬ ∃ ℛ : Finset (List ℕ), IsFamilyLinkage H₁.adj 𝒜₁ ℛ ∧ ℛ.card = p ^ 3) ∧
    w ≤ H₁.n :=
  ov_flatPass1_pre hS hCyl D.toFullView D.ccStripInnerColumnLabels
    (fun {_} h => D.ccStripInnerColumnLabels_le h) (fun i {_} h => D.ccStripInnerColumnLabels_eq_iff i h)
    hp hps hw2 hnoKp M_CI0 labels₁ hM_CI0 hlab_len hlab_val

theorem ccStripPass2_pre
    {S : Society} (hS : S.IsValid) {R : Rendition} {T : TracedMap S R}
    {hR : R.IsRendition S} (hCyl : R.IsCylindrical)
    {arcChoice : Fin R.cells.length → Bool}
    {s : ℕ} {hs : 0 < s} {C : Fin s → Cycle} {hN : T.IsNest hR C}
    {P : Transaction} {X Y : List ℕ} {w : ℕ}
    (D : CrosscapOrthTransData T hR arcChoice hs hN P X Y w)
    {p : ℕ} (hp : 5 ≤ p) (hps : p < s)
    (hnoKp : ¬ (completeGraph p).HasMinor S.graph)
    (M_2 blocked₁ labels₂ : List ℕ)
    (hM_2_sub : ∀ v < S.graph.n, M_2.getD v 0 ≠ 0 →
      v ∈ (T.closedInnerSubgraph arcChoice
        (T.fullTrace hR (hN.grounded ⟨0, hs⟩) (hN.avoids_center ⟨0, hs⟩)) (C ⟨0, hs⟩)).verts)
    {w_sub : ℕ} (hw_sub : 2 ≤ w_sub) (hw_sub_eq : w_sub = flatSurvCount blocked₁ w)
    (f₁ : Fin w_sub → Fin w) (hf₁_mono : StrictMono f₁)
    (hf₁_map : ∀ (i : Fin w) (k : Fin w_sub),
      (flatSurvColMap w blocked₁).getD i.1 0 = k.1 + 1 ↔ i = f₁ k)
    (hkeep : ∀ k v, v < S.graph.n → v ∈ D.innerHVerts (f₁ k) → M_2.getD v 0 ≠ 0)
    (hlab_len : labels₂.length = (inducedGraph S.graph M_2).n)
    (hlab_val : ∀ u < (inducedGraph S.graph M_2).n,
      labels₂.getD u 0 =
        (flatRemapLabels S.graph.n D.ccStripInnerColumnLabels (flatSurvColMap w blocked₁)).getD
          ((inducedOrigV S.graph M_2).getD u 0) 0) :
    let H₂ := inducedGraph S.graph M_2
    let parts₂ : Fin w_sub → Finset ℕ := fun k => flatNativeColumnVerts S.graph M_2 (D.innerHVerts (f₁ k))
    let 𝒜₂ := flatConsecutiveFamily hw_sub (fun k : Fin w_sub => flatNativeColSubgraph S.graph M_2 (D.innerHVerts (f₁ k)))
    H₂.IsValid ∧ 0 < w_sub ∧ labels₂.length = H₂.n ∧
    (∀ u < H₂.n, labels₂.getD u 0 ≤ w_sub) ∧
    (∀ u < H₂.n, ∀ k : Fin w_sub, u ∈ parts₂ k ↔ labels₂.getD u 0 = k.1 + 1) ∧
    (∀ k₁ k₂ : Fin w_sub, k₁ ≠ k₂ → Disjoint (parts₂ k₁) (parts₂ k₂)) ∧
    (∀ X ∈ 𝒜₂, ∃ k : Fin (w_sub - 1), X = parts₂ ⟨k.1, by wr_omega⟩ ∪ parts₂ ⟨k.1 + 1, by wr_omega⟩) ∧
    (∀ u < H₂.n, labels₂.getD u 0 ≠ 0 ↔ u ∈ unionFamily 𝒜₂) ∧
    (¬ ∃ ℛ : Finset (List ℕ), IsFamilyLinkage H₂.adj 𝒜₂ ℛ ∧ ℛ.card = p ^ 3) ∧
    w_sub ≤ H₂.n :=
  ov_flatPass2_pre hS hCyl D.toFullView D.ccStripInnerColumnLabels
    (fun {_} h => D.ccStripInnerColumnLabels_le h) (fun i {_} h => D.ccStripInnerColumnLabels_eq_iff i h)
    hp hps hnoKp M_2 blocked₁ labels₂ hM_2_sub hw_sub hw_sub_eq f₁ hf₁_mono hf₁_map hkeep hlab_len hlab_val

end

end MinorDecomp.Wall
