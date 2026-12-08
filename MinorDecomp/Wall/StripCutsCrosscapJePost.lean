module

public import MinorDecomp.Wall.StripCutsCrosscapJePre
import MinorDecomp.Wram.FastArithHook

/-!
# Soundness of Two-Pass Jump Elimination + Pass 3 `compOff` (Crosscap Order)

Thin wrapper delegating `ccStripJumpElim_post` to `ov_flatJumpElim_post`
(`MinorDecomp/Wall/FlatTransAlgoJumpElimMath.lean`).
-/

namespace MinorDecomp.Wall

open MinorDecomp.Wram

public section

/-- Full mathematical soundness of two-pass jump elimination + `compOff` Pass 3 for a
`CrosscapOrthTransData`. -/
theorem ccStripJumpElim_post
    {S : Society} (hS : S.IsValid) {R : Rendition} {T : TracedMap S R}
    {hR : R.IsRendition S} (hCyl : R.IsCylindrical) {arcChoice : Fin R.cells.length → Bool}
    {s : ℕ} {hs : 0 < s} {C : Fin s → Cycle} {hN : T.IsNest hR C}
    {P : Transaction} {X Y : List ℕ} {w : ℕ}
    (D : CrosscapOrthTransData T hR arcChoice hs hN P X Y w)
    {p : ℕ} (hp : 5 ≤ p) (hw : 97 * p ^ 3 ≤ w)
    (M_CI0 : List ℕ)
    (hM_CI0 : ∀ v < S.graph.n, M_CI0.getD v 0 ≠ 0 ↔
      v ∈ (T.closedInnerSubgraph arcChoice
        (T.fullTrace hR (hN.grounded ⟨0, hs⟩) (hN.avoids_center ⟨0, hs⟩)) (C ⟨0, hs⟩)).verts)
    (next₁ : FlatForestState (inducedGraph S.graph M_CI0) w) (mask₁ : List ℕ)
    (hrep₁ : next₁.Represents (fun i : Fin w => flatNativeColumnVerts S.graph M_CI0 (D.innerHVerts i)))
    (hleaf₁ : ∀ v ∈ next₁.forest.verts, next₁.forest.deg v = 1 ↔
      v ∈ unionFamily (flatConsecutiveFamily (show 2 ≤ w by
        have _hp3 : p ^ 3 = p * p * p := by simp [pow_succ]
        wr_nlinarith)
        (fun i : Fin w => flatNativeColSubgraph S.graph M_CI0 (D.innerHVerts i))))
    (hmask₁_len : mask₁.length = (inducedGraph S.graph M_CI0).n)
    (hmask₁_set : markSet mask₁ = (↑(next₁.forest.leaves ∪ next₁.forest.deg3Verts) : Set ℕ))
    (hcut₁_card : (next₁.forest.leaves ∪ next₁.forest.deg3Verts).card < 4 * p ^ 3)
    (hblk₁_card : ((Finset.univ : Finset (Fin w)).filter fun j => next₁.columns.getD j.1 0 ≠ 0).card < 12 * p ^ 3)
    (hhit₁ : ∀ (a b : ℕ) (walk : (inducedGraph S.graph M_CI0).adj.Walk a b),
      walk.IsPath → 0 < walk.length →
      (∀ v ∈ walk.support, v < (inducedGraph S.graph M_CI0).n) →
      (∀ v ∈ walk.support, v ≠ a → v ≠ b →
        v ∉ unionFamily (flatConsecutiveFamily (show 2 ≤ w by
          have _hp3 : p ^ 3 = p * p * p := by simp [pow_succ]
          wr_nlinarith)
          (fun i : Fin w => flatNativeColSubgraph S.graph M_CI0 (D.innerHVerts i)))) →
      (∀ v ∈ walk.support, v ∉ next₁.forest.leaves ∪ next₁.forest.deg3Verts) →
      ∀ i j : Fin w,
        D.ccStripInnerColumnLabels.getD ((inducedOrigV S.graph M_CI0).getD a 0) 0 = i.1 + 1 →
        D.ccStripInnerColumnLabels.getD ((inducedOrigV S.graph M_CI0).getD b 0) 0 = j.1 + 1 →
        SeqIndep i j → next₁.columns.getD i.1 0 ≠ 0 ∨ next₁.columns.getD j.1 0 ≠ 0)
    (M_Z₁ : List ℕ) (hM_Z₁ : M_Z₁ = flatLiftMask S.graph.n (inducedOrigV S.graph M_CI0) mask₁)
    (M_2 : List ℕ) (hM_2 : M_2 = flatDiffMask S.graph.n M_CI0 M_Z₁)
    (w_sub : ℕ) (hw_sub_eq : w_sub = flatSurvCount next₁.columns w)
    (f₁ : Fin w_sub → Fin w) (hf₁_mono : StrictMono f₁)
    (hf₁_z : ∀ k, next₁.columns.getD (f₁ k).1 0 = 0)
    (hf₁_map : ∀ (i : Fin w) (k : Fin w_sub),
      (flatSurvColMap w next₁.columns).getD i.1 0 = k.1 + 1 ↔ i = f₁ k)
    (hf₁_surj : ∀ i : Fin w, next₁.columns.getD i.1 0 = 0 → ∃ k, f₁ k = i)
    (next₂ : FlatForestState (inducedGraph S.graph M_2) w_sub) (mask₂ : List ℕ)
    (hrep₂ : next₂.Represents (fun k : Fin w_sub => flatNativeColumnVerts S.graph M_2 (D.innerHVerts (f₁ k))))
    (hleaf₂ : ∀ v ∈ next₂.forest.verts, next₂.forest.deg v = 1 ↔
      v ∈ unionFamily (flatConsecutiveFamily (show 2 ≤ w_sub by
        have hsum := flatSurvCount_add_blocked next₁.columns w
        have _hp3 : p ^ 3 = p * p * p := by simp [pow_succ]
        wr_nlinarith)
        (fun k : Fin w_sub => flatNativeColSubgraph S.graph M_2 (D.innerHVerts (f₁ k)))))
    (hmask₂_len : mask₂.length = (inducedGraph S.graph M_2).n)
    (hmask₂_set : markSet mask₂ = (↑(next₂.forest.leaves ∪ next₂.forest.deg3Verts) : Set ℕ))
    (hcut₂_card : (next₂.forest.leaves ∪ next₂.forest.deg3Verts).card < 4 * p ^ 3)
    (hblk₂_card : ((Finset.univ : Finset (Fin w_sub)).filter fun k => next₂.columns.getD k.1 0 ≠ 0).card < 12 * p ^ 3)
    (hhit₂ : ∀ (a b : ℕ) (walk : (inducedGraph S.graph M_2).adj.Walk a b),
      walk.IsPath → 0 < walk.length →
      (∀ v ∈ walk.support, v < (inducedGraph S.graph M_2).n) →
      (∀ v ∈ walk.support, v ≠ a → v ≠ b →
        v ∉ unionFamily (flatConsecutiveFamily (show 2 ≤ w_sub by
          have hsum := flatSurvCount_add_blocked next₁.columns w
          have _hp3 : p ^ 3 = p * p * p := by simp [pow_succ]
          wr_nlinarith)
          (fun k : Fin w_sub => flatNativeColSubgraph S.graph M_2 (D.innerHVerts (f₁ k))))) →
      (∀ v ∈ walk.support, v ∉ next₂.forest.leaves ∪ next₂.forest.deg3Verts) →
      ∀ k₁ k₂ : Fin w_sub,
        (flatRemapLabels S.graph.n D.ccStripInnerColumnLabels (flatSurvColMap w next₁.columns)).getD
          ((inducedOrigV S.graph M_2).getD a 0) 0 = k₁.1 + 1 →
        (flatRemapLabels S.graph.n D.ccStripInnerColumnLabels (flatSurvColMap w next₁.columns)).getD
          ((inducedOrigV S.graph M_2).getD b 0) 0 = k₂.1 + 1 →
        SeqIndep k₁ k₂ → next₂.columns.getD k₁.1 0 ≠ 0 ∨ next₂.columns.getD k₂.1 0 ≠ 0)
    (M_Z₂ : List ℕ) (hM_Z₂ : M_Z₂ = flatLiftMask S.graph.n (inducedOrigV S.graph M_2) mask₂)
    (M_Z : List ℕ) (hM_Z : M_Z = flatUnionMask S.graph.n M_Z₁ M_Z₂)
    (M_3 : List ℕ) (hM_3 : M_3 = flatDiffMask S.graph.n M_CI0 M_Z)
    (lab3 : List ℕ) (hlab3_len : lab3.length = (inducedGraph S.graph M_3).n)
    (hlab3_val : ∀ u < (inducedGraph S.graph M_3).n,
      lab3.getD u 0 = D.ccStripInnerColumnLabels.getD ((inducedOrigV S.graph M_3).getD u 0) 0)
    (numComp : ℕ) (L_comp : List ℕ) (N_comp : ℕ → List ℕ)
    (hCO : IsCompOff (inducedGraph S.graph M_3)
      (markSet (flatUnblockedVertMask (inducedGraph S.graph M_3).n lab3 next₁.columns))
      numComp L_comp N_comp)
    (blockedAll : List ℕ)
    (hblockedAll_iff : ∀ i : Fin w, blockedAll.getD i.1 0 ≠ 0 ↔
      next₁.columns.getD i.1 0 ≠ 0 ∨
      (∃ k : Fin w_sub, f₁ k = i ∧ next₂.columns.getD k.1 0 ≠ 0) ∨
      (∃ c < numComp,
        (∃ u < (inducedGraph S.graph M_3).n,
          lab3.getD u 0 ≠ 0 ∧ next₁.columns.getD (lab3.getD u 0 - 1) 0 ≠ 0 ∧ L_comp.getD u 0 = c) ∧
        (∃ x ∈ N_comp c, lab3.getD x 0 = i.1 + 1))) :
    let r0 : Fin s := ⟨0, hs⟩
    let CI0 := T.closedInnerSubgraph arcChoice (T.fullTrace hR (hN.grounded r0) (hN.avoids_center r0)) (C r0)
    let Z : Finset ℕ := (Finset.range S.graph.n).filter fun v => M_Z.getD v 0 ≠ 0
    let 𝒴 : Finset (Fin w) := Finset.univ.filter fun i => blockedAll.getD i.1 0 ≠ 0
    Z.card < 8 * p ^ 3 ∧
    𝒴.card < 96 * p ^ 3 ∧
    (∀ z ∈ Z, z ∈ CI0.verts) ∧
    (∀ i : Fin w, i ∉ 𝒴 → ∀ v ∈ D.innerHVerts i, v ∉ Z) ∧
    (∀ i : Fin w, i ∉ 𝒴 → ∀ v ∈ (D.pO i).verts, v ∉ Z) ∧
    (∀ (J : List ℕ) (i₁ i₂ : Fin w),
      IsSimplePath S.graph.adj J → 2 ≤ J.length →
      (∀ v ∈ J, v ∈ CI0.verts ∧ v ∉ Z) →
      (∀ v ∈ pathInner J, ∀ j : Fin w, v ∉ D.innerHVerts j) →
      (∃ u ∈ D.innerHVerts i₁, J.head? = some u) →
      (∃ v ∈ D.innerHVerts i₂, J.getLast? = some v) →
      SeqIndep i₁ i₂ →
      i₁ ∈ 𝒴 ∧ i₂ ∈ 𝒴) :=
  ov_flatJumpElim_post hS hCyl D.toFullView D.ccStripInnerColumnLabels
    (fun {_} h => D.ccStripInnerColumnLabels_le h) (fun i {_} h => D.ccStripInnerColumnLabels_eq_iff i h)
    hp hw M_CI0 hM_CI0 next₁ mask₁ hrep₁ hleaf₁ hmask₁_len hmask₁_set hcut₁_card hblk₁_card hhit₁
    M_Z₁ hM_Z₁ M_2 hM_2 w_sub hw_sub_eq f₁ hf₁_mono hf₁_z hf₁_map hf₁_surj
    next₂ mask₂ hrep₂ hleaf₂ hmask₂_len hmask₂_set hcut₂_card hblk₂_card hhit₂
    M_Z₂ hM_Z₂ M_Z hM_Z M_3 hM_3 lab3 hlab3_len hlab3_val numComp L_comp N_comp hCO blockedAll hblockedAll_iff

end

end MinorDecomp.Wall
