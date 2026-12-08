module

public import MinorDecomp.Wall.CrosscapOrthTrans
import MinorDecomp.Wall.CrossedBlocks
import MinorDecomp.Wram.FastArithHook

/-!
# Crossed-grid minors from disjoint crossed seam blocks in crosscap transactions

Thin specialization of `OrthFullView.crossedGrid_minor` and `OrthFullView.not_crossedGrid_blocks`
(`MinorDecomp/Wall/CrossedBlocks.lean`) to `CrosscapOrthTransData` (`revY = false`).
-/

namespace MinorDecomp

namespace Wall

public section

theorem CrosscapOrthTransData.crossedGrid_minor {S : Society} {R : Rendition} {T : TracedMap S R}
    {hR : R.IsRendition S} (hCyl : R.IsCylindrical) {arcChoice : Fin R.cells.length → Bool}
    {s : ℕ} {hs : 0 < s} {C : Fin s → Cycle} {hN : T.IsNest hR C}
    {P : Transaction} {X Y : List ℕ} {w : ℕ}
    (D : CrosscapOrthTransData T hR arcChoice hs hN P X Y w)
    {r₀ p c : ℕ} (hp : 1 ≤ p) (hrp : r₀ + p < s) (hc : 1 ≤ c)
    (sep : Fin (c + 1) → Fin w) (topL topR botL botR : Fin c → Fin w)
    (hord_top : ∀ k : Fin c,
      sep ⟨k.1, by omega⟩ < topL k ∧ topL k < topR k ∧ topR k < sep ⟨k.1 + 1, by omega⟩)
    (hord_bot : ∀ k : Fin c,
      sep ⟨k.1, by omega⟩ < botL k ∧ botL k < botR k ∧ botR k < sep ⟨k.1 + 1, by omega⟩)
    (X1 X2 : Fin c → List ℕ)
    (hX1_p : ∀ k : Fin c, IsSimplePath S.graph.adj (X1 k) ∧ ∀ v ∈ X1 k, v < S.graph.n)
    (hX2_p : ∀ k : Fin c, IsSimplePath S.graph.adj (X2 k) ∧ ∀ v ∈ X2 k, v < S.graph.n)
    (hX1_CI : ∀ k : Fin c, ∀ v ∈ X1 k,
      v ∈ (T.closedInnerSubgraph arcChoice
        (T.fullTrace hR (hN.grounded ⟨r₀, by omega⟩) (hN.avoids_center ⟨r₀, by omega⟩))
        (C ⟨r₀, by omega⟩)).verts)
    (hX2_CI : ∀ k : Fin c, ∀ v ∈ X2 k,
      v ∈ (T.closedInnerSubgraph arcChoice
        (T.fullTrace hR (hN.grounded ⟨r₀, by omega⟩) (hN.avoids_center ⟨r₀, by omega⟩))
        (C ⟨r₀, by omega⟩)).verts)
    (hX1_ends : ∀ k : Fin c,
      (X1 k).head? = some ((D.pO (topL k)).verts[D.xLo (topL k) ⟨r₀, by omega⟩]'(by have := D.hxy_ord (topL k) ⟨r₀, by omega⟩; omega)) ∧
      (X1 k).getLast? = some ((D.pO (botR k)).verts[D.yHi (botR k) ⟨r₀, by omega⟩]'(D.hxy_ord (botR k) ⟨r₀, by omega⟩).2.2.2.2))
    (hX2_ends : ∀ k : Fin c,
      (X2 k).head? = some ((D.pO (topR k)).verts[D.xLo (topR k) ⟨r₀, by omega⟩]'(by have := D.hxy_ord (topR k) ⟨r₀, by omega⟩; omega)) ∧
      (X2 k).getLast? = some ((D.pO (botL k)).verts[D.yHi (botL k) ⟨r₀, by omega⟩]'(D.hxy_ord (botL k) ⟨r₀, by omega⟩).2.2.2.2))
    (hX_disj_self : ∀ k : Fin c, ∀ v ∈ X1 k, v ∉ X2 k)
    (hX_disj_blk : ∀ k₁ k₂ : Fin c, k₁ ≠ k₂ → ∀ v, (v ∈ X1 k₁ ∨ v ∈ X2 k₁) → v ∉ X1 k₂ ∧ v ∉ X2 k₂)
    (hX_disj_sep : ∀ (k : Fin c) (j : Fin (c + 1)) (v : ℕ),
      (v ∈ X1 k ∨ v ∈ X2 k) → v ∉ (D.pO (sep j)).verts) :
    (crossedGrid c (2 * p)).HasMinor S.graph :=
  D.toFullView.crossedGrid_minor hCyl hp hrp hc sep topL topR botL botR hord_top hord_bot
    X1 X2 hX1_p hX2_p hX1_CI hX2_CI hX1_ends hX2_ends hX_disj_self hX_disj_blk hX_disj_sep

/-- Corollary: in a `K_p`-minor-free graph (`p ≥ 5`), no `c ≥ (p - 3) * (p - 4) / 2` disjoint
crossed seam blocks can exist (`[GSW, Lemma 4.2]` + `CrosscapOrthTransData.crossedGrid_minor`). -/
theorem CrosscapOrthTransData.not_crossedGrid_blocks {S : Society} {R : Rendition} {T : TracedMap S R}
    {hR : R.IsRendition S} (hCyl : R.IsCylindrical) {arcChoice : Fin R.cells.length → Bool}
    {s : ℕ} {hs : 0 < s} {C : Fin s → Cycle} {hN : T.IsNest hR C}
    {P : Transaction} {X Y : List ℕ} {w : ℕ}
    (D : CrosscapOrthTransData T hR arcChoice hs hN P X Y w)
    {r₀ p c : ℕ} (hp : 5 ≤ p) (hrp : r₀ + p < s) (hc : (p - 3) * (p - 4) / 2 ≤ c)
    (hnoKp : ¬ (completeGraph p).HasMinor S.graph)
    (sep : Fin (c + 1) → Fin w) (topL topR botL botR : Fin c → Fin w)
    (hord_top : ∀ k : Fin c,
      sep ⟨k.1, by omega⟩ < topL k ∧ topL k < topR k ∧ topR k < sep ⟨k.1 + 1, by omega⟩)
    (hord_bot : ∀ k : Fin c,
      sep ⟨k.1, by omega⟩ < botL k ∧ botL k < botR k ∧ botR k < sep ⟨k.1 + 1, by omega⟩)
    (X1 X2 : Fin c → List ℕ)
    (hX1_p : ∀ k : Fin c, IsSimplePath S.graph.adj (X1 k) ∧ ∀ v ∈ X1 k, v < S.graph.n)
    (hX2_p : ∀ k : Fin c, IsSimplePath S.graph.adj (X2 k) ∧ ∀ v ∈ X2 k, v < S.graph.n)
    (hX1_CI : ∀ k : Fin c, ∀ v ∈ X1 k,
      v ∈ (T.closedInnerSubgraph arcChoice
        (T.fullTrace hR (hN.grounded ⟨r₀, by omega⟩) (hN.avoids_center ⟨r₀, by omega⟩))
        (C ⟨r₀, by omega⟩)).verts)
    (hX2_CI : ∀ k : Fin c, ∀ v ∈ X2 k,
      v ∈ (T.closedInnerSubgraph arcChoice
        (T.fullTrace hR (hN.grounded ⟨r₀, by omega⟩) (hN.avoids_center ⟨r₀, by omega⟩))
        (C ⟨r₀, by omega⟩)).verts)
    (hX1_ends : ∀ k : Fin c,
      (X1 k).head? = some ((D.pO (topL k)).verts[D.xLo (topL k) ⟨r₀, by omega⟩]'(by have := D.hxy_ord (topL k) ⟨r₀, by omega⟩; omega)) ∧
      (X1 k).getLast? = some ((D.pO (botR k)).verts[D.yHi (botR k) ⟨r₀, by omega⟩]'(D.hxy_ord (botR k) ⟨r₀, by omega⟩).2.2.2.2))
    (hX2_ends : ∀ k : Fin c,
      (X2 k).head? = some ((D.pO (topR k)).verts[D.xLo (topR k) ⟨r₀, by omega⟩]'(by have := D.hxy_ord (topR k) ⟨r₀, by omega⟩; omega)) ∧
      (X2 k).getLast? = some ((D.pO (botL k)).verts[D.yHi (botL k) ⟨r₀, by omega⟩]'(D.hxy_ord (botL k) ⟨r₀, by omega⟩).2.2.2.2))
    (hX_disj_self : ∀ k : Fin c, ∀ v ∈ X1 k, v ∉ X2 k)
    (hX_disj_blk : ∀ k₁ k₂ : Fin c, k₁ ≠ k₂ → ∀ v, (v ∈ X1 k₁ ∨ v ∈ X2 k₁) → v ∉ X1 k₂ ∧ v ∉ X2 k₂)
    (hX_disj_sep : ∀ (k : Fin c) (j : Fin (c + 1)) (v : ℕ),
      (v ∈ X1 k ∨ v ∈ X2 k) → v ∉ (D.pO (sep j)).verts) : False :=
  D.toFullView.not_crossedGrid_blocks hCyl hp hrp hc hnoKp sep topL topR botL botR hord_top hord_bot
    X1 X2 hX1_p hX2_p hX1_CI hX2_CI hX1_ends hX2_ends hX_disj_self hX_disj_blk hX_disj_sep

end

end Wall

end MinorDecomp
