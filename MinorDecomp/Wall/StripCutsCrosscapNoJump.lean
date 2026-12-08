module

public import MinorDecomp.Wall.CrosscapFlatTransDisj
public import MinorDecomp.Wall.FlatTransAlgoConsecutiveFamily
public import MinorDecomp.Wall.JumpElim
import MinorDecomp.Wram.FastArithHook

/-!
# Excluding the packing outcome in the inner graph (crosscap order)

Delegates `CrosscapOrthTransData.ccStrip_flatInner_no_jump_packing` to
`OrthFullView.no_jump_packing` (`JumpElim.lean`).
-/

namespace MinorDecomp.Wall

public section

/-- The packing branch in jump elimination is impossible in a `K_p`-minor-free cylinder,
for every subsequence of inner columns of a `CrosscapOrthTransData`. -/
theorem CrosscapOrthTransData.ccStrip_flatInner_no_jump_packing
    {S : Society} {R : Rendition} {T : TracedMap S R}
    {hR : R.IsRendition S} (hCyl : R.IsCylindrical)
    {arcChoice : Fin R.cells.length → Bool}
    {s : ℕ} {hs : 0 < s} {C : Fin s → Cycle} {hN : T.IsNest hR C}
    {P : Transaction} {X Y : List ℕ} {w : ℕ}
    (D : CrosscapOrthTransData T hR arcChoice hs hN P X Y w)
    {p : ℕ} (hp : 5 ≤ p) (hps : p < s)
    (hnoKp : ¬ (completeGraph p).HasMinor S.graph) :
    let r0 : Fin s := ⟨0, hs⟩
    let CI0 := T.closedInnerSubgraph arcChoice
      (T.fullTrace hR (hN.grounded r0) (hN.avoids_center r0)) (C r0)
    let V0 := {v : Fin S.graph.n // v.1 ∈ CI0.verts}
    let G0 : SimpleGraph V0 := {
      Adj := fun u v => S.graph.adj.Adj u.1.1 v.1.1
      symm := ⟨fun _ _ h => S.graph.adj.symm.symm _ _ h⟩
      loopless := ⟨fun u h => S.graph.adj.loopless.irrefl u.1.1 h⟩ }
    ∀ (𝒢 : Fin w → FinSubgraph G0),
      (∀ i u, u ∈ (𝒢 i).verts ↔ u.1.1 ∈ D.innerHVerts i) →
      ∀ {w_sub : ℕ} (f : Fin w_sub → Fin w), StrictMono f →
      ∀ (ℛ : Finset (List V0)), ℛ.card = p ^ 3 →
      (∀ J ∈ ℛ, IsSeqJump G0 (fun k => 𝒢 (f k)) J) →
      PairwiseDisjointPaths ℛ → HasIndepEndpoints (fun k => 𝒢 (f k)) ℛ → False :=
  D.toFullView.no_jump_packing hCyl hp hps hnoKp

/-- The mesh contradiction supplies the negative-linkage hypothesis for each forest pass of
crosscap jump elimination. -/
theorem CrosscapOrthTransData.ccStrip_flatInner_no_family_linkage
    {S : Society} {R : Rendition} {T : TracedMap S R}
    {hR : R.IsRendition S} (hCyl : R.IsCylindrical)
    {arcChoice : Fin R.cells.length → Bool}
    {s : ℕ} {hs : 0 < s} {C : Fin s → Cycle} {hN : T.IsNest hR C}
    {P : Transaction} {X Y : List ℕ} {w : ℕ}
    (D : CrosscapOrthTransData T hR arcChoice hs hN P X Y w)
    {p : ℕ} (hp : 5 ≤ p) (hps : p < s)
    (hnoKp : ¬ (completeGraph p).HasMinor S.graph) :
    let r0 : Fin s := ⟨0, hs⟩
    let CI0 := T.closedInnerSubgraph arcChoice
      (T.fullTrace hR (hN.grounded r0) (hN.avoids_center r0)) (C r0)
    let V0 := {v : Fin S.graph.n // v.1 ∈ CI0.verts}
    let G0 : SimpleGraph V0 := {
      Adj := fun u v => S.graph.adj.Adj u.1.1 v.1.1
      symm := ⟨fun _ _ h => S.graph.adj.symm.symm _ _ h⟩
      loopless := ⟨fun u h => S.graph.adj.loopless.irrefl u.1.1 h⟩ }
    ∀ (𝒢 : Fin w → FinSubgraph G0),
      (∀ i u, u ∈ (𝒢 i).verts ↔ u.1.1 ∈ D.innerHVerts i) →
      (∀ i j : Fin w, i ≠ j → Disjoint (𝒢 i).verts (𝒢 j).verts) →
      ∀ {w_sub : ℕ} (f : Fin w_sub → Fin w), StrictMono f →
      ∀ (hw_sub : 2 ≤ w_sub),
      ¬ ∃ ℛ : Finset (List V0),
        IsFamilyLinkage G0 (flatConsecutiveFamily hw_sub (fun k => 𝒢 (f k))) ℛ ∧
          ℛ.card = p ^ 3 := by
  classical
  intro r0 CI0 V0 G0 𝒢 hverts hdisj w_sub f hf hw_sub
  rintro ⟨ℛ, hℛ, hcard⟩
  obtain ⟨hjumps, hpaths, hind⟩ :=
    flatConsecutiveFamily_linkage_jumps hw_sub (fun k => 𝒢 (f k))
      (fun i j hne => hdisj _ _ (hf.injective.ne hne)) hℛ
  exact D.ccStrip_flatInner_no_jump_packing hCyl hp hps hnoKp 𝒢 hverts f hf ℛ hcard hjumps hpaths hind

end

end MinorDecomp.Wall
