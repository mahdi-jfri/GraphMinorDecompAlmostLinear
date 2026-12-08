module

public import MinorDecomp.Nest.Lemma107LetterHandlePrep
public import MinorDecomp.Nest.Lemma107LetterHandleLayers
public import MinorDecomp.Nest.Lemma107LetterCrossSetup
import MinorDecomp.Wram.FastArithHook

/-!
# The pieces of a handle band

Lemma 10.7 (`lem:band-step`) of M. Hajiaghayi and M. JafariRaviz, *Graph Minor
Decomposition in Almost-Linear Time* (version of November 27, 2026) builds the sphere of a handle
from the same pieces as for a crosscap, with two strips and two rectangles: the restriction at the
cycle `C_g` with its two strips, the two rectangles, the level cycles, and the three maps (the
annulus outside `C_g` and the two rectangles) with every cell refined. Here we gather them in one
structure (`LetterHandleSetup`), read the input of Lemma 10.7 for a handle as the input of the
restricted graph (`letterHBlkX`, `letterHBlkY`), and state that the pieces exist
(`LetterHandleSetupStatement`).
-/

namespace MinorDecomp

@[expose] public section

/-- A handle has four blocks. -/
theorem letterHandle_blocks : (BandKind.letter .handle).blocks = 4 := rfl

/-- The pairs of a handle: position `j` of the first block with position `3r - 1 - j`, then
position `r + j` with position `4r - 1 - j`. -/
theorem letterHandle_pairs (r : ℕ) :
    (BandKind.letter .handle).pairs r =
      (List.range r).map (fun j => (j, 3 * r - 1 - j)) ++
        (List.range r).map (fun j => (r + j, 4 * r - 1 - j)) := by
  simp [BandKind.pairs, surfaceWordPairs, surfaceWordPairsAux]

section Blk

variable {K r : ℕ} (blk : Fin ((BandKind.letter .handle).blocks * r) → Fin K)

/-- The radial path of position `j` of the boundary `X` of family `φ`: block position `φ r + j`. -/
def letterHBlkX (φ : Fin 2) (j : Fin r) : Fin K :=
  blk ⟨φ.1 * r + j.1, by
    rw [letterHandle_blocks]; have := φ.2; have := j.2
    have : φ.1 * r ≤ 1 * r := Nat.mul_le_mul_right r (by wr_omega)
    wr_omega⟩

/-- The radial path of position `j` of the boundary `Y` of family `φ`: block position
`(3 + φ) r - 1 - j`. -/
def letterHBlkY (φ : Fin 2) (j : Fin r) : Fin K :=
  blk ⟨(3 + φ.1) * r - 1 - j.1, by
    rw [letterHandle_blocks]; have := φ.2; have := j.2
    have : (3 + φ.1) * r ≤ 4 * r := Nat.mul_le_mul_right r (by wr_omega)
    wr_omega⟩

end Blk

/-- **The pieces of a handle band**: the restricted graph with its two strips, the two
rectangles, the level cycles, and the three refined maps. The facts on the radial paths and paths
are those of the input. -/
structure LetterHandleSetup {S : Society} {R : Rendition} (T : TracedMap S R)
    (hR : R.IsRendition S) (arcChoice : Fin R.cells.length → Bool)
    {s p n c : ℕ} (hn : 10 ≤ n) (hs : 0 < s) {C : Fin s → Cycle} (hN : T.IsNest hR C)
    (hc_room : c + wallBandStepD p * n < s)
    {mP g : ℕ} (P_paths : Fin 2 → Fin mP → Path) (radX₀ radY₀ : Fin 2 → Fin mP → Path)
    (radG : Fin g → Path) where
  ext : LetterHandleExtract T hR arcChoice hn hs hN hc_room P_paths radX₀ radY₀ radG
  prep : LetterHandlePrep T hR arcChoice hn hs hN hc_room P_paths radX₀ radY₀ radG ext
  cyc : LetterHandleCycles T hR arcChoice hn hN (bandStep_g_room hn hc_room) ext.rc
    (fun φ k => radX₀ φ (ext.sel φ k)) (fun φ k => radY₀ φ (ext.sel φ k))
    (fun φ k => ext.bX0 φ (ext.sel φ k)) (fun φ k => ext.bY0 φ (ext.sel φ k))
    (fun φ k => ext.hbX0 φ (ext.sel φ k)) (fun φ k => ext.hbY0 φ (ext.sel φ k))
    (fun φ k => ext.rc.emb.pushPath ((ext.st φ).rails k))
    (fun φ => ext.rc.emb.eEmb '' (prep.rect φ).E_rect) radG
  msA : MultiCellStep (letterBM ext.rc.M_out) ext.rc.outerCells
  msR : (φ : Fin 2) → MultiCellStep (letterBM (rectMapLift ext.rc (prep.rect φ)))
    (liftRectCells ext.rc (prep.rect φ))
  hS : S.IsValid
  hCyl : R.IsCylindrical
  hX_orth : ∀ φ (i : Fin mP), T.IsOrthogonal arcChoice hs
    (fun m => T.fullTrace hR (hN.grounded m) (hN.avoids_center m)) C (radX₀ φ i)
  hY_orth : ∀ φ (i : Fin mP), T.IsOrthogonal arcChoice hs
    (fun m => T.fullTrace hR (hN.grounded m) (hN.avoids_center m)) C (radY₀ φ i)
  hG_orth : ∀ j : Fin g, T.IsOrthogonal arcChoice hs
    (fun m => T.fullTrace hR (hN.grounded m) (hN.avoids_center m)) C (radG j)
  hAll_disj : ∀ a b : Fin (letterHandleAll radX₀ radY₀ radG).length, a ≠ b →
    Disjoint {v | v ∈ (letterHandleAll radX₀ radY₀ radG)[a].verts}
      {v | v ∈ (letterHandleAll radX₀ radY₀ radG)[b].verts}
  hP_disj : ∀ φ ψ (i j : Fin mP), (φ ≠ ψ ∨ i ≠ j) →
    Disjoint {v | v ∈ (P_paths φ i).verts} {v | v ∈ (P_paths ψ j).verts}
  /-- The refined annulus keeps the sides of old flags (`letterRefineAnnulus_sides`). -/
  hmsA_sides : LetterKeepsSides msA

/-- **The pieces of a handle band exist** (Lemma 10.7), as a statement. Take the
input of Lemma 10.7 for a handle (`Lemma107KindData`, with no guards). Path `j` of family `φ` is
path `φ r + j` of the linkage, its `X` radial path is the radial path `letterHBlkX blk φ j`, its `Y`
radial path is the radial path `letterHBlkY blk φ j`, and the gap radial paths come after all
blocks. Then the pieces of the band exist, with the constant `wallBandStepD`.

Sketch of a proof. It follows the crosscap (`letterCrossSetup_of_kind`), with the planar
tools for both families.

1. *The restricted graph.* Restriction at `C_g` with `cropAtRing_exists_full`, and restrict every
   radial path and path (`cropOrthogonalRadialAtRing`, `cropLinkagePathAtRing`). Order the contacts
   of all radial paths with `C_g` in the order of `letterHandleAll` (`lemma_10_3_part2_order`).
   Read the boundaries of each family as segments of the inner society (`planar_build_XY_segs`, for
   family `A` with the `X` radial paths of `B` as its first gap, and for family `B` turned to start
   at its `X` radial paths).
2. *The strips.* Run `wall_lemma_10_6_two_strip` on the two restricted families, which are
   planar, orthogonal, disjoint, and have disjoint boundaries. It returns one set of deletions and
   two disjoint drawn isolated strips.
3. *The rectangles.* Cut each strip to its rectangle (`cutDrawnStripToRect`) and read `Ω_g`
   around them, as in `letterCross_rectGeometry`. The facts on the radial paths are those of
   `planarBand_rectPrep`, for each family.
4. *The level cycles.* Build them as in `letterCrossCycles_exists`, with four path middles
   (`railMiddleAtRing_mixed`) and four arcs of the cycle between them.
5. *The maps.* Refine the outer annulus and the two rectangles (`letterRefineAnnulus_sides`,
   `letterRefineRect`). -/
def LetterHandleSetupStatement : Prop :=
  ∀ {p n : ℕ}, 5 ≤ p → ∀ (hn : 10 ≤ n) {S : Society}, S.IsValid →
  ¬ (completeGraph p).HasMinor S.graph →
  ∀ {R : Rendition} (T : TracedMap S R) (hR : R.IsRendition S), R.IsCylindrical →
  ∀ (arcChoice : Fin R.cells.length → Bool) {s : ℕ} (hs : 0 < s) {C : Fin s → Cycle}
    (hN : T.IsNest hR C) {K : ℕ} {P : Fin K → Path}, T.IsRays hR arcChoice hN hs P →
  ∀ (c : Fin s) (hc : c.1 + wallBandStepD p * n < s) {r : ℕ}, wallBandStepD p * n ≤ r →
  ∀ {blk : Fin ((BandKind.letter .handle).blocks * r) → Fin K}, StrictMono blk →
  ∀ {L : List Path}, L.length = ((BandKind.letter .handle).pairs r).length →
    IsRayLinkage S P (bandRayPairs (.letter .handle) r blk) L (T.ringOuter hR arcChoice hN c) →
  ∀ {g : ℕ} {gp : Fin g → Fin K}, StrictMono gp → (∀ k i, (blk i).1 < (gp k).1) →
    Nonempty (LetterHandleSetup T hR arcChoice hn hs hN hc
      (fun φ (j : Fin r) => L.getD (φ.1 * r + j.1) ⟨[], []⟩)
      (fun φ j => P (letterHBlkX blk φ j)) (fun φ j => P (letterHBlkY blk φ j))
      (fun k => P (gp k)))

end

end MinorDecomp
