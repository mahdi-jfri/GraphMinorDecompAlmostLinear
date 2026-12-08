module

public import MinorDecomp.Nest.Lemma107LetterGivenHandle
public import MinorDecomp.Nest.Lemma107LetterCrossData
import all MinorDecomp.Nest.Lemma107BandResult
import MinorDecomp.Wram.FastArithHook

/-!
# The sphere data of a handle band

Lemma 10.7 (`lem:band-step`) of M. Hajiaghayi and M. JafariRaviz, *Graph Minor
Decomposition in Almost-Linear Time* (version of November 27, 2026) ends, for a band of one handle,
with the drawing that `BandSphereData` holds. Here we put it together (`letterHandleData_of_setup`,
`letterHandleData`) from the given-object constructor `letterHandleData_of_given`
(`Nest/Lemma107LetterGivenHandle.lean`) and the parts named by the statements below.
-/

namespace MinorDecomp

@[expose] public section

set_option maxHeartbeats 1000000 in
/-- **The sphere data of a handle band, from its pieces** (Lemma 10.7). Proved
from `letterHandleData_of_given` and `LetterHandleGiven.ofRing`
(`Nest/Lemma107LetterGivenHandle.lean`) by choosing the chords, piece cycle, traced sphere, radial
paths, and host. -/
theorem letterHandleData_of_setup (hSph : LetterHandleSphereStatement)
    (hEnc : LetterHandleEncloseStatement) (hInp : LetterHandleInputStatement)
    (hRays : LetterHandleRaysStatement) (hHost : LetterHandleHostStatement) {p n : ℕ}
    (hn : 10 ≤ n) {S : Society} {R : Rendition} (T : TracedMap S R) (hR : R.IsRendition S)
    (arcChoice : Fin R.cells.length → Bool) {s : ℕ} (hs : 0 < s) {C : Fin s → Cycle}
    (hN : T.IsNest hR C) {K : ℕ} (P : Fin K → Path) (hP : T.IsRays hR arcChoice hN hs P)
    (c : Fin s) (hc : c.1 + wallBandStepD p * n < s) {r : ℕ}
    (blk : Fin ((BandKind.letter .handle).blocks * r) → Fin K) {L : List Path}
    (hlink : IsRayLinkage S P (bandRayPairs (.letter .handle) r blk) L
      (T.ringOuter hR arcChoice hN c))
    (nG : Fin (BandKind.letter .handle).openings → ℕ)
    (gap : (o : Fin (BandKind.letter .handle).openings) → Fin (nG o) → Fin K)
    (hgap : ∀ o, StrictMono (gap o))
    (su : LetterHandleSetup T hR arcChoice hn hs hN hc
      (fun φ (j : Fin r) => L.getD (φ.1 * r + j.1) ⟨[], []⟩)
      (fun φ j => P (letterHBlkX blk φ j)) (fun φ j => P (letterHBlkY blk φ j))
      (fun k => P (gap ⟨0, by decide⟩ k))) :
    ∃ d : BandSphereData wallBandStepD p n T hR arcChoice hN P c.1 (.letter .handle) r blk L []
        [] nG gap,
      d.Z = su.Zs ∧ d.g = c.1 + Wall.lemma106L p + 1 ∧ d.Vout = su.Vout ∧ d.Eout = su.Eout ∧
      d.sel = fun φ t => su.ext.sel φ ⟨3 * n + 4 + t.1, by wr_omega⟩ := by
  obtain ⟨ch⟩ := su.chords_exist
  obtain ⟨X⟩ := ch.pieceRing_exists
  obtain ⟨sph, hM, hfo, hft, hcells, hrefs, hD, hports, htop⟩ :=
    hSph T hR arcChoice hn hs hN hc _ _ _ _ su ch X
  obtain ⟨_, hsites, _⟩ :=
    hEnc T hR arcChoice hn hs hN hc _ _ _ _ su ch X sph hM hfo hft hcells hrefs hD hports
  obtain ⟨⟨inp⟩, _, _⟩ :=
    hInp T hR arcChoice hn hs hN hc _ _ _ _ su ch X sph hM hfo hft hcells hrefs hD hports hsites
  obtain ⟨cut, join, enter, hel, hjc, hco, hcon, hoff, heo, hrc, hro, hjl, hgo, hlo⟩ :=
    hRays T hR arcChoice hn hs hN hc P hP nG gap hgap _ _ _ su ch X sph hM hfo hft
      hcells hrefs hD hports su.Zs (fun z hz => by
        obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hz
        exact ⟨u, hu, rfl⟩) su.ext.hM_out_node
  obtain ⟨H⟩ := hHost S n su.Zs su.Vout su.Eout sph inp
  let rays : LetterHandleRaysData T hR arcChoice hn hs hN hc P nG gap su.Zs sph :=
    ⟨cut, join, enter, hel, hjc, hco, hcon, hoff, heo, hrc, hro, hjl, hgo, hlo⟩
  let G := LetterHandleGiven.ofRing hEnc hInp hn T hR arcChoice hs hN P c hc blk L nG gap su ch X
    sph hM hfo hft hcells hrefs hD hports htop rays H
  exact ⟨letterHandleData_of_given hn T hR arcChoice hs hN P c hc blk hlink nG gap su G,
    rfl, rfl, rfl, rfl, rfl⟩

set_option maxHeartbeats 1000000 in
/-- **The sphere data of a handle band** (Lemma 10.7). Given the six parts named
by the statements below, every input of Lemma 10.7 for a band of one handle has a
`BandSphereData`, with the constant `wallBandStepD`. A letter has no guards (`gpairs = []`), so
the linkage has the pairs of the blocks only. The pieces of the band come from
`LetterHandleSetupStatement`, and the rest from `letterHandleData_of_setup`. -/
theorem letterHandleData (hSet : LetterHandleSetupStatement)
    (hSph : LetterHandleSphereStatement) (hEnc : LetterHandleEncloseStatement)
    (hInp : LetterHandleInputStatement) (hRays : LetterHandleRaysStatement)
    (hHost : LetterHandleHostStatement) :
    Lemma107KindData wallBandStepD (.letter .handle) := by
  unfold Lemma107KindData
  intro p n hp hn S hS hK R T hR hC arcChoice s hs C hN K P hP c hc r hr blk hblk L Gd gpairs
    hL hlink hpl hout nG gap hgap hin
  -- A letter has no guards.
  have hgp : gpairs = [] := hpl.resolve_left (by decide)
  subst hgp
  have hGd : Gd = [] := by
    have h1 := hlink.2.1.1
    simp only [List.length_append, List.append_nil, bandRayPairs, List.length_map] at h1
    rw [← hL] at h1
    exact List.eq_nil_of_length_eq_zero (by wr_omega)
  subst hGd
  simp only [List.append_nil] at hlink
  obtain ⟨su⟩ := hSet hp hn hS hK T hR hC arcChoice hs hN hP c hc hr hblk hL hlink
    (hgap ⟨0, by decide⟩) (fun k i => hin ⟨0, by decide⟩ k i)
  obtain ⟨d, -⟩ := letterHandleData_of_setup hSph hEnc hInp hRays hHost hn T hR arcChoice hs hN
    P hP c hc blk hlink nG gap hgap su
  exact ⟨d⟩

end

end MinorDecomp
