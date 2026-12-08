module

public import MinorDecomp.Nest.Lemma107LetterGivenCross
public import MinorDecomp.Nest.LetterCrossHost
public import MinorDecomp.Nest.LetterCrossHostNodes
import all MinorDecomp.Nest.Lemma107BandResult
import MinorDecomp.Wram.FastArithHook

/-!
# The sphere data of a crosscap band

Lemma 10.7 (`lem:band-step`) of M. Hajiaghayi and M. JafariRaviz, *Graph Minor
Decomposition in Almost-Linear Time* (version of November 27, 2026) ends, for a band of one
crosscap, with the drawing that `BandSphereData` holds: the deletions, the cycle index `g`, the
outstanding graph, the traced sphere of the one opening, the gap radial paths, the middle paths and
the host. Here we put it together (`letterCrossData_of_setup`, `letterCrossData`) from the
given-object constructor `letterCrossData_of_given` (`Nest/Lemma107LetterGivenCross.lean`) and five
parts:

* the traced sphere (`LetterCrossSphereStatement`);
* the closed insides of its traces (`LetterCrossEncloseStatement`);
* the gap radial paths (`LetterCrossRaysStatement`, proved as `letterCrossRays`);
* the input of the host (`LetterCrossInputStatement`, proved as host's `letterCrossInput`);
* the host itself (`letterCrossHost`).
-/

namespace MinorDecomp

@[expose] public section

/-- **The gap radial paths of a crosscap** (Lemma 10.7). This is track
`host`'s `crossRays_of_annulusNodes`. -/
theorem letterCrossRays : LetterCrossRaysStatement := by
  intro S R T hR arcChoice s p n c hn hs C hN hc_room K P hP nG gap hgap mP P_paths radX₀ radY₀
    su ch X sph hsM hsfo hsft hscs hsrefs hD hports Z hZ hnode
  exact crossRays_of_annulusNodes T hR arcChoice hn hs hN hc_room P hP nG gap hgap P_paths radX₀
    radY₀ su ch X sph hsM hsfo hsft hscs hsrefs hD hports Z hZ hnode

set_option maxHeartbeats 1000000 in
/-- **The sphere data of a crosscap band, from its pieces** (Lemma 10.7). Proved
from `letterCrossData_of_given` and `LetterCrossGiven.ofRing` (`Nest/Lemma107LetterGivenCross.lean`)
by choosing the chords, piece cycle, traced sphere, radial paths, and host. -/
theorem letterCrossData_of_setup (hSph : LetterCrossSphereStatement)
    (hEnc : LetterCrossEncloseStatement) {p n : ℕ} (hn : 10 ≤ n) {S : Society} {R : Rendition}
    (T : TracedMap S R) (hR : R.IsRendition S) (arcChoice : Fin R.cells.length → Bool) {s : ℕ}
    (hs : 0 < s) {C : Fin s → Cycle} (hN : T.IsNest hR C) {K : ℕ} (P : Fin K → Path)
    (hP : T.IsRays hR arcChoice hN hs P) (c : Fin s) (hc : c.1 + wallBandStepD p * n < s)
    {r : ℕ} (blk : Fin ((BandKind.letter .crosscap).blocks * r) → Fin K) {L : List Path}
    (hlink : IsRayLinkage S P (bandRayPairs (.letter .crosscap) r blk) L
      (T.ringOuter hR arcChoice hN c))
    (nG : Fin (BandKind.letter .crosscap).openings → ℕ)
    (gap : (o : Fin (BandKind.letter .crosscap).openings) → Fin (nG o) → Fin K)
    (hgap : ∀ o, StrictMono (gap o))
    (su : LetterCrossSetup T hR arcChoice hn hs hN hc (fun j : Fin r => L.getD j.1 ⟨[], []⟩)
      (fun j => P (letterBlkX blk j)) (fun j => P (letterBlkY blk j)) Fin.elim0
      (fun k => P (gap ⟨0, by decide⟩ k))) :
    ∃ d : BandSphereData wallBandStepD p n T hR arcChoice hN P c.1 (.letter .crosscap) r blk L []
        [] nG gap,
      d.Z = su.Zs ∧ d.g = c.1 + Wall.lemma106L p + 1 ∧ d.Vout = su.Vout ∧ d.Eout = su.Eout ∧
      d.sel = fun _ t => su.ext.sel ⟨3 * n + 4 + t.1, by wr_omega⟩ := by
  obtain ⟨ch⟩ := su.chords_exist
  obtain ⟨X⟩ := ch.pieceRing_exists
  obtain ⟨sph, hM, hfo, hft, hcells, hrefs, hD, hports, htop⟩ :=
    hSph T hR arcChoice hn hs hN hc _ _ _ _ _ su ch X
  obtain ⟨_, hsites, _⟩ :=
    hEnc T hR arcChoice hn hs hN hc _ _ _ _ _ su ch X sph hM hfo hft hcells hrefs hD hports
  obtain ⟨⟨inp⟩, _, _⟩ :=
    letterCrossInput T hR arcChoice hn hs hN hc _ _ _ _ _ su ch X sph hM hfo hft hcells hrefs hD
      hports hsites
  obtain ⟨cut, join, enter, hel, hjc, hco, hcon, hoff, heo, hrc, hro, hjl, hgo, hlo⟩ :=
    letterCrossRays T hR arcChoice hn hs hN hc P hP nG gap hgap _ _ _ su ch X sph hM hfo hft
      hcells hrefs hD hports su.Zs (fun z hz => by
        obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hz
        exact ⟨u, hu, rfl⟩) su.ext.hM_out_node
  obtain ⟨H⟩ := letterCrossHost S n su.Zs su.Vout su.Eout sph inp
  let rays : LetterCrossRaysData T hR arcChoice hn hs hN hc P nG gap su.Zs sph :=
    ⟨cut, join, enter, hel, hjc, hco, hcon, hoff, heo, hrc, hro, hjl, hgo, hlo⟩
  let G := LetterCrossGiven.ofRing hEnc hn T hR arcChoice hs hN P c hc blk L nG gap su ch X sph
    hM hfo hft hcells hrefs hD hports htop rays H
  exact ⟨letterCrossData_of_given hn T hR arcChoice hs hN P c hc blk hlink nG gap su G,
    rfl, rfl, rfl, rfl, rfl⟩

set_option maxHeartbeats 1000000 in
/-- **The sphere data of a crosscap band** (Lemma 10.7). Given Lemma 10.6 for a
crosscap, the traced sphere and the closed insides of its traces, every input of Lemma 10.7 for a
band of one crosscap has a `BandSphereData`, with the constant `wallBandStepD`. A letter has no
guards, the pieces of the band come from `letterCrossSetup_of_kind`, and the sphere data from
`letterCrossData_of_setup`. -/
theorem letterCrossData (hX : Wall.Lemma106CrosscapStatement)
    (hSph : LetterCrossSphereStatement) (hEnc : LetterCrossEncloseStatement) :
    Lemma107KindData wallBandStepD (.letter .crosscap) := by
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
  obtain ⟨su⟩ := letterCrossSetup_of_kind hX hp hn hS hK hC hP c hc hr hblk hL hlink
    (hgap ⟨0, by decide⟩) (fun k i => hin ⟨0, by decide⟩ k i)
  obtain ⟨d, -⟩ := letterCrossData_of_setup hSph hEnc hn T hR arcChoice hs hN P hP c hc blk hlink
    nG gap hgap su
  exact ⟨d⟩

end

end MinorDecomp
