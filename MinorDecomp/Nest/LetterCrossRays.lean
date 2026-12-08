module

public import MinorDecomp.Nest.Lemma107LetterRays
import MinorDecomp.Nest.LetterCrossRaysJoin
import MinorDecomp.Nest.LetterRaysSideCommon
import MinorDecomp.Wram.FastArithHook

/-!
# The gap radial paths of a crosscap band (Lemma 10.7)

Formalizes the gap radial path fields of `BandSphereData` (`crossRays_of_annulusNodes`) for a
crosscap band in Lemma 10.7 (`lem:band-step`) of M. Hajiaghayi and M. JafariRaviz,
*Graph Minor Decomposition in Almost-Linear Time* (version of November 27, 2026), delegating the
common 1-opening assembly to `letter_rays_assemble` in `LetterRaysSideCommon.lean`.
-/

namespace MinorDecomp

public section

/-- **The gap radial paths of a crosscap band** (Lemma 10.7), given the
outer-annulus node-preservation bridge `su.ext.rc.M_out.IsNode ↔ R.map.IsNode` on
`T.outerSubgraph arcChoice su.ext.rc.Γ_g`. -/
theorem crossRays_of_annulusNodes
    {S : Society} {R : Rendition} (T : TracedMap S R) (hR : R.IsRendition S)
    (arcChoice : Fin R.cells.length → Bool) {s p n c : ℕ} (hn : 10 ≤ n) (hs : 0 < s)
    {C : Fin s → Cycle} (hN : T.IsNest hR C) (hc_room : c + wallBandStepD p * n < s)
    {K : ℕ} (P : Fin K → Path) (_hP : T.IsRays hR arcChoice hN hs P)
    (nG : Fin (BandKind.letter .crosscap).openings → ℕ)
    (gap : (o : Fin (BandKind.letter .crosscap).openings) → Fin (nG o) → Fin K)
    (_hgap : ∀ o, StrictMono (gap o))
    {mP : ℕ} (P_paths radX₀ radY₀ : Fin mP → Path)
    (su : LetterCrossSetup T hR arcChoice hn hs hN hc_room P_paths radX₀ radY₀ Fin.elim0
      (fun k => P (gap ⟨0, by decide⟩ k)))
    (ch : su.Chords) (X : ch.PieceRing) (sph : BandSphere S.graph n)
    (hsM : sph.M = X.toChordRing.toRing.fin.A)
    (_hsfo : HEq sph.fOpen X.toChordRing.toRing.fo)
    (hsft : HEq sph.fOut X.toChordRing.toRing.ft)
    (hscs : sph.cells = X.toChordRing.cells)
    (_hsrefs : HEq sph.refs X.toChordRing.cellRefs)
    (hD : ∀ i : Fin (3 * n + 2), sph.D i = su.cyc.D ⟨i.1, by wr_omega⟩)
    (hports : sph.ports = [su.xR'] ++ su.prep.inG1 ++ [su.y1'] ++ su.Ls ++ [su.x1'] ++
      su.prep.inG2.reverse ++ [su.yR'] ++ su.Rs.reverse)
    (Z : Finset ℕ) (hZ : ∀ z ∈ Z, ∃ u ∈ su.ext.Z_g, z = su.ext.rc.emb.vEmb u)
    (hM_out_node : ∀ v ∈ (T.outerSubgraph arcChoice su.ext.rc.Γ_g).verts,
      su.ext.rc.M_out.IsNode v ↔ R.map.IsNode v) :
    ∃ (cut join enter : (o : Fin (BandKind.letter .crosscap).openings) → Fin (nG o) → ℕ),
      (∀ o k, enter o k ≤ join o k) ∧
      (∀ o k, join o k < cut o k ∧ cut o k < (P (gap o k)).verts.length) ∧
      (∀ o k, (P (gap o k)).verts.getD (cut o k) 0 ∈ sph.ports ∧
        (P (gap o k)).verts.getD (cut o k) 0 ∈
          (C ⟨c + Wall.lemma106L p + 1, bandStep_g_lt hn hc_room⟩).verts ∧
        ∀ j < cut o k, ∀ _o' : Fin (BandKind.letter .crosscap).openings,
          (P (gap o k)).verts.getD j 0 ∉ sph.ports) ∧
      (∀ o k (i : Fin (3 * n + 2)),
        (∀ j ≤ cut o k, ((P (gap o k)).verts.getD j 0 ∈ (sph.D i).verts ↔
          (P (gap o k)).verts.getD j 0 ∈ (C ⟨c + Wall.lemma106L p + 1 + i.1 + 1, by
            have := i.2; have := bandStep_g_room hn hc_room; wr_omega⟩).verts)) ∧
        ∀ j < (P (gap o k)).verts.length,
          (P (gap o k)).verts.getD j 0 ∈ (C ⟨c + Wall.lemma106L p + 1 + i.1 + 1, by
            have := i.2; have := bandStep_g_room hn hc_room; wr_omega⟩).verts →
          j < cut o k) ∧
      (∀ o k, ∀ j ≤ cut o k, (P (gap o k)).verts.getD j 0 ∉ Z ∧
        ∀ o', o' ≠ o → (P (gap o k)).verts.getD j 0 ∉ sph.insideV (BandSphere.top n)) ∧
      (∀ o k, sph.M.IsNode ((P (gap o k)).verts.getD (enter o k) 0) ∧
        ((P (gap o k)).verts.getD (enter o k) 0 ∈ (sph.D (BandSphere.top n)).verts ∨
          ∃ z, sph.M.lab z = some ((P (gap o k)).verts.getD (enter o k) 0) ∧
            sph.M.SameFaceSide (sph.Γ (BandSphere.top n)) z sph.fOut)) ∧
      (∀ o k, ∀ e ∈ ((P (gap o k)).subpath (enter o k) (cut o k)).edges,
        ∃ k' : Fin sph.cells.length, e ∈ sph.cells[k'].edges) ∧
      (∀ o k (i : Fin (3 * n + 2)),
        IsOrthogonalToCycle ((P (gap o k)).subpath (enter o k) (cut o k)) (sph.D i)) ∧
      (∀ o k, (P (gap o k)).verts.getD (join o k) 0 ∈ (sph.D (BandSphere.top n)).verts ∧
        R.map.IsNode ((P (gap o k)).verts.getD (join o k) 0) ∧
        sph.M.IsNode ((P (gap o k)).verts.getD (join o k) 0) ∧
        ∀ j, join o k < j → j ≤ cut o k →
          (P (gap o k)).verts.getD j 0 ∈ (sph.D (BandSphere.top n)).verts →
          ¬ R.map.IsNode ((P (gap o k)).verts.getD j 0) ∧
          ¬ sph.M.IsNode ((P (gap o k)).verts.getD j 0)) ∧
      (∀ o (i : Fin (3 * n + 2)),
        CyclicSublist (List.ofFn fun k => (firstContactPrefix (P (gap o k)) (sph.D i)).last)
          (sph.D i).verts ∨
        CyclicSublist (List.ofFn fun k => (firstContactPrefix (P (gap o k)) (sph.D i)).last)
          (sph.D i).verts.reverse) ∧
      (∀ o k, ∀ v ∈ ((P (gap o k)).subpath 0 (join o k)).verts,
        v ∉ (T.ringClosedInner hR arcChoice hN ⟨c + Wall.lemma106L p + 1 + 3 * n + 1, by
          have := bandStep_g_room hn hc_room; wr_omega⟩).verts) :=
  letter_rays_assemble (T := T) (hR := hR) (arcChoice := arcChoice) (hN := hN) hn hc_room P
    .crosscap nG gap sph Z ⟨0, by decide⟩ su.cyc.fg2 su.cyc.hfg2
    (CrossRays.cut_opening su sph hports)
    (CrossRays.contacts su sph hD)
    (CrossRays.ray_off su Z hZ)
    (fun k _ hj hjD hjN => CrossRays.ray_cells su ch X sph hsM hsft hscs hD k hj hjD hjN)
    (fun k _ hj hjD => CrossRays.ray_orth su sph hD k hj hjD)
    (CrossRays.exists_sph_node_on_top su ch X sph hsM hsft hscs hD hports)
    (fun k j hj hjD =>
      (CrossRays.sph_node_iff_out su ch X sph hsM hsft hscs hD k hj hjD).trans <| by
        have hfg := su.cyc.hfg2 k
        have hj_lt : j < (P (gap ⟨0, by decide⟩ k)).verts.length := lt_of_le_of_lt hj hfg
        rw [List.getD_eq_getElem _ _ hj_lt]
        exact hM_out_node _ ((su.cyc.hG2_trim k).2.2.2.1.2.2.2.1 _
          ((Path.mem_subpath_verts_iff (Nat.zero_le _) hfg _).mpr ⟨j, Nat.zero_le _, hj, hj_lt, rfl⟩)))
    (CrossRays.gap_order su sph hD)
    (fun k _ hj hjD => CrossRays.leg_outside su sph hD k hj hjD)

end

end MinorDecomp
