module

public import MinorDecomp.Nest.Lemma107LetterCrossIn
public import MinorDecomp.Nest.Lemma107LetterCrossPrep
public import MinorDecomp.Nest.Lemma107LetterLayers
public import MinorDecomp.Nest.Lemma107LetterMaps
import all MinorDecomp.Nest.Lemma107PlanarTop
import MinorDecomp.Wram.FastArithHook

/-!
# The pieces of a crosscap band

Lemma 10.7 (`lem:band-step`) of M. Hajiaghayi and M. JafariRaviz, *Graph Minor
Decomposition in Almost-Linear Time* (version of November 27, 2026) builds the sphere of a crosscap
from a few pieces: the restriction at the cycle `C_g` with its strip of paths, the rectangle kept
from the strip, the level cycles, and the two maps (the annulus outside `C_g` and the rectangle)
with every cell refined. Here we gather these pieces in one structure (`LetterCrossSetup`) and show
that they exist for the input of Lemma 10.7 (`letterCrossSetup_of_kind`).
-/

namespace MinorDecomp

@[expose] public section

/-- Disjoint paths stay disjoint in a sublist. -/
theorem letterDisj_of_sublist {l l' : List Path} (hsub : l'.Sublist l)
    (h : ∀ a b : Fin l.length, a ≠ b → Disjoint {v | v ∈ l[a].verts} {v | v ∈ l[b].verts}) :
    ∀ a b : Fin l'.length, a ≠ b → Disjoint {v | v ∈ l'[a].verts} {v | v ∈ l'[b].verts} := by
  obtain ⟨f, hf⟩ := List.sublist_iff_exists_fin_orderEmbedding_get_eq.mp hsub
  intro a b hab
  have ha : l'[a] = l[f a] := by simpa using hf a
  have hb : l'[b] = l[f b] := by simpa using hf b
  rw [ha, hb]
  exact h _ _ fun e => hab (f.injective e)

/-- The selected radial paths, in the crosscap order, form a sublist of all the radial paths. -/
theorem letterCross_sel_sublist {mP n g1 g2 : ℕ} (radX₀ radY₀ : Fin mP → Path)
    (radG1 : Fin g1 → Path) (radG2 : Fin g2 → Path) {sel : Fin (8 * n) → Fin mP}
    (hsel : StrictMono sel) :
    (List.ofFn (fun k => radX₀ (sel k)) ++ List.ofFn radG1 ++ List.ofFn (fun k => radY₀ (sel k)) ++
      List.ofFn radG2).Sublist
    (List.ofFn radX₀ ++ List.ofFn radG1 ++ List.ofFn radY₀ ++ List.ofFn radG2) :=
  (((sublist_ofFn_strictMono sel hsel radX₀).append (List.Sublist.refl _)).append
    (sublist_ofFn_strictMono sel hsel radY₀)).append (List.Sublist.refl _)

/-- **The pieces of a crosscap band**: the restricted graph with its strip, the rectangle,
the level cycles, and the two refined maps. -/
structure LetterCrossSetup {S : Society} {R : Rendition} (T : TracedMap S R)
    (hR : R.IsRendition S) (arcChoice : Fin R.cells.length → Bool)
    {s p n c : ℕ} (hn : 10 ≤ n) (hs : 0 < s) {C : Fin s → Cycle} (hN : T.IsNest hR C)
    (hc_room : c + wallBandStepD p * n < s)
    {mP g1 g2 : ℕ} (P_paths : Fin mP → Path) (radX₀ radY₀ : Fin mP → Path)
    (radG1 : Fin g1 → Path) (radG2 : Fin g2 → Path) where
  ext : LetterCrossExtract T hR arcChoice hn hs hN hc_room P_paths radX₀ radY₀ radG1 radG2
  prep : LetterCrossPrep T hR arcChoice hn hs hN hc_room P_paths radX₀ radY₀ radG1 radG2 ext
  cyc : LetterCrossCycles T hR arcChoice hn hN (bandStep_g_room hn hc_room) ext.rc
    (fun k => radX₀ (ext.sel k)) (fun k => radY₀ (ext.sel k)) (fun k => ext.bX0 (ext.sel k))
    (fun k => ext.bY0 (ext.sel k)) (fun k => ext.hbX0 (ext.sel k))
    (fun k => ext.hbY0 (ext.sel k)) ext.st.rails (ext.rc.emb.eEmb '' prep.rect.E_rect) radG1
    radG2
  msA : MultiCellStep (letterBM ext.rc.M_out) ext.rc.outerCells
  msR : MultiCellStep (letterBM (rectMapLift ext.rc prep.rect)) (liftRectCells ext.rc prep.rect)
  hS : S.IsValid
  hCyl : R.IsCylindrical
  hX_orth : ∀ i : Fin mP, T.IsOrthogonal arcChoice hs
    (fun m => T.fullTrace hR (hN.grounded m) (hN.avoids_center m)) C (radX₀ i)
  hY_orth : ∀ i : Fin mP, T.IsOrthogonal arcChoice hs
    (fun m => T.fullTrace hR (hN.grounded m) (hN.avoids_center m)) C (radY₀ i)
  hG1_orth : ∀ j : Fin g1, T.IsOrthogonal arcChoice hs
    (fun m => T.fullTrace hR (hN.grounded m) (hN.avoids_center m)) C (radG1 j)
  hG2_orth : ∀ j : Fin g2, T.IsOrthogonal arcChoice hs
    (fun m => T.fullTrace hR (hN.grounded m) (hN.avoids_center m)) C (radG2 j)
  hAll_disj :
    let all : List Path := List.ofFn radX₀ ++ List.ofFn radG1 ++ List.ofFn radY₀ ++
      List.ofFn radG2
    ∀ a b : Fin all.length, a ≠ b → Disjoint {v | v ∈ all[a].verts} {v | v ∈ all[b].verts}
  hP_disj : ∀ i j : Fin mP, i ≠ j →
    Disjoint {v | v ∈ (P_paths i).verts} {v | v ∈ (P_paths j).verts}
  /-- The refined annulus keeps the sides of old flags (`letterRefineAnnulus_sides`). -/
  hmsA_sides : LetterKeepsSides msA

section Exists

variable {S : Society} {R : Rendition} {T : TracedMap S R} {hR : R.IsRendition S}
  {arcChoice : Fin R.cells.length → Bool} {s : ℕ} {hs : 0 < s} {C : Fin s → Cycle}
  {hN : T.IsNest hR C}

set_option maxHeartbeats 1000000 in
/-- **The level cycles of a crosscap band for a given restriction and rectangle**.
The restricted graph with its strip `ext` and the rectangle with the facts on the radial paths
`prep` are given. This is `letterCrossCycles_exists` on the selected radial paths and the paths of
the strip. With given refined maps `msA` and `msR`, the pieces of the band are then
`⟨ext, prep, cyc, msA, msR, …⟩ : LetterCrossSetup …`, made of exactly the given objects. -/
theorem letterCrossCycles_of_prep (hS : S.IsValid) (hCyl : R.IsCylindrical)
    {p n c : ℕ} (hn : 10 ≤ n) (hc_room : c + wallBandStepD p * n < s)
    {mP g1 g2 : ℕ} (P_paths : Fin mP → Path) (radX₀ radY₀ : Fin mP → Path)
    (radG1 : Fin g1 → Path) (radG2 : Fin g2 → Path)
    (hRadX₀_orth : ∀ i : Fin mP, T.IsOrthogonal arcChoice hs
      (fun m => T.fullTrace hR (hN.grounded m) (hN.avoids_center m)) C (radX₀ i))
    (hRadY₀_orth : ∀ i : Fin mP, T.IsOrthogonal arcChoice hs
      (fun m => T.fullTrace hR (hN.grounded m) (hN.avoids_center m)) C (radY₀ i))
    (hG1_orth : ∀ j : Fin g1, T.IsOrthogonal arcChoice hs
      (fun m => T.fullTrace hR (hN.grounded m) (hN.avoids_center m)) C (radG1 j))
    (hG2_orth : ∀ j : Fin g2, T.IsOrthogonal arcChoice hs
      (fun m => T.fullTrace hR (hN.grounded m) (hN.avoids_center m)) C (radG2 j))
    (hAll_disj :
      let all : List Path := List.ofFn radX₀ ++ List.ofFn radG1 ++ List.ofFn radY₀ ++
        List.ofFn radG2
      ∀ a b : Fin all.length, a ≠ b → Disjoint {v | v ∈ all[a].verts} {v | v ∈ all[b].verts})
    (hAll_cyc :
      let all : List Path := List.ofFn radX₀ ++ List.ofFn radG1 ++ List.ofFn radY₀ ++
        List.ofFn radG2
      CyclicSublist (all.map Path.first) S.sites)
    (hP_disj : ∀ i j : Fin mP, i ≠ j →
      Disjoint {v | v ∈ (P_paths i).verts} {v | v ∈ (P_paths j).verts})
    (ext : LetterCrossExtract T hR arcChoice hn hs hN hc_room P_paths radX₀ radY₀ radG1 radG2)
    (prep : LetterCrossPrep T hR arcChoice hn hs hN hc_room P_paths radX₀ radY₀ radG1 radG2
      ext) :
    Nonempty (LetterCrossCycles T hR arcChoice hn hN (bandStep_g_room hn hc_room) ext.rc
      (fun k => radX₀ (ext.sel k)) (fun k => radY₀ (ext.sel k)) (fun k => ext.bX0 (ext.sel k))
      (fun k => ext.bY0 (ext.sel k)) (fun k => ext.hbX0 (ext.sel k))
      (fun k => ext.hbY0 (ext.sel k)) ext.st.rails (ext.rc.emb.eEmb '' prep.rect.E_rect) radG1
      radG2) := by
  have hsub := letterCross_sel_sublist radX₀ radY₀ radG1 radG2 ext.hsel_mono
  exact letterCrossCycles_exists T hS hR hCyl arcChoice hn hs hN
    (bandStep_g_room hn hc_room) ext.rc (fun k => radX₀ (ext.sel k)) (fun k => radY₀ (ext.sel k))
    (fun k => hRadX₀_orth (ext.sel k)) (fun k => hRadY₀_orth (ext.sel k))
    (fun k => ext.bX0 (ext.sel k)) (fun k => ext.bY0 (ext.sel k))
    (fun k => ext.hbX0 (ext.sel k)) (fun k => ext.hbY0 (ext.sel k))
    (fun k => ext.hbX0_Cg (ext.sel k)) (fun k => ext.hbY0_Cg (ext.sel k))
    (ext.rc.emb.eEmb '' prep.rect.E_rect) prep.hbx_E prep.hby_E ext.st.rails ext.hst_paths
    ext.hst_proper
    (fun k => by rw [(ext.hst_orig k).2.1]; exact (ext.hcrop_P (ext.sel k)).2.2.2.2.2.1)
    (fun k => by rw [(ext.hst_orig k).2.2]; exact (ext.hcrop_P (ext.sel k)).2.2.2.2.2.2.1)
    (fun k hk1 hk2 e he => by
      obtain ⟨e0, he0, rfl⟩ := List.mem_map.mp he
      exact ⟨e0, prep.rect.hrails_E k hk1 hk2 e0 he0, rfl⟩)
    prep.hbx_disj_self prep.hby_disj_self
    (fun k₁ k₂ hk => Set.disjoint_left.mpr fun v hv1 hv2 =>
      Set.disjoint_left.mp
        (hP_disj (ext.sel k₁) (ext.sel k₂) fun h => hk (ext.hsel_mono.injective h))
        ((prep.hfull_verts k₁ v).mp hv1) ((prep.hfull_verts k₂ v).mp hv2))
    radG1 radG2 hG1_orth hG2_orth (letterDisj_of_sublist hsub hAll_disj)
    (by
      obtain ⟨r, hr⟩ := hAll_cyc
      exact ⟨r, (hsub.map Path.first).trans hr⟩)

set_option maxHeartbeats 1000000 in
/-- **The pieces of a crosscap band exist once the restriction exists.** The rectangle and the facts
on the radial paths come from `letterCross_rectPrep`, the level cycles from
`letterCrossCycles_of_prep`, and the two refined maps from `letterRefineAnnulus_sides` and
`letterRefineRect`. -/
theorem letterCrossSetup_of_ext (hS : S.IsValid) (hCyl : R.IsCylindrical)
    {p n c : ℕ} (hn : 10 ≤ n) (hc_room : c + wallBandStepD p * n < s)
    {mP g1 g2 kR : ℕ} (P_paths : Fin mP → Path) (radX₀ radY₀ : Fin mP → Path)
    (radG1 : Fin g1 → Path) (radG2 : Fin g2 → Path)
    (hRadX₀_orth : ∀ i : Fin mP, T.IsOrthogonal arcChoice hs
      (fun m => T.fullTrace hR (hN.grounded m) (hN.avoids_center m)) C (radX₀ i))
    (hRadY₀_orth : ∀ i : Fin mP, T.IsOrthogonal arcChoice hs
      (fun m => T.fullTrace hR (hN.grounded m) (hN.avoids_center m)) C (radY₀ i))
    (hG1_orth : ∀ j : Fin g1, T.IsOrthogonal arcChoice hs
      (fun m => T.fullTrace hR (hN.grounded m) (hN.avoids_center m)) C (radG1 j))
    (hG2_orth : ∀ j : Fin g2, T.IsOrthogonal arcChoice hs
      (fun m => T.fullTrace hR (hN.grounded m) (hN.avoids_center m)) C (radG2 j))
    (hAll_disj :
      let all : List Path := List.ofFn radX₀ ++ List.ofFn radG1 ++ List.ofFn radY₀ ++
        List.ofFn radG2
      ∀ a b : Fin all.length, a ≠ b → Disjoint {v | v ∈ all[a].verts} {v | v ∈ all[b].verts})
    (hAll_cyc :
      let all : List Path := List.ofFn radX₀ ++ List.ofFn radG1 ++ List.ofFn radY₀ ++
        List.ofFn radG2
      CyclicSublist (all.map Path.first) S.sites)
    (L_crop : List Path) (R_crop : Fin kR → Path)
    (hL_path : ∀ q ∈ L_crop, q.IsPathIn S.graph {v | v < S.graph.n} {e | e < S.graph.m})
    (hP_in_crop : ∀ i : Fin mP, P_paths i ∈ L_crop ∧
      ∃ a b : Fin kR, a ≠ b ∧ R_crop a = radX₀ i ∧ R_crop b = radY₀ i ∧
        (P_paths i).first = (radX₀ i).first ∧ (P_paths i).last = (radY₀ i).first)
    (hP_disj : ∀ i j : Fin mP, i ≠ j →
      Disjoint {v | v ∈ (P_paths i).verts} {v | v ∈ (P_paths j).verts})
    (ext : LetterCrossExtract T hR arcChoice hn hs hN hc_room P_paths radX₀ radY₀ radG1 radG2) :
    Nonempty (LetterCrossSetup T hR arcChoice hn hs hN hc_room P_paths radX₀ radY₀ radG1
      radG2) := by
  obtain ⟨prep⟩ := letterCross_rectPrep T hR hCyl arcChoice hn hs hN hc_room P_paths radX₀ radY₀
    radG1 radG2 hRadX₀_orth hRadY₀_orth hAll_disj L_crop R_crop hL_path hP_in_crop hP_disj ext
  obtain ⟨cyc⟩ := letterCrossCycles_of_prep hS hCyl hn hc_room P_paths radX₀ radY₀ radG1 radG2
    hRadX₀_orth hRadY₀_orth hG1_orth hG2_orth hAll_disj hAll_cyc hP_disj ext prep
  obtain ⟨msA, hmsA⟩ := letterRefineAnnulus_sides ext.rc
  obtain ⟨msR⟩ := letterRefineRect ext.rc prep.rect
  exact ⟨⟨ext, prep, cyc, msA, msR, hS, hCyl, hRadX₀_orth, hRadY₀_orth, hG1_orth, hG2_orth,
    hAll_disj, hP_disj, hmsA⟩⟩

set_option maxHeartbeats 1000000 in
/-- **The pieces of a crosscap band exist for the input of Lemma 10.7**. The
restriction comes from `letterCrossExtract_of_kind`, and the rest from `letterCrossSetup_of_ext`. -/
theorem letterCrossSetup_of_kind (hX : Wall.Lemma106CrosscapStatement) {p n : ℕ} (hp : 5 ≤ p)
    (hn : 10 ≤ n) (hS : S.IsValid) (hK : ¬ (completeGraph p).HasMinor S.graph)
    (hCyl : R.IsCylindrical) {K : ℕ} {P : Fin K → Path} (hP : T.IsRays hR arcChoice hN hs P)
    (c : Fin s) (hc : c.1 + wallBandStepD p * n < s) {r : ℕ} (hr : wallBandStepD p * n ≤ r)
    {blk : Fin ((BandKind.letter .crosscap).blocks * r) → Fin K} (hblk : StrictMono blk)
    {L : List Path} (hL : L.length = ((BandKind.letter .crosscap).pairs r).length)
    (hlink : IsRayLinkage S P (bandRayPairs (.letter .crosscap) r blk) L
      (T.ringOuter hR arcChoice hN c))
    {g2 : ℕ} {gp : Fin g2 → Fin K} (hgp : StrictMono gp) (hin : ∀ k i, (blk i).1 < (gp k).1) :
    Nonempty (LetterCrossSetup T hR arcChoice hn hs hN hc (fun j : Fin r => L.getD j.1 ⟨[], []⟩)
      (fun j => P (letterBlkX blk j)) (fun j => P (letterBlkY blk j)) Fin.elim0
      (fun k => P (gp k))) := by
  obtain ⟨ext⟩ := letterCrossExtract_of_kind hX hp hn hS hK hCyl hP c hc hr hblk hL hlink hgp hin
  exact letterCrossSetup_of_ext hS hCyl hn hc _ _ _ _ _ (fun j => hP.1 _) (fun j => hP.1 _)
    (fun j => j.elim0) (fun k => hP.1 _) (letterCross_all_disj hP hblk hgp hin)
    (letterCross_all_cyc hP hblk hgp hin) L
    (fun t : Fin (letterCrossSel blk).length => P (letterCrossSel blk)[t])
    (letterCross_L_path hL hlink) (letterCross_P_in_crop hL hlink hblk)
    (letterCross_P_disj hlink) ext

end Exists

end

end MinorDecomp
