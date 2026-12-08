module

public import MinorDecomp.Nest.Lemma107LetterHandleIn
public import MinorDecomp.Nest.Lemma107LetterHandleRect
public import MinorDecomp.Nest.Lemma107LetterHandleCyc
public import MinorDecomp.Nest.Lemma107LetterCrossSetup
import all MinorDecomp.Nest.Lemma107PlanarTop
import MinorDecomp.Wram.FastArithHook

/-!
# The pieces of a handle band exist

Lemma 10.7 (`lem:band-step`) of M. Hajiaghayi and M. JafariRaviz, *Graph Minor
Decomposition in Almost-Linear Time* (version of November 27, 2026) builds the sphere of a handle
from a few pieces: the restriction at the cycle `C_g` with the two strips of paths, the two
rectangles kept from the strips, the level cycles, and the three maps (the annulus outside `C_g` and
the two rectangles) with every cell refined. Here we show that these pieces exist for the input of
Lemma 10.7 (`letterHandleSetup`).

The restricted graph and the two strips come from `runLetterHandle`, the rectangles and the facts on
the radial paths from `letterHandle_prep`, the level cycles from `letterHandleCycles_exists`, and
the refined maps from `letterRefineAnnulus_sides` and `letterRefineRect`.
-/

namespace MinorDecomp

@[expose] public section

/-- The selected radial paths of a handle, in the order of `letterHandleAll`, form a sublist of all
the radial paths. -/
theorem letterHandle_sel_sublist {mP n g : ℕ} (radX₀ radY₀ : Fin 2 → Fin mP → Path)
    (radG : Fin g → Path) {sel : Fin 2 → Fin (8 * n) → Fin mP}
    (hsel : ∀ φ, StrictMono (sel φ)) :
    (letterHandleAll (fun φ k => radX₀ φ (sel φ k)) (fun φ k => radY₀ φ (sel φ k)) radG).Sublist
      (letterHandleAll radX₀ radY₀ radG) :=
  ((((sublist_ofFn_strictMono (sel 0) (hsel 0) (radX₀ 0)).append
    (sublist_ofFn_strictMono (sel 1) (hsel 1) (radX₀ 1))).append
    (List.reverse_sublist.mpr (sublist_ofFn_strictMono (sel 0) (hsel 0) (radY₀ 0)))).append
    (List.reverse_sublist.mpr (sublist_ofFn_strictMono (sel 1) (hsel 1) (radY₀ 1)))).append
    (List.Sublist.refl _)

section Exists

variable {S : Society} {R : Rendition} {T : TracedMap S R} {hR : R.IsRendition S}
  {arcChoice : Fin R.cells.length → Bool} {s : ℕ} {hs : 0 < s} {C : Fin s → Cycle}
  {hN : T.IsNest hR C}

set_option maxHeartbeats 1000000 in
/-- **The level cycles of a handle band for a given restriction and given rectangles**. The
restricted graph with its two strips `ext` and the rectangles with the facts on the radial paths
`prep` are given. This is `letterHandleCycles_exists` on the selected radial paths and the paths of
the two strips. With given refined maps `msA` and `msR`, the pieces of the band are then
`⟨ext, prep, cyc, msA, msR, …⟩ : LetterHandleSetup …`, made of exactly the given objects. -/
theorem letterHandleCycles_of_prep (hS : S.IsValid) (hCyl : R.IsCylindrical)
    {p n c : ℕ} (hn : 10 ≤ n) (hc_room : c + wallBandStepD p * n < s)
    {mP g : ℕ} (P_paths : Fin 2 → Fin mP → Path) (radX₀ radY₀ : Fin 2 → Fin mP → Path)
    (radG : Fin g → Path)
    (hX_orth : ∀ φ (i : Fin mP), T.IsOrthogonal arcChoice hs
      (fun m => T.fullTrace hR (hN.grounded m) (hN.avoids_center m)) C (radX₀ φ i))
    (hY_orth : ∀ φ (i : Fin mP), T.IsOrthogonal arcChoice hs
      (fun m => T.fullTrace hR (hN.grounded m) (hN.avoids_center m)) C (radY₀ φ i))
    (hG_orth : ∀ j : Fin g, T.IsOrthogonal arcChoice hs
      (fun m => T.fullTrace hR (hN.grounded m) (hN.avoids_center m)) C (radG j))
    (hAll_disj : ∀ a b : Fin (letterHandleAll radX₀ radY₀ radG).length, a ≠ b →
      Disjoint {v | v ∈ (letterHandleAll radX₀ radY₀ radG)[a].verts}
        {v | v ∈ (letterHandleAll radX₀ radY₀ radG)[b].verts})
    (hAll_cyc : CyclicSublist ((letterHandleAll radX₀ radY₀ radG).map Path.first) S.sites)
    (hP_disj : ∀ φ ψ (i j : Fin mP), (φ ≠ ψ ∨ i ≠ j) →
      Disjoint {v | v ∈ (P_paths φ i).verts} {v | v ∈ (P_paths ψ j).verts})
    (ext : LetterHandleExtract T hR arcChoice hn hs hN hc_room P_paths radX₀ radY₀ radG)
    (prep : LetterHandlePrep T hR arcChoice hn hs hN hc_room P_paths radX₀ radY₀ radG ext) :
    Nonempty (LetterHandleCycles T hR arcChoice hn hN (bandStep_g_room hn hc_room) ext.rc
      (fun φ k => radX₀ φ (ext.sel φ k)) (fun φ k => radY₀ φ (ext.sel φ k))
      (fun φ k => ext.bX0 φ (ext.sel φ k)) (fun φ k => ext.bY0 φ (ext.sel φ k))
      (fun φ k => ext.hbX0 φ (ext.sel φ k)) (fun φ k => ext.hbY0 φ (ext.sel φ k))
      (fun φ k => ext.rc.emb.pushPath ((ext.st φ).rails k))
      (fun φ => ext.rc.emb.eEmb '' (prep.rect φ).E_rect) radG) := by
  have hsub := letterHandle_sel_sublist radX₀ radY₀ radG ext.hsel_mono
  exact letterHandleCycles_exists T hS hR hCyl arcChoice hn hs hN
    (bandStep_g_room hn hc_room) ext.rc (fun φ k => radX₀ φ (ext.sel φ k))
    (fun φ k => radY₀ φ (ext.sel φ k))
    (fun φ k => hX_orth φ (ext.sel φ k)) (fun φ k => hY_orth φ (ext.sel φ k))
    (fun φ k => ext.bX0 φ (ext.sel φ k)) (fun φ k => ext.bY0 φ (ext.sel φ k))
    (fun φ k => ext.hbX0 φ (ext.sel φ k)) (fun φ k => ext.hbY0 φ (ext.sel φ k))
    (fun φ k => ext.hbX0_Cg φ (ext.sel φ k)) (fun φ k => ext.hbY0_Cg φ (ext.sel φ k))
    (fun φ => ext.rc.emb.eEmb '' (prep.rect φ).E_rect) prep.hbx_E prep.hby_E
    (fun φ k => (ext.st φ).rails k) ext.hst_paths ext.hst_proper
    (letterHandle_rail_first ext) (letterHandle_rail_last ext)
    (fun φ k hk1 hk2 e he => by
      obtain ⟨e0, he0, rfl⟩ := List.mem_map.mp he
      exact ⟨e0, (prep.rect φ).hrails_E k hk1 hk2 e0 he0, rfl⟩)
    prep.hbx_disj_self prep.hby_disj_self
    (fun φ ψ k₁ k₂ hk => Set.disjoint_left.mpr fun v hv1 hv2 =>
      Set.disjoint_left.mp (hP_disj φ ψ (ext.sel φ k₁) (ext.sel ψ k₂) (by
          by_cases hφ : φ = ψ
          · subst hφ
            exact Or.inr fun h =>
              hk.resolve_left (fun h' => h' rfl) ((ext.hsel_mono φ).injective h)
          · exact Or.inl hφ))
        ((prep.hfull_verts φ k₁ v).mp hv1) ((prep.hfull_verts ψ k₂ v).mp hv2))
    radG hG_orth (letterDisj_of_sublist hsub hAll_disj)
    (by
      obtain ⟨r, hr⟩ := hAll_cyc
      exact ⟨r, (hsub.map Path.first).trans hr⟩)

set_option maxHeartbeats 1000000 in
/-- **The pieces of a handle band exist once the restricted graph and the strips exist.** The
rectangles and the facts on the radial paths come from `letterHandle_prep`, the level cycles from
`letterHandleCycles_of_prep`, and the refined maps from `letterRefineAnnulus_sides` and
`letterRefineRect`. -/
theorem letterHandleSetup_of_run (hS : S.IsValid) (hCyl : R.IsCylindrical)
    {p n c : ℕ} (hn : 10 ≤ n) (hc_room : c + wallBandStepD p * n < s)
    {mP g kR : ℕ} (P_paths : Fin 2 → Fin mP → Path) (radX₀ radY₀ : Fin 2 → Fin mP → Path)
    (radG : Fin g → Path)
    (hX_orth : ∀ φ (i : Fin mP), T.IsOrthogonal arcChoice hs
      (fun m => T.fullTrace hR (hN.grounded m) (hN.avoids_center m)) C (radX₀ φ i))
    (hY_orth : ∀ φ (i : Fin mP), T.IsOrthogonal arcChoice hs
      (fun m => T.fullTrace hR (hN.grounded m) (hN.avoids_center m)) C (radY₀ φ i))
    (hG_orth : ∀ j : Fin g, T.IsOrthogonal arcChoice hs
      (fun m => T.fullTrace hR (hN.grounded m) (hN.avoids_center m)) C (radG j))
    (hAll_disj : ∀ a b : Fin (letterHandleAll radX₀ radY₀ radG).length, a ≠ b →
      Disjoint {v | v ∈ (letterHandleAll radX₀ radY₀ radG)[a].verts}
        {v | v ∈ (letterHandleAll radX₀ radY₀ radG)[b].verts})
    (hAll_cyc : CyclicSublist ((letterHandleAll radX₀ radY₀ radG).map Path.first) S.sites)
    (L_crop : List Path) (R_crop : Fin kR → Path)
    (hL_path : ∀ q ∈ L_crop, q.IsPathIn S.graph {v | v < S.graph.n} {e | e < S.graph.m})
    (hP_in_crop : ∀ φ (i : Fin mP), P_paths φ i ∈ L_crop ∧
      ∃ a b : Fin kR, a ≠ b ∧ R_crop a = radX₀ φ i ∧ R_crop b = radY₀ φ i ∧
        (P_paths φ i).first = (radX₀ φ i).first ∧ (P_paths φ i).last = (radY₀ φ i).first)
    (hP_disj : ∀ φ ψ (i j : Fin mP), (φ ≠ ψ ∨ i ≠ j) →
      Disjoint {v | v ∈ (P_paths φ i).verts} {v | v ∈ (P_paths ψ j).verts})
    (run : LetterHandleRun T hR arcChoice hn hs hN hc_room P_paths radX₀ radY₀ radG) :
    Nonempty (LetterHandleSetup T hR arcChoice hn hs hN hc_room P_paths radX₀ radY₀ radG) := by
  obtain ⟨prep⟩ := letterHandle_prep hCyl hX_orth hY_orth hAll_disj L_crop R_crop hL_path
    hP_in_crop hP_disj run
  obtain ⟨cyc⟩ := letterHandleCycles_of_prep hS hCyl hn hc_room P_paths radX₀ radY₀ radG hX_orth
    hY_orth hG_orth hAll_disj hAll_cyc hP_disj run.toLetterHandleExtract prep
  let ext := run.toLetterHandleExtract
  obtain ⟨msA, hmsA⟩ := letterRefineAnnulus_sides ext.rc
  have hmsR := fun φ => letterRefineRect ext.rc (prep.rect φ)
  exact ⟨⟨ext, prep, cyc, msA, fun φ => (hmsR φ).some, hS, hCyl, hX_orth, hY_orth, hG_orth,
    hAll_disj, hP_disj, hmsA⟩⟩

end Exists

set_option maxHeartbeats 1000000 in
/-- **The pieces of a handle band exist** (`LetterHandleSetupStatement`, Lemma 10.7). The restricted
graph and the two strips come from `runLetterHandle` on the input of Lemma 10.7: the paths of the
two families are the paths of the linkage, and the restriction of the linkage is cut along its
boundary radial paths (`letterHandleSel`). The rest comes from `letterHandleSetup_of_run`. -/
theorem letterHandleSetup : LetterHandleSetupStatement := by
  intro p n hp hn S hS hK R T hR hCyl arcChoice s hs C hN K P hP c hc r hr blk hblk L hL hlink
    g gp hgp hin
  have hR_disj : ∀ a b : Fin (letterHandleSel blk).length, a ≠ b →
      Disjoint {v | v ∈ (P (letterHandleSel blk)[a]).verts}
        {v | v ∈ (P (letterHandleSel blk)[b]).verts} := by
    intro a b hab
    refine hP.2.1 _ _ fun h => hab (Fin.ext ?_)
    exact (List.Nodup.getElem_inj_iff (letterHandleSel_nodup blk hblk)).mp h
  obtain ⟨run⟩ := runLetterHandle T hS hR hCyl arcChoice hp hn hs hN hc hK hr
    (fun φ (j : Fin r) => L.getD (φ.1 * r + j.1) ⟨[], []⟩)
    (fun φ j => P (letterHBlkX blk φ j)) (fun φ j => P (letterHBlkY blk φ j))
    (fun k => P (gp k)) (fun _ _ => hP.1 _) (fun _ _ => hP.1 _) (fun _ => hP.1 _)
    (letterHandle_all_disj hP hblk hgp hin) (letterHandle_all_cyc hP hblk hgp hin) L
    (fun t : Fin (letterHandleSel blk).length => P (letterHandleSel blk)[t])
    (letterHandle_L_path hL hlink) (letterHandle_L_disj' hL hlink) (fun _ => hP.1 _) hR_disj
    (letterHandle_cot hlink) (fun φ => letterHandle_P_in_crop hL hlink hblk φ)
    (letterHandle_P_disj hlink)
  exact letterHandleSetup_of_run hS hCyl hn hc _ _ _ _ (fun _ _ => hP.1 _) (fun _ _ => hP.1 _)
    (fun _ => hP.1 _) (letterHandle_all_disj hP hblk hgp hin)
    (letterHandle_all_cyc hP hblk hgp hin) L _ (letterHandle_L_path hL hlink)
    (fun φ => letterHandle_P_in_crop hL hlink hblk φ) (letterHandle_P_disj hlink) run

end

end MinorDecomp
