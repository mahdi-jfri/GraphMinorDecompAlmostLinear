module

public import MinorDecomp.Nest.Lemma107PlanarCrop
public import MinorDecomp.Nest.PlanarCyclesMixed
public import MinorDecomp.Nest.Lemma107PlanarMerge
import Mathlib.Data.List.GetD
import Mathlib.Data.List.OfFn
import Mathlib.Data.List.Rotate
import MinorDecomp.Wram.FastArithHook

/-!
# Unconditional Planar Band Step (`AA^R`, Lemma 10.7)

Combines Stage 1 (`runPlanarStripExtract_full` in `Lemma107PlanarCrop`), rectangle cutting
(`cutDrawnStripToRect`), mixed-band refinement/pasting,
nested cycle construction (`buildPlanarFaceCycles_mixed`), and tracing/coloring
(`tracePlanarFaceCycles_mixed`) into `PlanarBandStepOutput`.
-/

namespace MinorDecomp

public section

/-- Output of the unconditional planar band step (`AA^R`, Lemma 10.7): packages the cycle
restriction `rc` at `g = c + lemma106L p + 1`, deletions `Z1 = rc.emb.vEmb '' Z_g` of size
`≤ lemma106A p`, retained rectangle `rect`, refined mixed band `rbm`, nested cycles `D1, D2` with
their traces `Γ1, Γ2`, trimmed gap radial paths `fg1, fg2`, middle-path disjointness, and guard
avoidance of `rect`. -/
structure PlanarBandStepOutput {S : Society} {R : Rendition} (T : TracedMap S R)
    (hR : R.IsRendition S) (arcChoice : Fin R.cells.length → Bool)
    {s p n c : ℕ} (hn : 10 ≤ n) (hs : 0 < s) {C : Fin s → Cycle} (hN : T.IsNest hR C)
    (hc_room : c + wallBandStepD p * n < s)
    {mP g1 g2 : ℕ} (P_paths : Fin mP → Path) (radX₀ radY₀ : Fin mP → Path)
    (radG1 : Fin g1 → Path) (radG2 : Fin g2 → Path)
    (guards : List Path) where
  rc : RingCropData T hR arcChoice hN ⟨c + Wall.lemma106L p + 1, bandStep_g_lt hn hc_room⟩
  Z_g : Finset ℕ
  Z1 : Finset ℕ
  hZ1_eq : Z1 = Z_g.image rc.emb.vEmb
  hZ1_card : Z1.card ≤ Wall.lemma106A p
  hZ1_sub : ∀ z ∈ Z1, z < S.graph.n ∧ z ∉ S.sites
  hZ_g_lt : ∀ z ∈ Z_g, z < rc.S_g.graph.n ∧ z ∉ rc.S_g.sites
  hZ1_miss_rpen : ∀ z ∈ Z1,
    z ∉ (C ⟨c + 1 + (p + 17), bandStep_rpen_lt hn hc_room⟩).verts ∧
    z ∉ (T.outerSubgraph arcChoice
      (T.fullTrace hR (hN.grounded ⟨c + 1 + (p + 17), bandStep_rpen_lt hn hc_room⟩)
        (hN.avoids_center ⟨c + 1 + (p + 17), bandStep_rpen_lt hn hc_room⟩))).verts
  hZ1_miss_Og : ∀ z ∈ Z1, z ∉ (T.outerSubgraph arcChoice rc.Γ_g).verts
  sel : Fin (8 * n) → Fin mP
  hsel_mono : StrictMono sel
  st : DrawnIsolatedStrip rc.S_g Z_g (8 * n) (bandStep_8n_ge2 hn)
  rect : RetainedRectData rc.S_g Z_g (8 * n) (bandStep_8n_ge4 hn) st
  inG1 : List ℕ
  inG2 : List ℕ
  shift : ℕ
  hrot : rc.Ω_g.rotate shift =
    [rc.emb.vEmb rect.x1] ++ rect.inX.map rc.emb.vEmb ++ [rc.emb.vEmb rect.xR] ++ inG1 ++
    [rc.emb.vEmb rect.yR] ++ rect.inY.map rc.emb.vEmb ++ [rc.emb.vEmb rect.y1] ++ inG2
  rbm : RefinedPlanarBandMixed T hR arcChoice hN ⟨c + Wall.lemma106L p + 1, bandStep_g_lt hn hc_room⟩
    rc (bandStep_8n_ge4 hn) rect inG1 inG2
  bx : Fin (8 * n) → ℕ
  by_ : Fin (8 * n) → ℕ
  hbx : ∀ k, bx k + 1 < (radX₀ (sel k)).verts.length
  hby : ∀ k, by_ k + 1 < (radY₀ (sel k)).verts.length
  fullRail : Fin (8 * n) → Path
  hfull_eq : ∀ k, fullRail k =
    (((radX₀ (sel k)).subpath 0 (bx k)).append (rc.emb.pushPath (st.rails k))).append
      ((radY₀ (sel k)).subpath 0 (by_ k)).reverse
  hfull_verts : ∀ k, ∀ v, v ∈ (fullRail k).verts ↔ v ∈ (P_paths (sel k)).verts
  hfull_miss_Z1 : ∀ k, ∀ v ∈ (P_paths (sel k)).verts, v ∉ Z1
  hmid_in_rect : ∀ m : Fin n,
    (∀ v ∈ (rc.emb.pushPath (st.rails ⟨3 * n + 4 + m.1, by omega⟩)).verts, v ∈ rc.emb.vEmb '' rect.V_rect) ∧
    (∀ e ∈ (rc.emb.pushPath (st.rails ⟨3 * n + 4 + m.1, by omega⟩)).edges, e ∈ rc.emb.eEmb '' rect.E_rect)
  hmid_verts_or : ∀ m : Fin n, ∀ v ∈ (P_paths (sel ⟨3 * n + 4 + m.1, by omega⟩)).verts,
    v ∈ (T.outerSubgraph arcChoice rc.Γ_g).verts ∨ v ∈ rc.emb.vEmb '' rect.V_rect
  hguards_miss_rect : ∀ q ∈ guards,
    (∀ v ∈ q.verts, v ∉ rc.emb.vEmb '' rect.V_rect) ∧
    (∀ e ∈ q.edges, e ∉ rc.emb.eEmb '' rect.E_rect)
  D1 : Fin (3 * n + 2) → Cycle
  D2 : Fin (3 * n + 2) → Cycle
  Γ1 : Fin (3 * n + 2) → List (Fin rbm.rb.M_ref.F)
  Γ2 : Fin (3 * n + 2) → List (Fin rbm.rb.M_ref.F)
  fg1 : Fin g1 → ℕ
  fg2 : Fin g2 → ℕ
  hfg1 : ∀ j, fg1 j < (radG1 j).verts.length
  hfg2 : ∀ j, fg2 j < (radG2 j).verts.length
  hG1_inG1 : ∀ j : Fin g1, (radG1 j).verts[fg1 j]'(hfg1 j) ∈ inG1
  hG2_inG2 : ∀ j : Fin g2, (radG2 j).verts[fg2 j]'(hfg2 j) ∈ inG2
  hG1_mem_inG1 : ∀ j : Fin g1, ∀ v ∈ (radG1 j).verts, v ∈ rc.Ω_g → v ∈ inG1
  hG2_mem_inG2 : ∀ j : Fin g2, ∀ v ∈ (radG2 j).verts, v ∈ rc.Ω_g → v ∈ inG2
  hD_cyc : ∀ i : Fin (3 * n + 2), (D1 i).IsCycleIn S.graph ∧ (D2 i).IsCycleIn S.graph
  hD_E : ∀ i : Fin (3 * n + 2),
    (∀ e ∈ (D1 i).edges, e ∈ (T.outerSubgraph arcChoice rc.Γ_g).edges ∨ e ∈ rc.emb.eEmb '' rect.E_rect) ∧
    (∀ e ∈ (D2 i).edges, e ∈ (T.outerSubgraph arcChoice rc.Γ_g).edges ∨ e ∈ rc.emb.eEmb '' rect.E_rect)
  hD_parts : ∀ i : Fin (3 * n + 2),
    (∀ v ∈ (D1 i).verts, v ∈ (C ⟨(c + Wall.lemma106L p + 1) + 1 + i.1, planarMergeRingLt i.2 (bandStep_g_room hn hc_room)⟩).verts ∨
      v ∈ (P_paths (sel ⟨8 * n - 3 - i.1, by omega⟩)).verts) ∧
    (∀ v ∈ (D2 i).verts, v ∈ (C ⟨(c + Wall.lemma106L p + 1) + 1 + i.1, planarMergeRingLt i.2 (bandStep_g_room hn hc_room)⟩).verts ∨
      v ∈ (P_paths (sel ⟨2 + i.1, by omega⟩)).verts)
  hD_enc : ∀ i : Fin (3 * n + 2),
    let r_next : Fin s := ⟨(c + Wall.lemma106L p + 1) + 2 + i.1, by have := bandStep_g_room hn hc_room; omega⟩
    (∀ v ∈ (D1 i).verts, v ∈ (T.innerSubgraph arcChoice (T.fullTrace hR (hN.grounded r_next) (hN.avoids_center r_next))).verts) ∧
    (∀ v ∈ (D2 i).verts, v ∈ (T.innerSubgraph arcChoice (T.fullTrace hR (hN.grounded r_next) (hN.avoids_center r_next))).verts)
  hD_disj : ∀ i j : Fin (3 * n + 2), i ≠ j →
    Disjoint {v | v ∈ (D1 i).verts} {v | v ∈ (D1 j).verts} ∧
    Disjoint {v | v ∈ (D2 i).verts} {v | v ∈ (D2 j).verts}
  hD12_disj : ∀ i j : Fin (3 * n + 2), Disjoint {v | v ∈ (D1 i).verts} {v | v ∈ (D2 j).verts}
  hmid_D : ∀ m : Fin n, ∀ i : Fin (3 * n + 2),
    Disjoint {v | v ∈ (P_paths (sel ⟨3 * n + 4 + m.1, by omega⟩)).verts} {v | v ∈ (D1 i).verts} ∧
    Disjoint {v | v ∈ (P_paths (sel ⟨3 * n + 4 + m.1, by omega⟩)).verts} {v | v ∈ (D2 i).verts}
  hmid_G : ∀ m : Fin n,
    (∀ j : Fin g1, Disjoint {v | v ∈ (P_paths (sel ⟨3 * n + 4 + m.1, by omega⟩)).verts}
      {v | v ∈ ((radG1 j).subpath 0 (fg1 j)).verts}) ∧
    (∀ j : Fin g2, Disjoint {v | v ∈ (P_paths (sel ⟨3 * n + 4 + m.1, by omega⟩)).verts}
      {v | v ∈ ((radG2 j).subpath 0 (fg2 j)).verts})
  hG1_trim : ∀ j : Fin g1,
    let Pout := (radG1 j).subpath 0 (fg1 j)
    (radG1 j).verts[fg1 j]'(hfg1 j) ∈ rc.Ω_g ∧
    (radG1 j).verts[fg1 j]'(hfg1 j) ∈ (C ⟨c + Wall.lemma106L p + 1, bandStep_g_lt hn hc_room⟩).verts ∧
    (∀ t (ht : t < fg1 j), (radG1 j).verts[t]'(Nat.lt_trans ht (hfg1 j)) ∉ rc.Ω_g) ∧
    Pout.IsPathIn S.graph (T.outerSubgraph arcChoice rc.Γ_g).verts (T.outerSubgraph arcChoice rc.Γ_g).edges ∧
    (∀ i : Fin (3 * n + 2),
      IsOrthogonalToCycle Pout (D1 i) ∧
      (∀ v, (v ∈ Pout.verts ∧ v ∈ (D1 i).verts) ↔
        (v ∈ (radG1 j).verts ∧ v ∈ (C ⟨(c + Wall.lemma106L p + 1) + 1 + i.1, planarMergeRingLt i.2 (bandStep_g_room hn hc_room)⟩).verts)) ∧
      Disjoint {v | v ∈ Pout.verts} {v | v ∈ (D2 i).verts})
  hG2_trim : ∀ j : Fin g2,
    let Pout := (radG2 j).subpath 0 (fg2 j)
    (radG2 j).verts[fg2 j]'(hfg2 j) ∈ rc.Ω_g ∧
    (radG2 j).verts[fg2 j]'(hfg2 j) ∈ (C ⟨c + Wall.lemma106L p + 1, bandStep_g_lt hn hc_room⟩).verts ∧
    (∀ t (ht : t < fg2 j), (radG2 j).verts[t]'(Nat.lt_trans ht (hfg2 j)) ∉ rc.Ω_g) ∧
    Pout.IsPathIn S.graph (T.outerSubgraph arcChoice rc.Γ_g).verts (T.outerSubgraph arcChoice rc.Γ_g).edges ∧
    (∀ i : Fin (3 * n + 2),
      IsOrthogonalToCycle Pout (D2 i) ∧
      (∀ v, (v ∈ Pout.verts ∧ v ∈ (D2 i).verts) ↔
        (v ∈ (radG2 j).verts ∧ v ∈ (C ⟨(c + Wall.lemma106L p + 1) + 1 + i.1, planarMergeRingLt i.2 (bandStep_g_room hn hc_room)⟩).verts)) ∧
      Disjoint {v | v ∈ Pout.verts} {v | v ∈ (D1 i).verts})
  hΓ_props : ∀ i : Fin (3 * n + 2),
    rbm.rb.M_ref.IsCycle (Γ1 i) ∧ rbm.rb.M_ref.IsCycle (Γ2 i) ∧
    (∀ c ∈ Γ1 i, ¬ rbm.rb.M_ref.SameFace rbm.rb.outer_ref c ∧ ¬ rbm.rb.M_ref.SameFace rbm.rb.f_open₁ c ∧ ¬ rbm.rb.M_ref.SameFace rbm.rb.f_open₂ c) ∧
    (∀ c ∈ Γ2 i, ¬ rbm.rb.M_ref.SameFace rbm.rb.outer_ref c ∧ ¬ rbm.rb.M_ref.SameFace rbm.rb.f_open₁ c ∧ ¬ rbm.rb.M_ref.SameFace rbm.rb.f_open₂ c) ∧
    (∀ c ∈ Γ1 i, (∃ v ∈ (D1 i).verts, rbm.rb.M_ref.lab c = some v) ∧ (∃ v ∈ (D1 i).verts, rbm.rb.M_ref.lab (rbm.rb.M_ref.t0 c) = some v)) ∧
    (∀ c ∈ Γ2 i, (∃ v ∈ (D2 i).verts, rbm.rb.M_ref.lab c = some v) ∧ (∃ v ∈ (D2 i).verts, rbm.rb.M_ref.lab (rbm.rb.M_ref.t0 c) = some v)) ∧
    (∀ v, (∃ c ∈ Γ1 i, rbm.rb.M_ref.lab c = some v) ↔ v ∈ (D1 i).verts ∧ rbm.rb.M_ref.IsNode v) ∧
    (∀ v, (∃ c ∈ Γ2 i, rbm.rb.M_ref.lab c = some v) ↔ v ∈ (D2 i).verts ∧ rbm.rb.M_ref.IsNode v)
  hΓ_len4 : ∀ i : Fin (3 * n + 2), 4 ≤ (Γ1 i).length ∧ 4 ≤ (Γ2 i).length
  hsep : ∀ i : Fin (3 * n + 2),
    rbm.rb.M_ref.SameFaceSide (Γ1 i) rbm.rb.outer_ref rbm.rb.f_open₂ ∧
    ¬ rbm.rb.M_ref.SameFaceSide (Γ1 i) rbm.rb.f_open₁ rbm.rb.outer_ref ∧
    rbm.rb.M_ref.SameFaceSide (Γ2 i) rbm.rb.outer_ref rbm.rb.f_open₁ ∧
    ¬ rbm.rb.M_ref.SameFaceSide (Γ2 i) rbm.rb.f_open₂ rbm.rb.outer_ref
  hnest : ∀ i j : Fin (3 * n + 2), i < j →
    (∀ z : Fin rbm.rb.M_ref.F, rbm.rb.M_ref.SameFaceSide (Γ1 i) z rbm.rb.f_open₁ → rbm.rb.M_ref.SameFaceSide (Γ1 j) z rbm.rb.f_open₁) ∧
    (∀ z : Fin rbm.rb.M_ref.F, rbm.rb.M_ref.SameFaceSide (Γ2 i) z rbm.rb.f_open₂ → rbm.rb.M_ref.SameFaceSide (Γ2 j) z rbm.rb.f_open₂)
  hmutual : ∀ i j : Fin (3 * n + 2),
    (∀ z : Fin rbm.rb.M_ref.F, rbm.rb.M_ref.SameFaceSide (Γ2 j) z rbm.rb.f_open₂ →
      rbm.rb.M_ref.SameFaceSide (Γ1 i) z rbm.rb.outer_ref ∧ ¬ rbm.rb.M_ref.SameFaceSide (Γ1 i) z rbm.rb.f_open₁) ∧
    (∀ z : Fin rbm.rb.M_ref.F, rbm.rb.M_ref.SameFaceSide (Γ1 i) z rbm.rb.f_open₁ →
      rbm.rb.M_ref.SameFaceSide (Γ2 j) z rbm.rb.outer_ref ∧ ¬ rbm.rb.M_ref.SameFaceSide (Γ2 j) z rbm.rb.f_open₂)
  hG_ord : ∀ i : Fin (3 * n + 2),
    (∀ w : Fin g1 → ℕ, (∀ j, w j ∈ ((radG1 j).subpath 0 (fg1 j)).verts ∧ w j ∈ (D1 i).verts ∧ rbm.rb.M_ref.IsNode (w j)) →
      (List.ofFn w).Sublist ((Γ1 i).map fun c => (rbm.rb.M_ref.lab c).getD 0)) ∧
    (∀ w : Fin g2 → ℕ, (∀ j, w j ∈ ((radG2 j).subpath 0 (fg2 j)).verts ∧ w j ∈ (D2 i).verts ∧ rbm.rb.M_ref.IsNode (w j)) →
      (List.ofFn w).reverse.Sublist ((Γ2 i).map fun c => (rbm.rb.M_ref.lab c).getD 0))
  hpieces : ∀ i : Fin (3 * n + 2),
    PieceChordMatch S.graph rbm.rb.M_ref rbm.rb.surfCells rbm.rb.surfRefs (D1 i) (Γ1 i) ∧
    PieceChordMatch S.graph rbm.rb.M_ref rbm.rb.surfCells rbm.rb.surfRefs (D2 i) (Γ2 i)

end

/-! ## Stage 2 helpers: retained rectangle, boundary split, and radial-prefix properties -/

public structure PlanarRectPrep {S : Society} {R : Rendition} (T : TracedMap S R)
    (hR : R.IsRendition S) (arcChoice : Fin R.cells.length → Bool)
    {s p n c : ℕ} (hn : 10 ≤ n) (hs : 0 < s) {C : Fin s → Cycle} (hN : T.IsNest hR C)
    (hc_room : c + wallBandStepD p * n < s)
    {mP g1 g2 kR : ℕ} (P_paths : Fin mP → Path) (radX₀ radY₀ : Fin mP → Path)
    (radG1 : Fin g1 → Path) (radG2 : Fin g2 → Path)
    (R_crop : Fin kR → Path) (guards : List Path)
    (ext : PlanarStripExtract T hR arcChoice hn hs hN hc_room P_paths radX₀ radY₀ radG1 radG2 R_crop guards) where
  rect : RetainedRectData ext.rc.S_g ext.Z_g (8 * n) (bandStep_8n_ge4 hn) ext.st
  inG1 : List ℕ
  inG2 : List ℕ
  shift : ℕ
  hrot : ext.rc.Ω_g.rotate shift =
    [ext.rc.emb.vEmb rect.x1] ++ rect.inX.map ext.rc.emb.vEmb ++ [ext.rc.emb.vEmb rect.xR] ++ inG1 ++
    [ext.rc.emb.vEmb rect.yR] ++ rect.inY.map ext.rc.emb.vEmb ++ [ext.rc.emb.vEmb rect.y1] ++ inG2
  hZ1_card : (ext.Z_g.image ext.rc.emb.vEmb).card ≤ Wall.lemma106A p
  hZ1_sub : ∀ z ∈ ext.Z_g.image ext.rc.emb.vEmb, z < S.graph.n ∧ z ∉ S.sites
  hZ1_miss_Og : ∀ z ∈ ext.Z_g.image ext.rc.emb.vEmb, z ∉ (T.outerSubgraph arcChoice ext.rc.Γ_g).verts
  hZ1_miss_rpen : ∀ z ∈ ext.Z_g.image ext.rc.emb.vEmb,
    z ∉ (C ⟨c + 1 + (p + 17), bandStep_rpen_lt hn hc_room⟩).verts ∧
    z ∉ (T.outerSubgraph arcChoice
      (T.fullTrace hR (hN.grounded ⟨c + 1 + (p + 17), bandStep_rpen_lt hn hc_room⟩)
        (hN.avoids_center ⟨c + 1 + (p + 17), bandStep_rpen_lt hn hc_room⟩))).verts
  hY'_seg_fwd : Wall.IsSegmentList ext.rc.S_g.sites ext.st.Y'
  hbx_Ω_inX : ∀ k : Fin (8 * n), 2 ≤ k.1 → k.1 ≤ 8 * n - 3 →
    ∀ v ∈ ((radX₀ (ext.sel k)).subpath 0 (ext.bX0 (ext.sel k))).verts, v ∈ ext.rc.Ω_g →
      v ∈ rect.inX.map ext.rc.emb.vEmb
  hby_Ω_inY : ∀ k : Fin (8 * n), 2 ≤ k.1 → k.1 ≤ 8 * n - 3 →
    ∀ v ∈ ((radY₀ (ext.sel k)).subpath 0 (ext.bY0 (ext.sel k))).verts, v ∈ ext.rc.Ω_g →
      v ∈ rect.inY.map ext.rc.emb.vEmb
  hfull_verts : ∀ k : Fin (8 * n), ∀ v,
    v ∈ ((((radX₀ (ext.sel k)).subpath 0 (ext.bX0 (ext.sel k))).append (ext.rc.emb.pushPath (ext.st.rails k))).append
      ((radY₀ (ext.sel k)).subpath 0 (ext.bY0 (ext.sel k))).reverse).verts ↔
    v ∈ (P_paths (ext.sel k)).verts
  hbx_disj_self : ∀ k : Fin (8 * n),
    ∀ v ∈ ((radX₀ (ext.sel k)).subpath 0 (ext.bX0 (ext.sel k))).verts,
    v ∈ (ext.rc.emb.pushPath (ext.st.rails k)).verts →
    v = (radX₀ (ext.sel k)).verts[ext.bX0 (ext.sel k)]'(Nat.lt_of_succ_lt (ext.hbX0 (ext.sel k)))
  hby_disj_self : ∀ k : Fin (8 * n),
    ∀ v ∈ ((radY₀ (ext.sel k)).subpath 0 (ext.bY0 (ext.sel k))).verts,
    v ∈ (ext.rc.emb.pushPath (ext.st.rails k)).verts →
    v = (radY₀ (ext.sel k)).verts[ext.bY0 (ext.sel k)]'(Nat.lt_of_succ_lt (ext.hbY0 (ext.sel k)))
  hbx_E : ∀ k : Fin (8 * n), 2 ≤ k.1 → k.1 ≤ 8 * n - 3 →
    ∀ e ∈ ((radX₀ (ext.sel k)).subpath 0 (ext.bX0 (ext.sel k))).edges,
    e ∈ (T.outerSubgraph arcChoice ext.rc.Γ_g).edges ∨ e ∈ ext.rc.emb.eEmb '' rect.E_rect
  hby_E : ∀ k : Fin (8 * n), 2 ≤ k.1 → k.1 ≤ 8 * n - 3 →
    ∀ e ∈ ((radY₀ (ext.sel k)).subpath 0 (ext.bY0 (ext.sel k))).edges,
    e ∈ (T.outerSubgraph arcChoice ext.rc.Γ_g).edges ∨ e ∈ ext.rc.emb.eEmb '' rect.E_rect
  tXR : ℕ
  tYR : ℕ
  tXM : ℕ
  tYM : ℕ
  tX0 : ℕ
  tY0 : ℕ
  tX1 : ℕ
  tY1 : ℕ
  htXR_le : tXR ≤ ext.bX0 (ext.sel ⟨8 * n - 2, by omega⟩)
  htYR_le : tYR ≤ ext.bY0 (ext.sel ⟨8 * n - 2, by omega⟩)
  htXM_le : tXM ≤ ext.bX0 (ext.sel ⟨8 * n - 1, by omega⟩)
  htYM_le : tYM ≤ ext.bY0 (ext.sel ⟨8 * n - 1, by omega⟩)
  htX0_le : tX0 ≤ ext.bX0 (ext.sel ⟨0, by omega⟩)
  htY0_le : tY0 ≤ ext.bY0 (ext.sel ⟨0, by omega⟩)
  htX1_le : tX1 ≤ ext.bX0 (ext.sel ⟨1, by omega⟩)
  htY1_le : tY1 ≤ ext.bY0 (ext.sel ⟨1, by omega⟩)
  htXR_E : ∀ e ∈ ((radX₀ (ext.sel ⟨8 * n - 2, by omega⟩)).subpath 0 tXR).edges,
    e ∈ (T.outerSubgraph arcChoice ext.rc.Γ_g).edges ∨ e ∈ ext.rc.emb.eEmb '' rect.E_rect
  htYR_E : ∀ e ∈ ((radY₀ (ext.sel ⟨8 * n - 2, by omega⟩)).subpath 0 tYR).edges,
    e ∈ (T.outerSubgraph arcChoice ext.rc.Γ_g).edges ∨ e ∈ ext.rc.emb.eEmb '' rect.E_rect
  htXM_E : ∀ e ∈ ((radX₀ (ext.sel ⟨8 * n - 1, by omega⟩)).subpath 0 tXM).edges,
    e ∈ (T.outerSubgraph arcChoice ext.rc.Γ_g).edges ∨ e ∈ ext.rc.emb.eEmb '' rect.E_rect
  htYM_E : ∀ e ∈ ((radY₀ (ext.sel ⟨8 * n - 1, by omega⟩)).subpath 0 tYM).edges,
    e ∈ (T.outerSubgraph arcChoice ext.rc.Γ_g).edges ∨ e ∈ ext.rc.emb.eEmb '' rect.E_rect
  htX0_E : ∀ e ∈ ((radX₀ (ext.sel ⟨0, by omega⟩)).subpath 0 tX0).edges,
    e ∈ (T.outerSubgraph arcChoice ext.rc.Γ_g).edges ∨ e ∈ ext.rc.emb.eEmb '' rect.E_rect
  htY0_E : ∀ e ∈ ((radY₀ (ext.sel ⟨0, by omega⟩)).subpath 0 tY0).edges,
    e ∈ (T.outerSubgraph arcChoice ext.rc.Γ_g).edges ∨ e ∈ ext.rc.emb.eEmb '' rect.E_rect
  htX1_E : ∀ e ∈ ((radX₀ (ext.sel ⟨1, by omega⟩)).subpath 0 tX1).edges,
    e ∈ (T.outerSubgraph arcChoice ext.rc.Γ_g).edges ∨ e ∈ ext.rc.emb.eEmb '' rect.E_rect
  htY1_E : ∀ e ∈ ((radY₀ (ext.sel ⟨1, by omega⟩)).subpath 0 tY1).edges,
    e ∈ (T.outerSubgraph arcChoice ext.rc.Γ_g).edges ∨ e ∈ ext.rc.emb.eEmb '' rect.E_rect
  htXR_op1 : (radX₀ (ext.sel ⟨8 * n - 2, by omega⟩)).verts[tXR]'(by have := ext.hbX0 (ext.sel ⟨8 * n - 2, by omega⟩); omega) =
    ext.rc.emb.vEmb rect.xR ∨ (radX₀ (ext.sel ⟨8 * n - 2, by omega⟩)).verts[tXR]'(by have := ext.hbX0 (ext.sel ⟨8 * n - 2, by omega⟩); omega) ∈ inG1
  htYR_op1 : (radY₀ (ext.sel ⟨8 * n - 2, by omega⟩)).verts[tYR]'(by have := ext.hbY0 (ext.sel ⟨8 * n - 2, by omega⟩); omega) =
    ext.rc.emb.vEmb rect.yR ∨ (radY₀ (ext.sel ⟨8 * n - 2, by omega⟩)).verts[tYR]'(by have := ext.hbY0 (ext.sel ⟨8 * n - 2, by omega⟩); omega) ∈ inG1
  htXM_op1 : (radX₀ (ext.sel ⟨8 * n - 1, by omega⟩)).verts[tXM]'(by have := ext.hbX0 (ext.sel ⟨8 * n - 1, by omega⟩); omega) ∈ inG1
  htYM_op1 : (radY₀ (ext.sel ⟨8 * n - 1, by omega⟩)).verts[tYM]'(by have := ext.hbY0 (ext.sel ⟨8 * n - 1, by omega⟩); omega) ∈ inG1
  htX0_op2 : (radX₀ (ext.sel ⟨0, by omega⟩)).verts[tX0]'(by have := ext.hbX0 (ext.sel ⟨0, by omega⟩); omega) ∈ inG2
  htY0_op2 : (radY₀ (ext.sel ⟨0, by omega⟩)).verts[tY0]'(by have := ext.hbY0 (ext.sel ⟨0, by omega⟩); omega) ∈ inG2
  htX1_op2 : (radX₀ (ext.sel ⟨1, by omega⟩)).verts[tX1]'(by have := ext.hbX0 (ext.sel ⟨1, by omega⟩); omega) =
    ext.rc.emb.vEmb rect.x1 ∨ (radX₀ (ext.sel ⟨1, by omega⟩)).verts[tX1]'(by have := ext.hbX0 (ext.sel ⟨1, by omega⟩); omega) ∈ inG2
  htY1_op2 : (radY₀ (ext.sel ⟨1, by omega⟩)).verts[tY1]'(by have := ext.hbY0 (ext.sel ⟨1, by omega⟩); omega) =
    ext.rc.emb.vEmb rect.y1 ∨ (radY₀ (ext.sel ⟨1, by omega⟩)).verts[tY1]'(by have := ext.hbY0 (ext.sel ⟨1, by omega⟩); omega) ∈ inG2
  hG1_mem_inG1 : ∀ j : Fin g1, ∀ v ∈ (radG1 j).verts, v ∈ ext.rc.Ω_g → v ∈ inG1
  hG2_mem_inG2 : ∀ j : Fin g2, ∀ v ∈ (radG2 j).verts, v ∈ ext.rc.Ω_g → v ∈ inG2
  hguards_miss_rect : ∀ q ∈ guards,
    (∀ v ∈ q.verts, v ∉ ext.rc.emb.vEmb '' rect.V_rect) ∧
    (∀ e ∈ q.edges, e ∉ ext.rc.emb.eEmb '' rect.E_rect)
  hfull_miss_Z1 : ∀ k : Fin (8 * n), ∀ v ∈ (P_paths (ext.sel k)).verts, v ∉ ext.Z_g.image ext.rc.emb.vEmb
  hmid_verts_or : ∀ m : Fin n, ∀ v ∈ (P_paths (ext.sel ⟨3 * n + 4 + m.1, by omega⟩)).verts,
    v ∈ (T.outerSubgraph arcChoice ext.rc.Γ_g).verts ∨ v ∈ ext.rc.emb.vEmb '' rect.V_rect

private lemma sublist_ofFn_strictMono {α : Type*} {m k : ℕ} (f : Fin k → Fin m) (hf : StrictMono f)
    (g : Fin m → α) : (List.ofFn fun i : Fin k => g (f i)).Sublist (List.ofFn g) := by
  have haux : ∀ (L A : List (Fin m)), (∀ a ∈ A, a ∈ L) → A.Pairwise (· < ·) → L.Pairwise (· < ·) → A.Sublist L := by
    intro L; induction L with
    | nil => intro A hm _ _; cases A with | nil => exact List.Sublist.slnil | cons a _ => exact (List.not_mem_nil (hm a List.mem_cons_self)).elim
    | cons x xs ih =>
      intro A hm hA hL
      cases A with
      | nil => exact List.nil_sublist _
      | cons a as =>
        obtain ⟨hax, hxs⟩ := List.pairwise_cons.mp hL
        obtain ⟨haa, has⟩ := List.pairwise_cons.mp hA
        rcases List.mem_cons.mp (hm a List.mem_cons_self) with rfl | hmem
        · exact List.Sublist.cons_cons a (ih as (fun b hb => (List.mem_cons.mp (hm b (List.mem_cons_of_mem a hb))).resolve_left (ne_of_gt (haa b hb))) has hxs)
        · refine List.Sublist.cons x (ih (a :: as) (fun b hb => ?_) hA hxs)
          rcases List.mem_cons.mp hb with rfl | hbs
          · exact hmem
          · exact (List.mem_cons.mp (hm b hb)).resolve_left (ne_of_gt (lt_trans (hax a hmem) (haa b hbs)))
  have hsub : (List.ofFn f).Sublist (List.finRange m) := by
    refine haux (List.finRange m) (List.ofFn f) (fun a _ => List.mem_finRange a) ?_ ?_
    · rw [List.pairwise_iff_getElem]; intro i j hi hj hij; simp only [List.getElem_ofFn]; exact hf (Fin.mk_lt_mk.mpr hij)
    · rw [List.pairwise_iff_getElem]; intro i j hi hj hij; simp only [List.getElem_finRange]; exact Fin.mk_lt_mk.mpr hij
  have hmap := hsub.map g
  have h1 : (List.ofFn f).map g = List.ofFn fun i : Fin k => g (f i) := by
    apply List.ext_getElem (by simp); intro i hi1 hi2; simp
  have h2 : (List.finRange m).map g = List.ofFn g := by
    apply List.ext_getElem (by simp); intro i hi1 hi2; simp
  rwa [h1, h2] at hmap

private theorem planarBand_rectGeometry {S : Society} {R : Rendition} (T : TracedMap S R)
    (hR : R.IsRendition S) (_hCyl : R.IsCylindrical) (arcChoice : Fin R.cells.length → Bool)
    {s p n c : ℕ} (hn : 10 ≤ n) (hs : 0 < s) {C : Fin s → Cycle} (hN : T.IsNest hR C)
    (hc_room : c + wallBandStepD p * n < s)
    {mP g1 g2 kR : ℕ} (P_paths : Fin mP → Path) (radX₀ radY₀ : Fin mP → Path)
    (radG1 : Fin g1 → Path) (radG2 : Fin g2 → Path)
    (R_crop : Fin kR → Path) (guards : List Path)
    (ext : PlanarStripExtract T hR arcChoice hn hs hN hc_room P_paths radX₀ radY₀ radG1 radG2 R_crop guards)
    (rect : RetainedRectData ext.rc.S_g ext.Z_g (8 * n) (bandStep_8n_ge4 hn) ext.st) :
    let L_Ω := ext.rc.Ω_g.rotate (ext.rc.Ω_g.idxOf ext.x0_v)
    let A_rect := ([rect.x1] ++ rect.inX ++ [rect.xR]).map ext.rc.emb.vEmb
    let B_rect := ([rect.yR] ++ rect.inY ++ [rect.y1]).map ext.rc.emb.vEmb
    let a0 := L_Ω.idxOf (ext.rc.emb.vEmb rect.x1)
    let a1 := L_Ω.idxOf (ext.rc.emb.vEmb rect.xR)
    let b0 := L_Ω.idxOf (ext.rc.emb.vEmb rect.yR)
    let b1 := L_Ω.idxOf (ext.rc.emb.vEmb rect.y1)
    let inG1 := (L_Ω.drop (a0 + A_rect.length)).take (b0 - (a0 + A_rect.length))
    let inG2 := L_Ω.drop (b0 + B_rect.length) ++ L_Ω.take a0
    let shift := ext.rc.Ω_g.idxOf ext.x0_v + a0
    Wall.IsSegmentList ext.rc.S_g.sites ext.st.Y' ∧
    A_rect.Sublist ext.X_g ∧ B_rect.Sublist ext.Y_g ∧
    a0 ≤ a1 ∧ a1 < b0 ∧ b0 ≤ b1 ∧ b1 < L_Ω.length ∧
    ext.rc.Ω_g.rotate shift =
      [ext.rc.emb.vEmb rect.x1] ++ rect.inX.map ext.rc.emb.vEmb ++ [ext.rc.emb.vEmb rect.xR] ++ inG1 ++
      [ext.rc.emb.vEmb rect.yR] ++ rect.inY.map ext.rc.emb.vEmb ++ [ext.rc.emb.vEmb rect.y1] ++ inG2 ∧
    (∀ v ∈ ext.rc.Ω_g, a0 < L_Ω.idxOf v → L_Ω.idxOf v < a1 → v ∈ rect.inX.map ext.rc.emb.vEmb) ∧
    (∀ v ∈ ext.rc.Ω_g, b0 < L_Ω.idxOf v → L_Ω.idxOf v < b1 → v ∈ rect.inY.map ext.rc.emb.vEmb) ∧
    (∀ v ∈ ext.rc.Ω_g, a1 < L_Ω.idxOf v → L_Ω.idxOf v < b0 → v ∈ inG1) ∧
    (∀ v ∈ ext.rc.Ω_g, (b1 < L_Ω.idxOf v ∨ L_Ω.idxOf v < a0) → v ∈ inG2) := by
  intro L_Ω A_rect B_rect a0 a1 b0 b1 inG1 inG2 shift
  have hLΩ_nd : L_Ω.Nodup := List.nodup_rotate.mpr ext.rc.hΩ_nd
  have hLΩ_mem : ∀ v, v ∈ L_Ω ↔ v ∈ ext.rc.Ω_g := fun _ => List.mem_rotate
  have hseg_map : ∀ {S_l : List ℕ}, Wall.IsSegmentList ext.rc.S_g.sites S_l → Wall.IsSegmentList L_Ω (S_l.map ext.rc.emb.vEmb) := by
    intro S_l ⟨r, hr⟩
    have h1 : (S_l.map ext.rc.emb.vEmb) <+: ext.rc.Ω_g.rotate r := by
      have h := hr.map ext.rc.emb.vEmb
      rw [List.map_rotate, ext.rc.emb.hsites] at h; exact h
    by_cases h0 : ext.rc.Ω_g.length = 0
    · have hΩ0 : ext.rc.Ω_g = [] := List.eq_nil_of_length_eq_zero h0
      refine ⟨0, ?_⟩; simpa [L_Ω, hΩ0] using h1
    · have hpos : 0 < ext.rc.Ω_g.length := Nat.pos_of_ne_zero h0
      let r0 := ext.rc.Ω_g.idxOf ext.x0_v % ext.rc.Ω_g.length
      refine ⟨(r + ext.rc.Ω_g.length - r0) % ext.rc.Ω_g.length, ?_⟩
      have hrot_eq : L_Ω.rotate ((r + ext.rc.Ω_g.length - r0) % ext.rc.Ω_g.length) = ext.rc.Ω_g.rotate r := by
        dsimp only [L_Ω]; rw [List.rotate_rotate, ← List.rotate_mod ext.rc.Ω_g r, ← List.rotate_mod ext.rc.Ω_g]
        congr 1; have hlt : r0 < ext.rc.Ω_g.length := Nat.mod_lt _ hpos
        have h1 : (ext.rc.Ω_g.idxOf ext.x0_v + (r + ext.rc.Ω_g.length - r0) % ext.rc.Ω_g.length) % ext.rc.Ω_g.length =
            (r0 + (r + ext.rc.Ω_g.length - r0)) % ext.rc.Ω_g.length := by
          simp only [r0, Nat.add_mod, Nat.mod_mod]
        rw [h1, show r0 + (r + ext.rc.Ω_g.length - r0) = r + ext.rc.Ω_g.length by omega, Nat.add_mod_right]
      rwa [hrot_eq]
  have hsubSlice_seg : ∀ {L S1 : List ℕ} {lo hi : ℕ}, Wall.IsSegmentList L S1 →
      lo ≤ hi → hi < S1.length →
      Wall.IsSegmentList L (Wall.subSlice S1 lo hi) ∧ (Wall.subSlice S1 lo hi).Sublist S1 := by
    intro L S1 lo hi ⟨r, hr⟩ hle hhi
    refine ⟨⟨r + lo, ?_⟩, (List.take_prefix _ _).sublist.trans (List.drop_sublist _ _)⟩
    rw [← List.rotate_rotate, List.rotate_eq_drop_append_take (by have := hr.length_le; omega)]
    exact ((List.take_prefix _ _).trans (hr.drop lo)).trans (List.prefix_append _ _)
  have hY'_seg_fwd : Wall.IsSegmentList ext.rc.S_g.sites ext.st.Y' :=
    segment_forward_of_sublist_forward ext.rc.hS_g.2.1 ext.hY_seg ext.hY'_sub_Y
      (by have h := ext.st.hY'_sub.length_le; simp at h; omega) ext.st.hY'_seg
  have hx1_lt_xR : ext.st.X'.idxOf rect.x1 < ext.st.X'.idxOf rect.xR ∧ ext.st.X'.idxOf rect.xR < ext.st.X'.length := by
    have h1 := Wall.sublist_idxOf_lt ext.st.hX'_sub ext.st.hX'_nd (i := 1) (j := 8 * n - 2) (by simp; omega) (by simp; omega) (by omega)
    simp only [List.getElem_ofFn, ← rect.hx1, ← rect.hxR] at h1
    exact ⟨h1, List.idxOf_lt_length_iff.mpr (ext.st.hX'_sub.subset (List.mem_ofFn.mpr ⟨⟨8 * n - 2, by omega⟩, rect.hxR.symm⟩))⟩
  have hyR_lt_y1 : ext.st.Y'.idxOf rect.yR < ext.st.Y'.idxOf rect.y1 ∧ ext.st.Y'.idxOf rect.y1 < ext.st.Y'.length := by
    have h1 := Wall.sublist_idxOf_lt ext.st.hY'_sub ext.st.hY'_nd (i := 1) (j := 8 * n - 2) (by simp; omega) (by simp; omega) (by omega)
    have he1 : (List.ofFn fun i : Fin (8 * n) => (ext.st.rails i).last).reverse[1]'(by simp; omega) = rect.yR := by
      rw [List.getElem_reverse]; simp only [List.length_ofFn, List.getElem_ofFn]
      rw [show (⟨8 * n - 1 - 1, by omega⟩ : Fin (8 * n)) = ⟨8 * n - 2, by omega⟩ from Fin.ext (by dsimp; omega)]
      exact rect.hyR.symm
    have he2 : (List.ofFn fun i : Fin (8 * n) => (ext.st.rails i).last).reverse[8 * n - 2]'(by simp; omega) = rect.y1 := by
      rw [List.getElem_reverse]; simp only [List.length_ofFn, List.getElem_ofFn]
      rw [show (⟨8 * n - 1 - (8 * n - 2), by omega⟩ : Fin (8 * n)) = ⟨1, by omega⟩ from Fin.ext (by dsimp; omega)]
      exact rect.hy1.symm
    rw [he1, he2] at h1
    exact ⟨h1, List.idxOf_lt_length_iff.mpr (ext.st.hY'_sub.subset (List.mem_reverse.mpr (List.mem_ofFn.mpr ⟨⟨1, by omega⟩, rect.hy1.symm⟩)))⟩
  obtain ⟨hA_seg_sub, hA_sub_X'⟩ := hsubSlice_seg ext.st.hX'_seg (le_of_lt hx1_lt_xR.1) hx1_lt_xR.2
  obtain ⟨hB_seg_sub, hB_sub_Y'⟩ := hsubSlice_seg hY'_seg_fwd (le_of_lt hyR_lt_y1.1) hyR_lt_y1.2
  rw [rect.hX_slice] at hA_seg_sub hA_sub_X'
  rw [rect.hY_slice] at hB_seg_sub hB_sub_Y'
  have hXg_Ω : ∀ w ∈ ext.X_g, w ∈ ext.rc.Ω_g := fun w hw => by
    rw [ext.hXg_eq] at hw; exact (hLΩ_mem w).mp (List.mem_of_mem_take hw)
  have hYg_Ω : ∀ w ∈ ext.Y_g, w ∈ ext.rc.Ω_g := fun w hw => by
    rw [ext.hYg_eq] at hw; exact (hLΩ_mem w).mp (List.mem_of_mem_drop (List.mem_of_mem_take hw))
  have hmap_inv_emb : ∀ (S_g : List ℕ), (∀ w ∈ S_g, w ∈ ext.rc.Ω_g) → (S_g.map ext.rc.vInv).map ext.rc.emb.vEmb = S_g := by
    intro S_g hSΩ; rw [List.map_map]; apply List.ext_getElem (by simp)
    intro k hk1 hk2; simp only [List.getElem_map, Function.comp_apply]
    have hm : S_g[k]'hk2 ∈ ext.rc.S_g.sites.map ext.rc.emb.vEmb := ext.rc.emb.hsites.symm ▸ hSΩ _ (List.getElem_mem hk2)
    obtain ⟨w, hw, hwe⟩ := List.mem_map.mp hm
    exact (ext.rc.hv_right _ ((ext.rc.emb.hv_img _).mpr ⟨w, ext.rc.hS_g.2.2 w hw, hwe⟩)).1
  have hA_sub_Xg : A_rect.Sublist ext.X_g :=
    hmap_inv_emb ext.X_g hXg_Ω ▸ (hA_sub_X'.trans ext.hX'_sub_X).map ext.rc.emb.vEmb
  have hB_sub_Yg : B_rect.Sublist ext.Y_g :=
    hmap_inv_emb ext.Y_g hYg_Ω ▸ (hB_sub_Y'.trans ext.hY'_sub_Y).map ext.rc.emb.vEmb
  have hA_sub_LΩ : A_rect.Sublist L_Ω := hA_sub_Xg.trans ((List.sublist_append_left _ _).trans ext.hXY_sub_LΩ)
  have hB_sub_LΩ : B_rect.Sublist L_Ω := hB_sub_Yg.trans ((List.sublist_append_right _ _).trans ext.hXY_sub_LΩ)
  obtain ⟨ha0_le, ha1_lt, ha_len, hA_slice_eq⟩ := segment_sublist_is_slice hLΩ_nd hA_sub_LΩ (hseg_map hA_seg_sub) (by simp [A_rect])
  obtain ⟨hb0_le, hb1_lt, hb_len, hB_slice_eq⟩ := segment_sublist_is_slice hLΩ_nd hB_sub_LΩ (hseg_map hB_seg_sub) (by simp [B_rect])
  have hA0_eq : A_rect[0]'(by simp [A_rect]) = ext.rc.emb.vEmb rect.x1 := by simp [A_rect]
  have hAl_eq : A_rect[A_rect.length - 1]'(by simp [A_rect]) = ext.rc.emb.vEmb rect.xR := by
    simp only [A_rect, List.map_append, List.map_cons, List.map_nil]
    rw [List.getElem_append_right (by simp)]; simp
  have hB0_eq : B_rect[0]'(by simp [B_rect]) = ext.rc.emb.vEmb rect.yR := by simp [B_rect]
  have hBl_eq : B_rect[B_rect.length - 1]'(by simp [B_rect]) = ext.rc.emb.vEmb rect.y1 := by
    simp only [B_rect, List.map_append, List.map_cons, List.map_nil]
    rw [List.getElem_append_right (by simp)]; simp
  rw [hA0_eq, hAl_eq] at ha0_le ha_len; rw [hAl_eq] at ha1_lt; rw [hA0_eq] at hA_slice_eq
  rw [hB0_eq, hBl_eq] at hb0_le hb_len; rw [hBl_eq] at hb1_lt; rw [hB0_eq] at hB_slice_eq
  have ha1_lt_b0 : a1 < b0 := by
    have h1 : ext.rc.emb.vEmb rect.xR ∈ ext.X_g := hA_sub_Xg.subset (by simp [A_rect])
    have h2 : ext.rc.emb.vEmb rect.yR ∈ ext.Y_g := hB_sub_Yg.subset (by simp [B_rect])
    have hXg' : ext.X_g = L_Ω.take (L_Ω.idxOf ((radX₀ ⟨mP - 1, by have := ext.hmP_pos; omega⟩).verts[ext.bX0 ⟨mP - 1, by have := ext.hmP_pos; omega⟩]'(Nat.lt_of_succ_lt (ext.hbX0 _))) + 1) := ext.hXg_eq
    have hYg' : ext.Y_g = (L_Ω.drop (L_Ω.idxOf ((radY₀ ⟨mP - 1, by have := ext.hmP_pos; omega⟩).verts[ext.bY0 ⟨mP - 1, by have := ext.hmP_pos; omega⟩]'(Nat.lt_of_succ_lt (ext.hbY0 _))))).take
        (L_Ω.idxOf ((radY₀ ⟨0, ext.hmP_pos⟩).verts[ext.bY0 ⟨0, ext.hmP_pos⟩]'(Nat.lt_of_succ_lt (ext.hbY0 _))) -
         L_Ω.idxOf ((radY₀ ⟨mP - 1, by have := ext.hmP_pos; omega⟩).verts[ext.bY0 ⟨mP - 1, by have := ext.hmP_pos; omega⟩]'(Nat.lt_of_succ_lt (ext.hbY0 _))) + 1) := ext.hYg_eq
    rw [hXg'] at h1; rw [hYg'] at h2
    obtain ⟨k1, hk1, hg1⟩ := List.mem_iff_getElem.mp h1
    obtain ⟨k2, hk2, hg2⟩ := List.mem_iff_getElem.mp h2
    simp only [List.length_take, Nat.lt_min, List.getElem_take] at hk1 hg1
    simp only [List.length_take, List.length_drop, Nat.lt_min, List.getElem_take, List.getElem_drop] at hk2 hg2
    have hidx := ext.hidx_xy
    have hidx1 : L_Ω.idxOf ((radX₀ ⟨mP - 1, by have := ext.hmP_pos; omega⟩).verts[ext.bX0 ⟨mP - 1, by have := ext.hmP_pos; omega⟩]'(Nat.lt_of_succ_lt (ext.hbX0 _))) <
        L_Ω.idxOf ((radY₀ ⟨mP - 1, by have := ext.hmP_pos; omega⟩).verts[ext.bY0 ⟨mP - 1, by have := ext.hmP_pos; omega⟩]'(Nat.lt_of_succ_lt (ext.hbY0 _))) := hidx.1
    have hidx2 : L_Ω.idxOf ((radY₀ ⟨mP - 1, by have := ext.hmP_pos; omega⟩).verts[ext.bY0 ⟨mP - 1, by have := ext.hmP_pos; omega⟩]'(Nat.lt_of_succ_lt (ext.hbY0 _))) <
        L_Ω.idxOf ((radY₀ ⟨0, ext.hmP_pos⟩).verts[ext.bY0 ⟨0, ext.hmP_pos⟩]'(Nat.lt_of_succ_lt (ext.hbY0 _))) := hidx.2.1
    have hidx3 : L_Ω.idxOf ((radY₀ ⟨0, ext.hmP_pos⟩).verts[ext.bY0 ⟨0, ext.hmP_pos⟩]'(Nat.lt_of_succ_lt (ext.hbY0 _))) < L_Ω.length := hidx.2.2
    have hia1 : a1 = k1 := by dsimp only [a1]; rw [← hg1]; exact List.Nodup.idxOf_getElem hLΩ_nd k1 hk1.2
    have hib0 : b0 = L_Ω.idxOf ((radY₀ ⟨mP - 1, by have := ext.hmP_pos; omega⟩).verts[ext.bY0 ⟨mP - 1, by have := ext.hmP_pos; omega⟩]'(Nat.lt_of_succ_lt (ext.hbY0 _))) + k2 := by
      dsimp only [b0]; rw [← hg2]; exact List.Nodup.idxOf_getElem hLΩ_nd _ (by have := hk2.2; omega)
    have hk1_le := hk1.1
    omega
  obtain ⟨hLΩ_rot, hinG1_of_idx, hinG2_of_idx⟩ :=
    rotate_split_two_slices (L := L_Ω) (a0 := a0) (la := A_rect.length) (b0 := b0) (lb := B_rect.length) (by omega) (by omega)
  have hrot : ext.rc.Ω_g.rotate shift =
      [ext.rc.emb.vEmb rect.x1] ++ rect.inX.map ext.rc.emb.vEmb ++ [ext.rc.emb.vEmb rect.xR] ++ inG1 ++
      [ext.rc.emb.vEmb rect.yR] ++ rect.inY.map ext.rc.emb.vEmb ++ [ext.rc.emb.vEmb rect.y1] ++ inG2 := by
    dsimp only [shift]
    rw [← List.rotate_rotate]; change L_Ω.rotate a0 = _
    rw [hLΩ_rot, hA_slice_eq, hB_slice_eq]
    simp [A_rect, B_rect, inG1, inG2, List.append_assoc]
  refine ⟨hY'_seg_fwd, hA_sub_Xg, hB_sub_Yg, ha0_le, ha1_lt_b0, hb0_le, hb1_lt, hrot, ?_, ?_, ?_, ?_⟩
  · intro v hvΩ h1 h2
    have hlt : L_Ω.idxOf v - a0 < A_rect.length := by omega
    have hget' : ((L_Ω.drop a0).take A_rect.length)[L_Ω.idxOf v - a0]'(by rw [hA_slice_eq]; exact hlt) = v := by
      simp only [List.getElem_take, List.getElem_drop]
      convert List.getElem_idxOf (List.idxOf_lt_length_iff.mpr ((hLΩ_mem v).mpr hvΩ)) using 2; omega
    have hvA : v ∈ A_rect := hA_slice_eq ▸ (hget' ▸ List.getElem_mem _)
    simp only [A_rect, List.map_append, List.map_cons, List.map_nil, List.mem_append, List.mem_singleton] at hvA
    rcases hvA with (rfl | hin) | rfl
    · omega
    · exact hin
    · omega
  · intro v hvΩ h1 h2
    have hlt : L_Ω.idxOf v - b0 < B_rect.length := by omega
    have hget' : ((L_Ω.drop b0).take B_rect.length)[L_Ω.idxOf v - b0]'(by rw [hB_slice_eq]; exact hlt) = v := by
      simp only [List.getElem_take, List.getElem_drop]
      convert List.getElem_idxOf (List.idxOf_lt_length_iff.mpr ((hLΩ_mem v).mpr hvΩ)) using 2; omega
    have hvB : v ∈ B_rect := hB_slice_eq ▸ (hget' ▸ List.getElem_mem _)
    simp only [B_rect, List.map_append, List.map_cons, List.map_nil, List.mem_append, List.mem_singleton] at hvB
    rcases hvB with (rfl | hin) | rfl
    · omega
    · exact hin
    · omega
  · intro v hvΩ h1 h2
    have hlt := List.idxOf_lt_length_iff.mpr ((hLΩ_mem v).mpr hvΩ)
    have h := hinG1_of_idx (L_Ω.idxOf v) hlt (by omega) h2
    rwa [List.getElem_idxOf hlt] at h
  · intro v hvΩ hor
    have hlt := List.idxOf_lt_length_iff.mpr ((hLΩ_mem v).mpr hvΩ)
    have h := hinG2_of_idx (L_Ω.idxOf v) hlt (by omega)
    rwa [List.getElem_idxOf hlt] at h

/-- Parametric Stage 2 preparation (`planarBand_rectPrep_of`): given any retained rectangle `rect`
(such as `cutDrawnStripToRect_of_choices` / P2's `"bandCutRect"`), builds `PlanarRectPrep` for
that exact `rect`. -/
public theorem planarBand_rectPrep_of {S : Society} {R : Rendition} (T : TracedMap S R)
    (hR : R.IsRendition S) (hCyl : R.IsCylindrical) (arcChoice : Fin R.cells.length → Bool)
    {s p n c : ℕ} (hn : 10 ≤ n) (hs : 0 < s) {C : Fin s → Cycle} (hN : T.IsNest hR C)
    (hc_room : c + wallBandStepD p * n < s)
    {mP g1 g2 kR : ℕ} (P_paths : Fin mP → Path) (radX₀ radY₀ : Fin mP → Path)
    (radG1 : Fin g1 → Path) (radG2 : Fin g2 → Path)
    (hRadX₀_orth : ∀ i : Fin mP, T.IsOrthogonal arcChoice hs
      (fun m => T.fullTrace hR (hN.grounded m) (hN.avoids_center m)) C (radX₀ i))
    (hRadY₀_orth : ∀ i : Fin mP, T.IsOrthogonal arcChoice hs
      (fun m => T.fullTrace hR (hN.grounded m) (hN.avoids_center m)) C (radY₀ i))
    (hAll_disj :
      let all : List Path := List.ofFn radX₀ ++ List.ofFn radG1 ++ (List.ofFn radY₀).reverse ++ List.ofFn radG2
      ∀ a b : Fin all.length, a ≠ b → Disjoint {v | v ∈ all[a].verts} {v | v ∈ all[b].verts})
    (L_crop : List Path) (R_crop : Fin kR → Path)
    (hL_path : ∀ q ∈ L_crop, q.IsPathIn S.graph {v | v < S.graph.n} {e | e < S.graph.m})
    (hR_orth : ∀ r : Fin kR, T.IsOrthogonal arcChoice hs
      (fun m => T.fullTrace hR (hN.grounded m) (hN.avoids_center m)) C (R_crop r))
    (hP_in_crop : ∀ i : Fin mP, P_paths i ∈ L_crop ∧
      ∃ a b : Fin kR, a ≠ b ∧ R_crop a = radX₀ i ∧ R_crop b = radY₀ i ∧
        (P_paths i).first = (radX₀ i).first ∧ (P_paths i).last = (radY₀ i).first)
    (hP_disj : ∀ i j : Fin mP, i ≠ j → Disjoint {v | v ∈ (P_paths i).verts} {v | v ∈ (P_paths j).verts})
    (guards : List Path)
    (hguards_miss_P : ∀ q ∈ guards, ∀ i : Fin mP, Disjoint {v | v ∈ q.verts} {v | v ∈ (P_paths i).verts})
    (hguards_in_L : ∀ q ∈ guards, q ∈ L_crop)
    (ext : PlanarStripExtract T hR arcChoice hn hs hN hc_room P_paths radX₀ radY₀ radG1 radG2 R_crop guards)
    (rect : RetainedRectData ext.rc.S_g ext.Z_g (8 * n) (bandStep_8n_ge4 hn) ext.st) :
    ∃ prep : PlanarRectPrep T hR arcChoice hn hs hN hc_room P_paths radX₀ radY₀ radG1 radG2 R_crop guards ext,
      prep.rect = rect := by
  classical
  let g : Fin s := ⟨c + Wall.lemma106L p + 1, bandStep_g_lt hn hc_room⟩
  let rc := ext.rc
  let sel := ext.sel
  let st := ext.st
  let radX : Fin (8 * n) → Path := fun k => radX₀ (sel k)
  let radY : Fin (8 * n) → Path := fun k => radY₀ (sel k)
  let bx : Fin (8 * n) → ℕ := fun k => ext.bX0 (sel k)
  let by_ : Fin (8 * n) → ℕ := fun k => ext.bY0 (sel k)
  have hbx : ∀ k, bx k + 1 < (radX k).verts.length := fun k => ext.hbX0 (sel k)
  have hby : ∀ k, by_ k + 1 < (radY k).verts.length := fun k => ext.hbY0 (sel k)
  have hmP_pos : 0 < mP := ext.hmP_pos
  -- Deletion properties for `Z1 = ext.Z_g.image rc.emb.vEmb`:
  have hΓg_cyc : T.map.IsCycle rc.Γ_g := rc.hΓ_eq ▸ T.posTrace_isCycle (T.fullTrace_isCycle hR (hN.grounded g) (hN.avoids_center g))
  have hΓg_sep : T.SeparatesCenter rc.Γ_g := fun h =>
    hN.separates g ((T.posTrace_sameFaceSide_iff _ _ _).mp (rc.hΓ_eq ▸ h))
  have hpart_g := T.inner_outer_partition hR hCyl arcChoice hΓg_cyc hΓg_sep
  have hO_sub : (T.outerSubgraph arcChoice rc.Γ_g).IsSubgraphOf S.graph := hpart_g.2.1
  have hIO_inter : (T.innerSubgraph arcChoice rc.Γ_g).verts ∩ (T.outerSubgraph arcChoice rc.Γ_g).verts = T.trackNodes rc.Γ_g := hpart_g.2.2.1
  have hZ1_card : (ext.Z_g.image rc.emb.vEmb).card ≤ Wall.lemma106A p := le_trans Finset.card_image_le ext.hZg_card
  have hZ1_miss_Og : ∀ z ∈ ext.Z_g.image rc.emb.vEmb, z ∉ (T.outerSubgraph arcChoice rc.Γ_g).verts := by
    intro z hz hO; obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hz
    have hu_lt := (ext.hZg_props u hu).1
    have hΩ : rc.emb.vEmb u ∈ rc.S_g.sites.map rc.emb.vEmb :=
      rc.emb.hsites.symm ▸ (rc.hΩ_track _).mpr (hIO_inter ▸ ⟨(rc.emb.hv_img _).mpr ⟨u, hu_lt, rfl⟩, hO⟩)
    obtain ⟨w, hw, hwe⟩ := List.mem_map.mp hΩ
    exact (ext.hZg_props u hu).2.1 ((rc.emb.hv_inj (rc.hS_g.2.2 w hw) hu_lt hwe) ▸ hw)
  have hZ1_sub : ∀ z ∈ ext.Z_g.image rc.emb.vEmb, z < S.graph.n ∧ z ∉ S.sites := by
    intro z hz; obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hz
    exact ⟨rc.emb.hv_lt u (ext.hZg_props u hu).1, fun hs' => hZ1_miss_Og _ hz (hpart_g.2.2.2.2.2.2.1 _ hs')⟩
  have hZ1_miss_rpen : ∀ z ∈ ext.Z_g.image rc.emb.vEmb,
      z ∉ (C ⟨c + 1 + (p + 17), bandStep_rpen_lt hn hc_room⟩).verts ∧
      z ∉ (T.outerSubgraph arcChoice
        (T.fullTrace hR (hN.grounded ⟨c + 1 + (p + 17), bandStep_rpen_lt hn hc_room⟩)
          (hN.avoids_center ⟨c + 1 + (p + 17), bandStep_rpen_lt hn hc_room⟩))).verts := by
    intro z hz; obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hz
    obtain ⟨hu_lt, _, hu_C, hu_O⟩ := ext.hZg_props u hu
    refine ⟨fun hC => hu_C ?_, fun hO => hu_O ((rc.houter_verts_iff ⟨c + 1 + (p + 17), by dsimp [g]; simp [Wall.lemma106L]; omega⟩ u hu_lt).mpr hO)⟩
    have hCeq : rc.C_sub ⟨c + 1 + (p + 17), by dsimp [g]; simp [Wall.lemma106L]; omega⟩ =
        pullCycle rc.vInv rc.eInv (C ⟨c + 1 + (p + 17), bandStep_rpen_lt hn hc_room⟩) := rc.hC_sub _
    rw [hCeq]; simp only [pullCycle, List.mem_map]; exact ⟨rc.emb.vEmb u, hC, rc.hv_left u hu_lt⟩
  -- Geometry of `L_Ω`, `A_rect`, `B_rect`, `inG1`, `inG2`:
  obtain ⟨hY'_seg_fwd, hA_sub_Xg, hB_sub_Yg, ha0_le, ha1_lt_b0, hb0_le, hb1_lt, hrot,
      hLΩ_inX, hLΩ_inY, hLΩ_inG1, hLΩ_inG2⟩ :=
    planarBand_rectGeometry T hR hCyl arcChoice hn hs hN hc_room P_paths radX₀ radY₀ radG1 radG2 R_crop guards ext rect
  let L_Ω := rc.Ω_g.rotate (rc.Ω_g.idxOf ext.x0_v)
  let A_rect := ([rect.x1] ++ rect.inX ++ [rect.xR]).map rc.emb.vEmb
  let B_rect := ([rect.yR] ++ rect.inY ++ [rect.y1]).map rc.emb.vEmb
  let a0 := L_Ω.idxOf (rc.emb.vEmb rect.x1)
  let a1 := L_Ω.idxOf (rc.emb.vEmb rect.xR)
  let b0 := L_Ω.idxOf (rc.emb.vEmb rect.yR)
  let b1 := L_Ω.idxOf (rc.emb.vEmb rect.y1)
  let inG1 := (L_Ω.drop (a0 + A_rect.length)).take (b0 - (a0 + A_rect.length))
  let inG2 := L_Ω.drop (b0 + B_rect.length) ++ L_Ω.take a0
  let shift := rc.Ω_g.idxOf ext.x0_v + a0
  have hLΩ_nd : L_Ω.Nodup := List.nodup_rotate.mpr rc.hΩ_nd
  have hLΩ_mem : ∀ v, v ∈ L_Ω ↔ v ∈ rc.Ω_g := fun _ => List.mem_rotate
  -- Radial contact ordering helper on `L_Ω`:
  let allList : List Path := List.ofFn radX₀ ++ List.ofFn radG1 ++ (List.ofFn radY₀).reverse ++ List.ofFn radG2
  let K_all : ℕ := mP + g1 + mP + g2
  have hall_len : allList.length = K_all := by simp [allList, K_all]; omega
  let R_all : Fin K_all → Path := fun t => allList[t.1]'(hall_len.symm ▸ t.2)
  let iX0 : Fin mP → Fin K_all := fun i => ⟨i.1, by omega⟩
  let iG1 : Fin g1 → Fin K_all := fun j => ⟨mP + j.1, by omega⟩
  let iY0 : Fin mP → Fin K_all := fun i => ⟨mP + g1 + (mP - 1 - i.1), by omega⟩
  let iG2 : Fin g2 → Fin K_all := fun j => ⟨mP + g1 + mP + j.1, by omega⟩
  have hRa_X : ∀ i : Fin mP, R_all (iX0 i) = radX₀ i := fun i => by
    simp only [R_all, allList, iX0]
    rw [List.getElem_append_left (by simp; omega), List.getElem_append_left (by simp; omega),
        List.getElem_append_left (by simp)]; simp
  have hRa_G1 : ∀ j : Fin g1, R_all (iG1 j) = radG1 j := fun j => by
    simp only [R_all, allList, iG1]
    rw [List.getElem_append_left (by simp; omega), List.getElem_append_left (by simp),
        List.getElem_append_right (by simp)]; simp
  have hRa_Y : ∀ i : Fin mP, R_all (iY0 i) = radY₀ i := fun i => by
    simp only [R_all, allList, iY0]
    rw [List.getElem_append_left (by simp; omega), List.getElem_append_right (by simp),
        List.getElem_reverse]
    simp only [List.length_append, List.length_ofFn, List.getElem_ofFn]; congr 1; exact Fin.ext (by dsimp; have := i.2; omega)
  have hRa_G2 : ∀ j : Fin g2, R_all (iG2 j) = radG2 j := fun j => by
    simp only [R_all, allList, iG2]
    rw [List.getElem_append_right (by simp; omega)]
    simp only [List.length_append, List.length_reverse, List.length_ofFn, List.getElem_ofFn]; congr 1; exact Fin.ext (by dsimp; have := j.2; omega)
  have hRa_disj : ∀ a b : Fin K_all, a ≠ b → Disjoint {v | v ∈ (R_all a).verts} {v | v ∈ (R_all b).verts} := fun a b hab =>
    hAll_disj ⟨a.1, hall_len.symm ▸ a.2⟩ ⟨b.1, hall_len.symm ▸ b.2⟩ (fun h => hab (Fin.ext (congrArg (fun x : Fin allList.length => x.1) h)))
  let Cori_g := T.orientedVerts hR (hN.grounded g) (hN.avoids_center g)
  have hCori_eq : (T.orientedCycle hR (hN.grounded g) (hN.avoids_center g)).verts = Cori_g :=
    T.orientedCycle_verts hR (hN.grounded g) (hN.avoids_center g)
  have hCori_g_nd : Cori_g.Nodup := hCori_eq ▸ (T.orientedCycle_isCycleIn hR (hN.grounded g) (hN.avoids_center g)).2.2.1
  have htr_sub : T.trackNodes rc.Γ_g ⊆ {w | w ∈ (C g).verts} := fun w hw =>
    T.trackNodes_fullTrace_subset hR (hN.grounded g) (hN.avoids_center g)
      (trackNodes_posTrace_subset T (T.fullTrace_isCycle hR (hN.grounded g) (hN.avoids_center g)) (rc.hΓ_eq ▸ hw))
  have hsub3_cori : ∀ {a b c' : ℕ} {i0 i1 i2 : ℕ} (h0 : i0 < (Cori_g.rotate ext.rot_g).length)
      (h1 : i1 < (Cori_g.rotate ext.rot_g).length) (h2 : i2 < (Cori_g.rotate ext.rot_g).length),
      i0 < i1 → i1 < i2 → (Cori_g.rotate ext.rot_g)[i0]'h0 = a → (Cori_g.rotate ext.rot_g)[i1]'h1 = b →
      (Cori_g.rotate ext.rot_g)[i2]'h2 = c' → [a, b, c'].Sublist (Cori_g.rotate ext.rot_g) := by
    intro a b c' i0 i1 i2 h0 h1 h2 l01 l12 e0 e1 e2
    have h1d : ∀ {M : List ℕ} {x : ℕ} {k : ℕ} (hk : k < M.length), M[k]'hk = x →
        ∀ {tl : List ℕ}, tl.Sublist (M.drop (k + 1)) → (x :: tl).Sublist M := fun {M} {x} {k} hk hMx {tl} htl => by
      have hsp : M = M.take k ++ x :: M.drop (k + 1) := by
        rw [← hMx, ← List.drop_eq_getElem_cons hk, List.take_append_drop]
      rw [hsp]; exact (List.Sublist.cons_cons x htl).trans (List.sublist_append_right _ _)
    refine h1d h0 e0 (h1d (k := i1 - (i0 + 1)) (by rw [List.length_drop]; omega) (by rw [List.getElem_drop]; convert e1 using 2; omega) ?_)
    rw [List.drop_drop]; exact h1d (k := i2 - (i1 + 1)) (by rw [List.length_drop]; omega) (by rw [List.getElem_drop]; convert e2 using 2; omega) (List.nil_sublist _)
  have hx0_Ω : ext.x0_v ∈ rc.Ω_g := ext.hx0_v ▸ ext.hbX0_Ω ⟨0, hmP_pos⟩
  have hix0 : L_Ω.idxOf ext.x0_v = 0 := by
    have hlt := List.idxOf_lt_length_iff.mpr hx0_Ω
    have h0 : L_Ω[0]'(by simp [L_Ω]; omega) = ext.x0_v := by
      simp only [L_Ω, List.getElem_rotate, Nat.zero_add, Nat.mod_eq_of_lt hlt]; exact List.getElem_idxOf hlt
    rw [← h0]; exact List.Nodup.idxOf_getElem hLΩ_nd 0 (by simp [L_Ω]; omega)
  have hLΩ_lt_of_K : ∀ {t₁ t₂ : Fin K_all} {v₁ v₂ : ℕ}, iX0 ⟨0, hmP_pos⟩ < t₁ → t₁ < t₂ →
      v₁ ∈ (R_all t₁).verts → v₁ ∈ rc.Ω_g → v₂ ∈ (R_all t₂).verts → v₂ ∈ rc.Ω_g →
      L_Ω.idxOf v₁ < L_Ω.idxOf v₂ := by
    intro t₁ t₂ v₁ v₂ ht01 ht12 hv1R hv1Ω hv2R hv2Ω
    obtain ⟨q0, _, hq0_hi, hq0_lt, hq0_eq⟩ := (ext.hcont_g (iX0 ⟨0, hmP_pos⟩) ext.x0_v).mp
      ⟨by change ext.x0_v ∈ (R_all (iX0 ⟨0, hmP_pos⟩)).verts; rw [hRa_X, ext.hx0_v]; exact List.getElem_mem _, htr_sub ((rc.hΩ_track _).mp hx0_Ω)⟩
    obtain ⟨q1, hq1_lo, hq1_hi, hq1_lt, hq1_eq⟩ := (ext.hcont_g t₁ v₁).mp ⟨hv1R, htr_sub ((rc.hΩ_track _).mp hv1Ω)⟩
    obtain ⟨q2, hq2_lo, _, hq2_lt, hq2_eq⟩ := (ext.hcont_g t₂ v₂).mp ⟨hv2R, htr_sub ((rc.hΩ_track _).mp hv2Ω)⟩
    have h3 := hsub3_cori hq0_lt hq1_lt hq2_lt (lt_of_le_of_lt hq0_hi (lt_of_lt_of_le (ext.hhi_g _ _ ht01) hq1_lo))
      (lt_of_le_of_lt hq1_hi (lt_of_lt_of_le (ext.hhi_g _ _ ht12) hq2_lo)) hq0_eq hq1_eq hq2_eq
    have hcyc := cyclicSublist_of_subset hCori_g_nd ⟨ext.rot_g, h3⟩ rc.hΩ_cyc
      (by intro w hw; simp at hw; rcases hw with rfl | rfl | rfl; exact hx0_Ω; exact hv1Ω; exact hv2Ω)
    exact Wall.sublist_idxOf_lt (cyclicSublist_rotate_head rc.hΩ_nd hcyc).1 hLΩ_nd (i := 1) (j := 2) (by simp) (by simp) (by omega)
  -- Corners on `radX, radY`:
  have hx1_eq_rad : rc.emb.vEmb rect.x1 = (radX ⟨1, by omega⟩).verts[bx ⟨1, by omega⟩]'(Nat.lt_of_succ_lt (hbx _)) := by
    rw [rect.hx1, (ext.hst_orig ⟨1, by omega⟩).2.1, (ext.hcrop_P (sel ⟨1, by omega⟩)).2.2.2.2.2.1]
  have hxR_eq_rad : rc.emb.vEmb rect.xR = (radX ⟨8 * n - 2, by omega⟩).verts[bx ⟨8 * n - 2, by omega⟩]'(Nat.lt_of_succ_lt (hbx _)) := by
    rw [rect.hxR, (ext.hst_orig ⟨8 * n - 2, by omega⟩).2.1, (ext.hcrop_P (sel ⟨8 * n - 2, by omega⟩)).2.2.2.2.2.1]
  have hyR_eq_rad : rc.emb.vEmb rect.yR = (radY ⟨8 * n - 2, by omega⟩).verts[by_ ⟨8 * n - 2, by omega⟩]'(Nat.lt_of_succ_lt (hby _)) := by
    rw [rect.hyR, (ext.hst_orig ⟨8 * n - 2, by omega⟩).2.2, (ext.hcrop_P (sel ⟨8 * n - 2, by omega⟩)).2.2.2.2.2.2.1]
  have hy1_eq_rad : rc.emb.vEmb rect.y1 = (radY ⟨1, by omega⟩).verts[by_ ⟨1, by omega⟩]'(Nat.lt_of_succ_lt (hby _)) := by
    rw [rect.hy1, (ext.hst_orig ⟨1, by omega⟩).2.2, (ext.hcrop_P (sel ⟨1, by omega⟩)).2.2.2.2.2.2.1]
  have hx1_mem_R : rc.emb.vEmb rect.x1 ∈ (R_all (iX0 (sel ⟨1, by omega⟩))).verts := by rw [hRa_X, hx1_eq_rad]; exact List.getElem_mem _
  have hxR_mem_R : rc.emb.vEmb rect.xR ∈ (R_all (iX0 (sel ⟨8 * n - 2, by omega⟩))).verts := by rw [hRa_X, hxR_eq_rad]; exact List.getElem_mem _
  have hyR_mem_R : rc.emb.vEmb rect.yR ∈ (R_all (iY0 (sel ⟨8 * n - 2, by omega⟩))).verts := by rw [hRa_Y, hyR_eq_rad]; exact List.getElem_mem _
  have hy1_mem_R : rc.emb.vEmb rect.y1 ∈ (R_all (iY0 (sel ⟨1, by omega⟩))).verts := by rw [hRa_Y, hy1_eq_rad]; exact List.getElem_mem _
  have hx1_Ω : rc.emb.vEmb rect.x1 ∈ rc.Ω_g := hx1_eq_rad.symm ▸ ext.hbX0_Ω _
  have hxR_Ω : rc.emb.vEmb rect.xR ∈ rc.Ω_g := hxR_eq_rad.symm ▸ ext.hbX0_Ω _
  have hyR_Ω : rc.emb.vEmb rect.yR ∈ rc.Ω_g := hyR_eq_rad.symm ▸ ext.hbY0_Ω _
  have hy1_Ω : rc.emb.vEmb rect.y1 ∈ rc.Ω_g := hy1_eq_rad.symm ▸ ext.hbY0_Ω _
  have hsel_pos : ∀ k : Fin (8 * n), 1 ≤ k.1 → iX0 ⟨0, hmP_pos⟩ < iX0 (sel k) := fun k hk =>
    Fin.mk_lt_mk.mpr (by change 0 < (sel k).1; have hlt : (sel ⟨0, by omega⟩).1 < (sel k).1 := ext.hsel_mono (Fin.mk_lt_mk.mpr hk); omega)
  -- `radX 0` contacts with `rc.Ω_g` land in `inG2`:
  have hradX0_inG2 : ∀ v ∈ (radX ⟨0, by omega⟩).verts, v ∈ rc.Ω_g → v ∈ inG2 := by
    intro v hvR hvΩ
    by_cases h0 : (sel ⟨0, by omega⟩).1 = 0
    · by_cases hvx0 : v = ext.x0_v
      · refine hLΩ_inG2 v hvΩ (Or.inr ?_)
        rw [hvx0, hix0]
        have hne : rc.emb.vEmb rect.x1 ≠ ext.x0_v := fun h =>
          Set.disjoint_left.mp (hRa_disj (iX0 ⟨0, hmP_pos⟩) (iX0 (sel ⟨1, by omega⟩)) (ne_of_lt (hsel_pos ⟨1, by omega⟩ le_rfl)))
            (by rw [hRa_X, ext.hx0_v]; exact List.getElem_mem _) (h ▸ hx1_mem_R)
        have hlt := List.idxOf_lt_length_iff.mpr ((hLΩ_mem _).mpr hx1_Ω)
        by_contra hle; have ha00 : a0 = 0 := by change ¬ 0 < a0 at hle; omega
        have h1 : L_Ω[0]'(by omega) = rc.emb.vEmb rect.x1 := by
          convert List.getElem_idxOf hlt using 2; exact ha00.symm
        have h2 : L_Ω[0]'(by omega) = ext.x0_v := by
          convert List.getElem_idxOf (List.idxOf_lt_length_iff.mpr ((hLΩ_mem ext.x0_v).mpr hx0_Ω)) using 2; exact hix0.symm
        exact hne (h1.symm.trans h2)
      · have hvR0 : v ∈ (R_all (iX0 ⟨0, hmP_pos⟩)).verts := by
          rw [hRa_X]; have heq : sel ⟨0, by omega⟩ = ⟨0, hmP_pos⟩ := Fin.ext h0; rwa [← heq]
        obtain ⟨qv, hqv_lo, hqv_hi, hqv_lt, hqv_eq⟩ := (ext.hcont_g (iX0 ⟨0, hmP_pos⟩) v).mp ⟨hvR0, htr_sub ((rc.hΩ_track v).mp hvΩ)⟩
        obtain ⟨qx0, hqx0_lo, hqx0_hi, hqx0_lt, hqx0_eq⟩ := (ext.hcont_g (iX0 ⟨0, hmP_pos⟩) ext.x0_v).mp
          ⟨by change ext.x0_v ∈ (R_all (iX0 ⟨0, hmP_pos⟩)).verts; rw [hRa_X, ext.hx0_v]; exact List.getElem_mem _, htr_sub ((rc.hΩ_track ext.x0_v).mp hx0_Ω)⟩
        obtain ⟨qx1, hqx1_lo, _, hqx1_lt, hqx1_eq⟩ := (ext.hcont_g (iX0 (sel ⟨1, by omega⟩)) (rc.emb.vEmb rect.x1)).mp ⟨hx1_mem_R, htr_sub ((rc.hΩ_track _).mp hx1_Ω)⟩
        obtain ⟨qy1, hqy1_lo, _, hqy1_lt, hqy1_eq⟩ := (ext.hcont_g (iY0 (sel ⟨1, by omega⟩)) (rc.emb.vEmb rect.y1)).mp ⟨hy1_mem_R, htr_sub ((rc.hΩ_track _).mp hy1_Ω)⟩
        have hq_ne : qv ≠ qx0 := fun h => hvx0 (hqv_eq.symm.trans ((by congr 1 : (Cori_g.rotate ext.rot_g)[qv]'hqv_lt = (Cori_g.rotate ext.rot_g)[qx0]'hqx0_lt).trans hqx0_eq))
        rcases lt_or_gt_of_ne hq_ne with hlt | hgt
        · have hqx0_lt_y1 : qx0 < qy1 := lt_of_le_of_lt hqx0_hi (lt_of_lt_of_le (ext.hhi_g _ _ (Fin.mk_lt_mk.mpr (by dsimp [iX0, iY0]; omega))) hqy1_lo)
          have h3 := hsub3_cori hqv_lt hqx0_lt hqy1_lt hlt hqx0_lt_y1 hqv_eq hqx0_eq hqy1_eq
          have hcs1 : CyclicSublist [v, ext.x0_v, rc.emb.vEmb rect.y1] rc.Ω_g :=
            cyclicSublist_of_subset hCori_g_nd ⟨ext.rot_g, h3⟩ rc.hΩ_cyc
              (by intro w hw; simp at hw; rcases hw with rfl | rfl | rfl; exact hvΩ; exact hx0_Ω; exact hy1_Ω)
          have hcyc : CyclicSublist [ext.x0_v, rc.emb.vEmb rect.y1, v] rc.Ω_g := by
            obtain ⟨hsub_rot, hrot_v⟩ := cyclicSublist_rotate_head rc.hΩ_nd hcs1
            cases hM : rc.Ω_g.rotate (rc.Ω_g.idxOf v) with
            | nil => simp [hM] at hrot_v
            | cons a tl =>
              simp [hM] at hrot_v; subst a; rw [hM] at hsub_rot
              have htl_sub : [ext.x0_v, rc.emb.vEmb rect.y1].Sublist tl := by
                cases hsub_rot with
                | cons _ h' => exact (List.nodup_cons.mp (hM ▸ List.nodup_rotate.mpr rc.hΩ_nd) |>.1 (h'.subset List.mem_cons_self)).elim
                | cons_cons _ h' => exact h'
              refine ⟨rc.Ω_g.idxOf v + 1, ?_⟩
              rw [← List.rotate_rotate, hM, List.rotate_cons_succ, List.rotate_zero]
              exact htl_sub.append (List.Sublist.refl [v])
          exact hLΩ_inG2 v hvΩ (Or.inl (Wall.sublist_idxOf_lt (cyclicSublist_rotate_head rc.hΩ_nd hcyc).1 hLΩ_nd (i := 1) (j := 2) (by simp) (by simp) (by omega)))
        · have hqv_lt_x1 : qv < qx1 := lt_of_le_of_lt hqv_hi (lt_of_lt_of_le (ext.hhi_g _ _ (hsel_pos ⟨1, by omega⟩ le_rfl)) hqx1_lo)
          have h3 := hsub3_cori hqx0_lt hqv_lt hqx1_lt hgt hqv_lt_x1 hqx0_eq hqv_eq hqx1_eq
          have hcyc := cyclicSublist_of_subset hCori_g_nd ⟨ext.rot_g, h3⟩ rc.hΩ_cyc
            (by intro w hw; simp at hw; rcases hw with rfl | rfl | rfl; exact hx0_Ω; exact hvΩ; exact hx1_Ω)
          exact hLΩ_inG2 v hvΩ (Or.inr (Wall.sublist_idxOf_lt (cyclicSublist_rotate_head rc.hΩ_nd hcyc).1 hLΩ_nd (i := 1) (j := 2) (by simp) (by simp) (by omega)))
    · exact hLΩ_inG2 v hvΩ (Or.inr (hLΩ_lt_of_K (t₁ := iX0 (sel ⟨0, by omega⟩)) (t₂ := iX0 (sel ⟨1, by omega⟩))
        (Fin.mk_lt_mk.mpr (by dsimp [iX0]; omega))
        (Fin.mk_lt_mk.mpr (ext.hsel_mono (Fin.mk_lt_mk.mpr (by omega))))
        (by rw [hRa_X]; exact hvR) hvΩ hx1_mem_R hx1_Ω))
  -- Inner path `rc.Ω_g` contacts land in `inX`/`inY`:
  have hbx_Ω_inX : ∀ k : Fin (8 * n), 2 ≤ k.1 → k.1 ≤ 8 * n - 3 →
      ∀ v ∈ ((radX k).subpath 0 (bx k)).verts, v ∈ rc.Ω_g → v ∈ rect.inX.map rc.emb.vEmb := by
    intro k hk1 hk2 v hv hvΩ
    have hvR : v ∈ (R_all (iX0 (sel k))).verts := by
      rw [hRa_X]; obtain ⟨q, _, _, hq, rfl⟩ := (Path.mem_subpath_verts_iff (Nat.zero_le _) (Nat.lt_of_succ_lt (hbx k)) v).mp hv; exact List.getElem_mem hq
    exact hLΩ_inX v hvΩ
      (hLΩ_lt_of_K (hsel_pos ⟨1, by omega⟩ le_rfl)
        (Fin.mk_lt_mk.mpr (by have hlt : (sel ⟨1, by omega⟩).1 < (sel k).1 := ext.hsel_mono (Fin.mk_lt_mk.mpr (by omega)); omega))
        hx1_mem_R hx1_Ω hvR hvΩ)
      (hLΩ_lt_of_K (hsel_pos k (by omega))
        (Fin.mk_lt_mk.mpr (by have hlt : (sel k).1 < (sel ⟨8 * n - 2, by omega⟩).1 := ext.hsel_mono (Fin.mk_lt_mk.mpr (by omega)); omega))
        hvR hvΩ hxR_mem_R hxR_Ω)
  have hby_Ω_inY : ∀ k : Fin (8 * n), 2 ≤ k.1 → k.1 ≤ 8 * n - 3 →
      ∀ v ∈ ((radY k).subpath 0 (by_ k)).verts, v ∈ rc.Ω_g → v ∈ rect.inY.map rc.emb.vEmb := by
    intro k hk1 hk2 v hv hvΩ
    have hvR : v ∈ (R_all (iY0 (sel k))).verts := by
      rw [hRa_Y]; obtain ⟨q, _, _, hq, rfl⟩ := (Path.mem_subpath_verts_iff (Nat.zero_le _) (Nat.lt_of_succ_lt (hby k)) v).mp hv; exact List.getElem_mem hq
    exact hLΩ_inY v hvΩ
      (hLΩ_lt_of_K (Fin.mk_lt_mk.mpr (by omega))
        (Fin.mk_lt_mk.mpr (by have hlt : (sel k).1 < (sel ⟨8 * n - 2, by omega⟩).1 := ext.hsel_mono (Fin.mk_lt_mk.mpr (by omega)); have := (sel ⟨8 * n - 2, by omega⟩).2; omega))
        hyR_mem_R hyR_Ω hvR hvΩ)
      (hLΩ_lt_of_K (Fin.mk_lt_mk.mpr (by omega))
        (Fin.mk_lt_mk.mpr (by have hlt : (sel ⟨1, by omega⟩).1 < (sel k).1 := ext.hsel_mono (Fin.mk_lt_mk.mpr (by omega)); have := (sel k).2; omega))
        hvR hvΩ hy1_mem_R hy1_Ω)
  -- `fullRail` vertices equal `(P_paths (sel k)).verts` and meet `st.rails k` only at `bx/by_`:
  have hfull_verts : ∀ k : Fin (8 * n), ∀ v,
      v ∈ ((((radX k).subpath 0 (bx k)).append (rc.emb.pushPath (st.rails k))).append ((radY k).subpath 0 (by_ k)).reverse).verts ↔
      v ∈ (P_paths (sel k)).verts := by
    intro k v
    have hcr := ext.hcrop_P (sel k)
    have hP_len : bx k + by_ k + 1 < (P_paths (sel k)).verts.length := hcr.1
    have hpush_v : (rc.emb.pushPath (st.rails k)).verts = ((P_paths (sel k)).subpath (bx k) ((P_paths (sel k)).verts.length - 1 - by_ k)).verts := by
      rw [← hcr.2.2.2.2.2.2.2]; dsimp only [SocietyEmbed.pushPath, bx, by_]; rw [(ext.hst_orig k).1]
    have hpx_v : ∀ w, w ∈ ((radX k).subpath 0 (bx k)).verts ↔ ∃ q ≤ bx k, ∃ hq : q < (P_paths (sel k)).verts.length, (P_paths (sel k)).verts[q]'hq = w := by
      intro w; rw [Path.mem_subpath_verts_iff (Nat.zero_le _) (Nat.lt_of_succ_lt (hbx k))]
      constructor
      · rintro ⟨q, _, hq2, _, rfl⟩; obtain ⟨hqm, heq⟩ := hcr.2.1 q hq2; exact ⟨q, hq2, hqm, heq⟩
      · rintro ⟨q, hq2, _, rfl⟩; obtain ⟨_, heq⟩ := hcr.2.1 q hq2; exact ⟨q, Nat.zero_le q, hq2, by have := hbx k; omega, heq.symm⟩
    have hpy_v : ∀ w, w ∈ ((radY k).subpath 0 (by_ k)).verts ↔
        ∃ q ≤ by_ k, ∃ hq : (P_paths (sel k)).verts.length - 1 - q < (P_paths (sel k)).verts.length,
          (P_paths (sel k)).verts[(P_paths (sel k)).verts.length - 1 - q]'hq = w := by
      intro w; rw [Path.mem_subpath_verts_iff (Nat.zero_le _) (Nat.lt_of_succ_lt (hby k))]
      constructor
      · rintro ⟨q, _, hq2, _, rfl⟩; obtain ⟨hqm, heq⟩ := hcr.2.2.1 q hq2; exact ⟨q, hq2, by omega, heq⟩
      · rintro ⟨q, hq2, _, rfl⟩; obtain ⟨_, heq⟩ := hcr.2.2.1 q hq2; exact ⟨q, Nat.zero_le q, hq2, by have := hby k; omega, heq.symm⟩
    have hmem_app : v ∈ ((((radX k).subpath 0 (bx k)).append (rc.emb.pushPath (st.rails k))).append ((radY k).subpath 0 (by_ k)).reverse).verts ↔
        v ∈ ((radX k).subpath 0 (bx k)).verts ∨ v ∈ (rc.emb.pushPath (st.rails k)).verts ∨ v ∈ ((radY k).subpath 0 (by_ k)).verts := by
      simp only [Path.append, Path.reverse, List.mem_append]
      constructor
      · rintro ((h | h) | h)
        · exact Or.inl h
        · exact Or.inr (Or.inl (List.mem_of_mem_tail h))
        · exact Or.inr (Or.inr (List.mem_reverse.mp (List.mem_of_mem_tail h)))
      · rintro (h | h | h)
        · exact Or.inl (Or.inl h)
        · by_cases hf : v = (rc.emb.pushPath (st.rails k)).first
          · left; left; rw [hf]
            have hf' : (rc.emb.pushPath (st.rails k)).first = (radX k).verts[bx k]'(Nat.lt_of_succ_lt (hbx k)) := by
              have hf1 : (rc.emb.pushPath (st.rails k)).first = rc.emb.vEmb (st.rails k).first := by
                cases hvs : (st.rails k).verts with | nil => exact ((ext.hst_paths k).1 hvs).elim | cons x xs =>
                  simp [SocietyEmbed.pushPath, Path.first, hvs]
              rw [hf1, (ext.hst_orig k).2.1]; exact hcr.2.2.2.2.2.1
            rw [hf']; exact (Path.mem_subpath_verts_iff (Nat.zero_le _) (Nat.lt_of_succ_lt (hbx k)) _).mpr ⟨bx k, Nat.zero_le _, le_rfl, Nat.lt_of_succ_lt (hbx k), rfl⟩
          · left; right
            cases hvs : (rc.emb.pushPath (st.rails k)).verts with
            | nil => rw [hvs] at h; exact (List.not_mem_nil h).elim
            | cons x xs =>
              rw [hvs] at h; simp only [List.tail_cons]
              exact (List.mem_cons.mp h).resolve_left fun hxv => hf (by simp [Path.first, hvs, hxv])
        · by_cases hl : v = (radY k).verts[by_ k]'(Nat.lt_of_succ_lt (hby k))
          · rw [hl]
            have hmem_m : (radY k).verts[by_ k]'(Nat.lt_of_succ_lt (hby k)) ∈ (rc.emb.pushPath (st.rails k)).verts := by
              rw [hpush_v]
              exact (Path.mem_subpath_verts_iff (by omega) (by omega) _).mpr ⟨(P_paths (sel k)).verts.length - 1 - by_ k, by omega, le_rfl, by omega, (hcr.2.2.1 (by_ k) le_rfl).2⟩
            cases hvs : (rc.emb.pushPath (st.rails k)).verts with
            | nil => rw [hvs] at hmem_m; exact (List.not_mem_nil hmem_m).elim
            | cons x xs =>
              rw [hvs] at hmem_m
              rcases List.mem_cons.mp hmem_m with hxv | hxs
              · exfalso
                have hx_eq : x = (radX k).verts[bx k]'(Nat.lt_of_succ_lt (hbx k)) := by
                  have h1 : (rc.emb.pushPath (st.rails k)).first = x := by simp [Path.first, hvs]
                  have hf1 : (rc.emb.pushPath (st.rails k)).first = rc.emb.vEmb (st.rails k).first := by
                    cases hst_v : (st.rails k).verts with | nil => exact ((ext.hst_paths k).1 hst_v).elim | cons a as =>
                      simp [SocietyEmbed.pushPath, Path.first, hst_v]
                  rw [← h1, hf1, (ext.hst_orig k).2.1]; exact hcr.2.2.2.2.2.1
                have hm1 : (radX k).verts[bx k]'(Nat.lt_of_succ_lt (hbx k)) ∈ (R_all (iX0 (sel k))).verts := by
                  rw [hRa_X]; exact List.getElem_mem _
                have hm2 : (radX k).verts[bx k]'(Nat.lt_of_succ_lt (hbx k)) ∈ (R_all (iY0 (sel k))).verts := by
                  rw [hRa_Y, ← hx_eq, ← hxv]; exact List.getElem_mem _
                exact Set.disjoint_left.mp (hRa_disj (iX0 (sel k)) (iY0 (sel k)) (by intro h; have := congrArg Fin.val h; dsimp [iX0, iY0] at this; omega)) hm1 hm2
              · exact Or.inl (Or.inr (by simp [hxs]))
          · right
            have hr_mem : v ∈ ((radY k).subpath 0 (by_ k)).verts.reverse := List.mem_reverse.mpr h
            cases hvs : ((radY k).subpath 0 (by_ k)).verts.reverse with
            | nil => rw [hvs] at hr_mem; exact (List.not_mem_nil hr_mem).elim
            | cons x xs =>
              rw [hvs] at hr_mem; simp only [List.tail_cons]
              refine (List.mem_cons.mp hr_mem).resolve_left fun hxv => hl ?_
              have hx_eq : x = ((radY k).subpath 0 (by_ k)).last := by
                have h1 : ((radY k).subpath 0 (by_ k)).reverse.first = x := by simp [Path.reverse, Path.first, hvs]
                rw [← h1]; exact Path.reverse_first (Path.subpath_isPathIn (hRadY₀_orth (sel k)).1.1 (Nat.zero_le _) (Nat.lt_of_succ_lt (hby k))).1
              rw [hxv, hx_eq]; exact Path.subpath_last (Nat.zero_le _) (Nat.lt_of_succ_lt (hby k))
    rw [hmem_app, hpush_v, hpx_v, hpy_v, Path.mem_subpath_verts_iff (by omega) (by omega)]
    constructor
    · rintro (⟨q, _, hq, rfl⟩ | ⟨q, _, _, hq, rfl⟩ | ⟨q, _, hq, rfl⟩) <;> exact List.getElem_mem hq
    · intro hv; obtain ⟨q, hq, rfl⟩ := List.mem_iff_getElem.mp hv
      by_cases h1 : q ≤ bx k
      · exact Or.inl ⟨q, h1, hq, rfl⟩
      · by_cases h2 : q ≤ (P_paths (sel k)).verts.length - 1 - by_ k
        · exact Or.inr (Or.inl ⟨q, by omega, h2, hq, rfl⟩)
        · refine Or.inr (Or.inr ⟨(P_paths (sel k)).verts.length - 1 - q, by omega, by omega, ?_⟩); congr 1; omega
  have hbx_disj_self : ∀ k : Fin (8 * n), ∀ v ∈ ((radX k).subpath 0 (bx k)).verts, v ∈ (rc.emb.pushPath (st.rails k)).verts →
      v = (radX k).verts[bx k]'(Nat.lt_of_succ_lt (hbx k)) := by
    intro k v hv1 hv2
    have hcr := ext.hcrop_P (sel k)
    have hP_len : bx k + by_ k + 1 < (P_paths (sel k)).verts.length := hcr.1
    obtain ⟨q1, _, hq1_le, _, rfl⟩ := (Path.mem_subpath_verts_iff (Nat.zero_le _) (Nat.lt_of_succ_lt (hbx k)) v).mp hv1
    have hpush_v : (rc.emb.pushPath (st.rails k)).verts = ((P_paths (sel k)).subpath (bx k) ((P_paths (sel k)).verts.length - 1 - by_ k)).verts := by
      rw [← hcr.2.2.2.2.2.2.2]; dsimp only [SocietyEmbed.pushPath, bx, by_]; rw [(ext.hst_orig k).1]
    rw [hpush_v] at hv2
    obtain ⟨q2, hq2_lo, _, _, hq2_eq⟩ := (Path.mem_subpath_verts_iff (by omega) (by omega) _).mp hv2
    obtain ⟨_, hq1_eq⟩ := hcr.2.1 q1 hq1_le
    have hidx_eq : q1 = q2 := (List.Nodup.getElem_inj_iff (hL_path _ (hP_in_crop (sel k)).1).2.1).mp (hq1_eq.trans hq2_eq.symm)
    have : q1 = bx k := by omega
    congr 1
  have hby_disj_self : ∀ k : Fin (8 * n), ∀ v ∈ ((radY k).subpath 0 (by_ k)).verts, v ∈ (rc.emb.pushPath (st.rails k)).verts →
      v = (radY k).verts[by_ k]'(Nat.lt_of_succ_lt (hby k)) := by
    intro k v hv1 hv2
    have hcr := ext.hcrop_P (sel k)
    have hP_len : bx k + by_ k + 1 < (P_paths (sel k)).verts.length := hcr.1
    obtain ⟨q1, _, hq1_le, _, rfl⟩ := (Path.mem_subpath_verts_iff (Nat.zero_le _) (Nat.lt_of_succ_lt (hby k)) v).mp hv1
    have hpush_v : (rc.emb.pushPath (st.rails k)).verts = ((P_paths (sel k)).subpath (bx k) ((P_paths (sel k)).verts.length - 1 - by_ k)).verts := by
      rw [← hcr.2.2.2.2.2.2.2]; dsimp only [SocietyEmbed.pushPath, bx, by_]; rw [(ext.hst_orig k).1]
    rw [hpush_v] at hv2
    obtain ⟨q2, _, hq2_hi, _, hq2_eq⟩ := (Path.mem_subpath_verts_iff (by omega) (by omega) _).mp hv2
    obtain ⟨_, hq1_eq⟩ := hcr.2.2.1 q1 hq1_le
    have hidx_eq : (P_paths (sel k)).verts.length - 1 - q1 = q2 := (List.Nodup.getElem_inj_iff (hL_path _ (hP_in_crop (sel k)).1).2.1).mp (hq1_eq.trans hq2_eq.symm)
    have : q1 = by_ k := by omega
    congr 1
  -- Bounding-path sides and `hbx_E`, `hby_E`, and extreme prefixes `tXR..tY1`:
  have hpush_in_P : ∀ (k : Fin (8 * n)) (v : ℕ), v ∈ (rc.emb.pushPath (st.rails k)).verts → v ∈ (P_paths (sel k)).verts := by
    intro k v hv
    have hm : v ∈ (rc.emb.pushPath (pullPath rc.vInv rc.eInv ((P_paths (sel k)).subpath (bx k) ((P_paths (sel k)).verts.length - 1 - by_ k)))).verts := by
      simp only [SocietyEmbed.pushPath] at hv ⊢; rwa [← (ext.hst_orig k).1]
    rw [(ext.hcrop_P (sel k)).2.2.2.2.2.2.2] at hm
    obtain ⟨q, _, _, hq, heq⟩ := (Path.mem_subpath_verts_iff (by have := (ext.hcrop_P (sel k)).1; omega) (by have := (ext.hcrop_P (sel k)).1; omega) _).mp hm
    exact heq ▸ List.getElem_mem hq
  have hsides_push : ∀ w ∈ [rect.x1] ++ [rect.xR] ++ rect.inR ++ [rect.yR] ++ [rect.y1] ++ rect.inL,
      rc.emb.vEmb w ∈ (rc.emb.pushPath (st.rails ⟨1, by omega⟩)).verts ∨
      rc.emb.vEmb w ∈ (rc.emb.pushPath (st.rails ⟨8 * n - 2, by omega⟩)).verts := by
    intro w hw
    have hf_m : ∀ k', (st.rails k').first ∈ (st.rails k').verts := fun k' => by
      have hp := List.length_pos_of_ne_nil (ext.hst_paths k').1
      unfold Path.first; rw [List.headD_eq_head?, List.head?_eq_getElem?, List.getElem?_eq_getElem hp]; exact List.getElem_mem hp
    have hl_m : ∀ k', (st.rails k').last ∈ (st.rails k').verts := fun k' => by
      have hp := List.length_pos_of_ne_nil (ext.hst_paths k').1
      unfold Path.last; rw [List.getLastD_eq_getLast?, List.getLast?_eq_getElem?, List.getElem?_eq_getElem (Nat.sub_lt hp Nat.zero_lt_one)]; exact List.getElem_mem _
    simp only [List.mem_append, List.mem_singleton] at hw
    rcases hw with ((((rfl | rfl) | hR') | rfl) | rfl) | hL'
    · exact Or.inl (List.mem_map_of_mem (rect.hx1 ▸ hf_m _))
    · exact Or.inr (List.mem_map_of_mem (rect.hxR ▸ hf_m _))
    · exact Or.inr (List.mem_map_of_mem ((Path.mem_inner_iff (ext.hst_paths _).2.1 (ext.hst_paths _).1 w).mp (rect.hR_sub w hR')).1)
    · exact Or.inr (List.mem_map_of_mem (rect.hyR ▸ hl_m _))
    · exact Or.inl (List.mem_map_of_mem (rect.hy1 ▸ hl_m _))
    · exact Or.inl (List.mem_map_of_mem ((Path.mem_inner_iff (ext.hst_paths _).2.1 (ext.hst_paths _).1 w).mp (rect.hL_sub w hL')).1)
  have hlt_off_sides_X : ∀ (k : Fin (8 * n)) (t : ℕ) (ht : t < bx k),
      ∀ u ∈ [rect.x1] ++ [rect.xR] ++ rect.inR ++ [rect.yR] ++ [rect.y1] ++ rect.inL,
      (radX k).verts[t]'(by have := hbx k; omega) ≠ rc.emb.vEmb u := by
    intro k t ht u hu heq
    have hmem_k : (radX k).verts[t]'(by have := hbx k; omega) ∈ (P_paths (sel k)).verts := by
      obtain ⟨hqm, hqe⟩ := (ext.hcrop_P (sel k)).2.1 t (le_of_lt ht); exact hqe ▸ List.getElem_mem hqm
    have hself : ∀ (k' : Fin (8 * n)), k' = k → rc.emb.vEmb u ∈ (rc.emb.pushPath (st.rails k')).verts → False := by
      intro k' hk' hup; subst hk'
      have h1 := hbx_disj_self k' ((radX k').verts[t]'(by have := hbx k'; omega))
        ((Path.mem_subpath_verts_iff (Nat.zero_le _) (Nat.lt_of_succ_lt (hbx k')) _).mpr ⟨t, Nat.zero_le t, le_of_lt ht, by have := hbx k'; omega, rfl⟩)
        (heq.symm ▸ hup)
      have := (List.Nodup.getElem_inj_iff (hRadX₀_orth (sel k')).1.1.2.1).mp h1; omega
    rcases hsides_push u hu with h1 | hR'
    · by_cases hk : k = ⟨1, by omega⟩
      · exact hself _ hk.symm h1
      · exact Set.disjoint_left.mp (hP_disj (sel k) (sel ⟨1, by omega⟩) (fun h => hk (ext.hsel_mono.injective h))) hmem_k (heq ▸ hpush_in_P _ _ h1)
    · by_cases hk : k = ⟨8 * n - 2, by omega⟩
      · exact hself _ hk.symm hR'
      · exact Set.disjoint_left.mp (hP_disj (sel k) (sel ⟨8 * n - 2, by omega⟩) (fun h => hk (ext.hsel_mono.injective h))) hmem_k (heq ▸ hpush_in_P _ _ hR')
  have hlt_off_sides_Y : ∀ (k : Fin (8 * n)) (t : ℕ) (ht : t < by_ k),
      ∀ u ∈ [rect.x1] ++ [rect.xR] ++ rect.inR ++ [rect.yR] ++ [rect.y1] ++ rect.inL,
      (radY k).verts[t]'(by have := hby k; omega) ≠ rc.emb.vEmb u := by
    intro k t ht u hu heq
    have hmem_k : (radY k).verts[t]'(by have := hby k; omega) ∈ (P_paths (sel k)).verts := by
      obtain ⟨hqm, hqe⟩ := (ext.hcrop_P (sel k)).2.2.1 t (le_of_lt ht)
      exact hqe ▸ List.getElem_mem (by have := (ext.hcrop_P (sel k)).1; omega)
    have hself : ∀ (k' : Fin (8 * n)), k' = k → rc.emb.vEmb u ∈ (rc.emb.pushPath (st.rails k')).verts → False := by
      intro k' hk' hup; subst hk'
      have h1 := hby_disj_self k' ((radY k').verts[t]'(by have := hby k'; omega))
        ((Path.mem_subpath_verts_iff (Nat.zero_le _) (Nat.lt_of_succ_lt (hby k')) _).mpr ⟨t, Nat.zero_le t, le_of_lt ht, by have := hby k'; omega, rfl⟩)
        (heq.symm ▸ hup)
      have := (List.Nodup.getElem_inj_iff (hRadY₀_orth (sel k')).1.1.2.1).mp h1; omega
    rcases hsides_push u hu with h1 | hR'
    · by_cases hk : k = ⟨1, by omega⟩
      · exact hself _ hk.symm h1
      · exact Set.disjoint_left.mp (hP_disj (sel k) (sel ⟨1, by omega⟩) (fun h => hk (ext.hsel_mono.injective h))) hmem_k (heq ▸ hpush_in_P _ _ h1)
    · by_cases hk : k = ⟨8 * n - 2, by omega⟩
      · exact hself _ hk.symm hR'
      · exact Set.disjoint_left.mp (hP_disj (sel k) (sel ⟨8 * n - 2, by omega⟩) (fun h => hk (ext.hsel_mono.injective h))) hmem_k (heq ▸ hpush_in_P _ _ hR')
  have hinX_V : ∀ v ∈ rect.inX.map rc.emb.vEmb, v ∈ rc.emb.vEmb '' rect.V_rect := fun v hv => by
    obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hv
    have hm' : some u ∈ rect.M_rect.faceLabs rect.f_rect := by rw [rect.hf_labs]; apply List.mem_map_of_mem; simp [hu]
    simp only [NodeMap.faceLabs, List.mem_map] at hm'; obtain ⟨z, _, hz⟩ := hm'; exact ⟨u, rect.hnodes_sub u ⟨z, hz⟩, rfl⟩
  have hinY_V : ∀ v ∈ rect.inY.map rc.emb.vEmb, v ∈ rc.emb.vEmb '' rect.V_rect := fun v hv => by
    obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hv
    have hm' : some u ∈ rect.M_rect.faceLabs rect.f_rect := by rw [rect.hf_labs]; apply List.mem_map_of_mem; simp [hu]
    simp only [NodeMap.faceLabs, List.mem_map] at hm'; obtain ⟨z, _, hz⟩ := hm'; exact ⟨u, rect.hnodes_sub u ⟨z, hz⟩, rfl⟩
  have hrad_noZ_X : ∀ (k : Fin (8 * n)) (t : ℕ) (ht : t ≤ bx k),
      (radX k).verts[t]'(by have := hbx k; omega) ∉ ext.Z_g.image rc.emb.vEmb := fun k =>
    rad_prefix_miss_Z1 T hR hCyl arcChoice hs hN (Fin.mk_lt_mk.mpr (by simp [Wall.lemma106L]; omega))
      (fun z hz => (hZ1_miss_rpen z hz).2) (hRadX₀_orth (sel k)) (Nat.lt_of_succ_lt (hbx k)) (ext.hbX0_Cg (sel k))
  have hrad_noZ_Y : ∀ (k : Fin (8 * n)) (t : ℕ) (ht : t ≤ by_ k),
      (radY k).verts[t]'(by have := hby k; omega) ∉ ext.Z_g.image rc.emb.vEmb := fun k =>
    rad_prefix_miss_Z1 T hR hCyl arcChoice hs hN (Fin.mk_lt_mk.mpr (by simp [Wall.lemma106L]; omega))
      (fun z hz => (hZ1_miss_rpen z hz).2) (hRadY₀_orth (sel k)) (Nat.lt_of_succ_lt (hby k)) (ext.hbY0_Cg (sel k))
  have hbx_E : ∀ k : Fin (8 * n), 2 ≤ k.1 → k.1 ≤ 8 * n - 3 →
      ∀ e ∈ ((radX k).subpath 0 (bx k)).edges, e ∈ (T.outerSubgraph arcChoice rc.Γ_g).edges ∨ e ∈ rc.emb.eEmb '' rect.E_rect := fun k hk1 hk2 =>
    rad_prefix_edges_in_mixed T hR hCyl arcChoice hs hN rc rect (hRadX₀_orth (sel k)) (Nat.lt_of_succ_lt (hbx k))
      (hrad_noZ_X k) (hlt_off_sides_X k) (fun t ht hvΩ => hinX_V _ (hbx_Ω_inX k hk1 hk2 _
        ((Path.mem_subpath_verts_iff (Nat.zero_le _) (Nat.lt_of_succ_lt (hbx k)) _).mpr ⟨t, Nat.zero_le t, le_of_lt ht, by have := hbx k; omega, rfl⟩) hvΩ))
  have hby_E : ∀ k : Fin (8 * n), 2 ≤ k.1 → k.1 ≤ 8 * n - 3 →
      ∀ e ∈ ((radY k).subpath 0 (by_ k)).edges, e ∈ (T.outerSubgraph arcChoice rc.Γ_g).edges ∨ e ∈ rc.emb.eEmb '' rect.E_rect := fun k hk1 hk2 =>
    rad_prefix_edges_in_mixed T hR hCyl arcChoice hs hN rc rect (hRadY₀_orth (sel k)) (Nat.lt_of_succ_lt (hby k))
      (hrad_noZ_Y k) (hlt_off_sides_Y k) (fun t ht hvΩ => hinY_V _ (hby_Ω_inY k hk1 hk2 _
        ((Path.mem_subpath_verts_iff (Nat.zero_le _) (Nat.lt_of_succ_lt (hby k)) _).mpr ⟨t, Nat.zero_le t, le_of_lt ht, by have := hby k; omega, rfl⟩) hvΩ))
  -- Extreme prefixes `tXR..tY1`:
  obtain ⟨tXM, htXM_le, htXM_Ω, htXM_min⟩ := first_contact_le (Nat.lt_of_succ_lt (hbx ⟨8 * n - 1, by omega⟩)) (· ∈ rc.Ω_g) (ext.hbX0_Ω _)
  obtain ⟨tYM, htYM_le, htYM_Ω, htYM_min⟩ := first_contact_le (Nat.lt_of_succ_lt (hby ⟨8 * n - 1, by omega⟩)) (· ∈ rc.Ω_g) (ext.hbY0_Ω _)
  obtain ⟨tX0, htX0_le, htX0_Ω, htX0_min⟩ := first_contact_le (Nat.lt_of_succ_lt (hbx ⟨0, by omega⟩)) (· ∈ rc.Ω_g) (ext.hbX0_Ω _)
  obtain ⟨tY0, htY0_le, htY0_Ω, htY0_min⟩ := first_contact_le (Nat.lt_of_succ_lt (hby ⟨0, by omega⟩)) (· ∈ rc.Ω_g) (ext.hbY0_Ω _)
  obtain ⟨tXR, htXR_le, htXR_op1, htXR_min⟩ := first_contact_le (Nat.lt_of_succ_lt (hbx ⟨8 * n - 2, by omega⟩))
    (fun v => v = rc.emb.vEmb rect.xR ∨ v ∈ inG1) (Or.inl hxR_eq_rad.symm)
  obtain ⟨tYR, htYR_le, htYR_op1, htYR_min⟩ := first_contact_le (Nat.lt_of_succ_lt (hby ⟨8 * n - 2, by omega⟩))
    (fun v => v = rc.emb.vEmb rect.yR ∨ v ∈ inG1) (Or.inl hyR_eq_rad.symm)
  obtain ⟨tX1, htX1_le, htX1_op2, htX1_min⟩ := first_contact_le (Nat.lt_of_succ_lt (hbx ⟨1, by omega⟩))
    (fun v => v = rc.emb.vEmb rect.x1 ∨ v ∈ inG2) (Or.inl hx1_eq_rad.symm)
  obtain ⟨tY1, htY1_le, htY1_op2, htY1_min⟩ := first_contact_le (Nat.lt_of_succ_lt (hby ⟨1, by omega⟩))
    (fun v => v = rc.emb.vEmb rect.y1 ∨ v ∈ inG2) (Or.inl hy1_eq_rad.symm)
  have htXM_op1 : (radX ⟨8 * n - 1, by omega⟩).verts[tXM]'(by have := hbx ⟨8 * n - 1, by omega⟩; omega) ∈ inG1 :=
    hLΩ_inG1 _ htXM_Ω
      (hLΩ_lt_of_K (hsel_pos ⟨8 * n - 2, by omega⟩ (by dsimp; omega))
        (Fin.mk_lt_mk.mpr (by have hlt : (sel ⟨8 * n - 2, by omega⟩).1 < (sel ⟨8 * n - 1, by omega⟩).1 := ext.hsel_mono (Fin.mk_lt_mk.mpr (by omega)); omega))
        hxR_mem_R hxR_Ω (by rw [hRa_X]; exact List.getElem_mem _) htXM_Ω)
      (hLΩ_lt_of_K (hsel_pos ⟨8 * n - 1, by omega⟩ (by dsimp; omega)) (Fin.mk_lt_mk.mpr (by have := (sel ⟨8 * n - 1, by omega⟩).2; omega))
        (by rw [hRa_X]; exact List.getElem_mem _) htXM_Ω hyR_mem_R hyR_Ω)
  have htYM_op1 : (radY ⟨8 * n - 1, by omega⟩).verts[tYM]'(by have := hby ⟨8 * n - 1, by omega⟩; omega) ∈ inG1 :=
    hLΩ_inG1 _ htYM_Ω
      (hLΩ_lt_of_K (t₁ := iX0 (sel ⟨8 * n - 2, by omega⟩)) (t₂ := iY0 (sel ⟨8 * n - 1, by omega⟩))
        (hsel_pos ⟨8 * n - 2, by omega⟩ (by dsimp; omega))
        (Fin.mk_lt_mk.mpr (by have := (sel ⟨8 * n - 2, by omega⟩).2; omega))
        hxR_mem_R hxR_Ω (by rw [hRa_Y]; exact List.getElem_mem _) htYM_Ω)
      (hLΩ_lt_of_K (t₁ := iY0 (sel ⟨8 * n - 1, by omega⟩)) (t₂ := iY0 (sel ⟨8 * n - 2, by omega⟩))
        (Fin.mk_lt_mk.mpr (by dsimp [iX0, iY0]; omega))
        (Fin.mk_lt_mk.mpr (by have hlt : (sel ⟨8 * n - 2, by omega⟩).1 < (sel ⟨8 * n - 1, by omega⟩).1 := ext.hsel_mono (Fin.mk_lt_mk.mpr (by omega)); have := (sel ⟨8 * n - 1, by omega⟩).2; omega))
        (by rw [hRa_Y]; exact List.getElem_mem _) htYM_Ω hyR_mem_R hyR_Ω)
  have htX0_op2 : (radX ⟨0, by omega⟩).verts[tX0]'(by have := hbx ⟨0, by omega⟩; omega) ∈ inG2 :=
    hradX0_inG2 _ (List.getElem_mem _) htX0_Ω
  have htY0_op2 : (radY ⟨0, by omega⟩).verts[tY0]'(by have := hby ⟨0, by omega⟩; omega) ∈ inG2 :=
    hLΩ_inG2 _ htY0_Ω (Or.inl (hLΩ_lt_of_K (t₁ := iY0 (sel ⟨1, by omega⟩)) (t₂ := iY0 (sel ⟨0, by omega⟩))
      (Fin.mk_lt_mk.mpr (by dsimp [iX0, iY0]; omega))
      (Fin.mk_lt_mk.mpr (by have hlt : (sel ⟨0, by omega⟩).1 < (sel ⟨1, by omega⟩).1 := ext.hsel_mono (Fin.mk_lt_mk.mpr (by omega)); have := (sel ⟨1, by omega⟩).2; omega))
      hy1_mem_R hy1_Ω (by rw [hRa_Y]; exact List.getElem_mem _) htY0_Ω))
  have htXM_E := rad_prefix_edges_in_mixed T hR hCyl arcChoice hs hN rc rect (hRadX₀_orth (sel ⟨8 * n - 1, by omega⟩))
    (b := tXM) (by have h1 := ext.hbX0 (sel ⟨8 * n - 1, by omega⟩); have h2 : tXM ≤ ext.bX0 (sel ⟨8 * n - 1, by omega⟩) := htXM_le; omega) (fun t ht => hrad_noZ_X _ t (le_trans ht htXM_le))
    (fun t ht => hlt_off_sides_X _ t (lt_of_lt_of_le ht htXM_le)) (fun t ht hΩ => (htXM_min t ht hΩ).elim)
  have htYM_E := rad_prefix_edges_in_mixed T hR hCyl arcChoice hs hN rc rect (hRadY₀_orth (sel ⟨8 * n - 1, by omega⟩))
    (b := tYM) (by have h1 := ext.hbY0 (sel ⟨8 * n - 1, by omega⟩); have h2 : tYM ≤ ext.bY0 (sel ⟨8 * n - 1, by omega⟩) := htYM_le; omega) (fun t ht => hrad_noZ_Y _ t (le_trans ht htYM_le))
    (fun t ht => hlt_off_sides_Y _ t (lt_of_lt_of_le ht htYM_le)) (fun t ht hΩ => (htYM_min t ht hΩ).elim)
  have htX0_E := rad_prefix_edges_in_mixed T hR hCyl arcChoice hs hN rc rect (hRadX₀_orth (sel ⟨0, by omega⟩))
    (b := tX0) (by have h1 := ext.hbX0 (sel ⟨0, by omega⟩); have h2 : tX0 ≤ ext.bX0 (sel ⟨0, by omega⟩) := htX0_le; omega) (fun t ht => hrad_noZ_X _ t (le_trans ht htX0_le))
    (fun t ht => hlt_off_sides_X _ t (lt_of_lt_of_le ht htX0_le)) (fun t ht hΩ => (htX0_min t ht hΩ).elim)
  have htY0_E := rad_prefix_edges_in_mixed T hR hCyl arcChoice hs hN rc rect (hRadY₀_orth (sel ⟨0, by omega⟩))
    (b := tY0) (by have h1 := ext.hbY0 (sel ⟨0, by omega⟩); have h2 : tY0 ≤ ext.bY0 (sel ⟨0, by omega⟩) := htY0_le; omega) (fun t ht => hrad_noZ_Y _ t (le_trans ht htY0_le))
    (fun t ht => hlt_off_sides_Y _ t (lt_of_lt_of_le ht htY0_le)) (fun t ht hΩ => (htY0_min t ht hΩ).elim)
  have htXR_E := rad_prefix_edges_in_mixed T hR hCyl arcChoice hs hN rc rect (hRadX₀_orth (sel ⟨8 * n - 2, by omega⟩))
    (b := tXR) (by have h1 := ext.hbX0 (sel ⟨8 * n - 2, by omega⟩); have h2 : tXR ≤ ext.bX0 (sel ⟨8 * n - 2, by omega⟩) := htXR_le; omega) (fun t ht => hrad_noZ_X _ t (le_trans ht htXR_le))
    (fun t ht => hlt_off_sides_X _ t (lt_of_lt_of_le ht htXR_le)) fun t ht hvΩ => by
      have hvR : (radX ⟨8 * n - 2, by omega⟩).verts[t]'(by have := hbx ⟨8 * n - 2, by omega⟩; omega) ∈ (R_all (iX0 (sel ⟨8 * n - 2, by omega⟩))).verts := by
        rw [hRa_X]; exact List.getElem_mem _
      have hgt_a0 := hLΩ_lt_of_K (t₁ := iX0 (sel ⟨1, by omega⟩)) (t₂ := iX0 (sel ⟨8 * n - 2, by omega⟩))
        (hsel_pos ⟨1, by omega⟩ le_rfl)
        (Fin.mk_lt_mk.mpr (ext.hsel_mono (show (⟨1, by omega⟩ : Fin (8 * n)) < ⟨8 * n - 2, by omega⟩ from Fin.mk_lt_mk.mpr (by omega))))
        hx1_mem_R hx1_Ω hvR hvΩ
      have hlt_b0 := hLΩ_lt_of_K (t₁ := iX0 (sel ⟨8 * n - 2, by omega⟩)) (t₂ := iY0 (sel ⟨8 * n - 2, by omega⟩))
        (hsel_pos ⟨8 * n - 2, by omega⟩ (by dsimp; omega))
        (Fin.mk_lt_mk.mpr (by have := (sel ⟨8 * n - 2, by omega⟩).2; omega)) hvR hvΩ hyR_mem_R hyR_Ω
      have hne_a1 : L_Ω.idxOf ((radX ⟨8 * n - 2, by omega⟩).verts[t]'(by have := hbx ⟨8 * n - 2, by omega⟩; omega)) ≠ a1 := fun h => by
        have hlt1 := List.idxOf_lt_length_iff.mpr ((hLΩ_mem _).mpr hvΩ)
        have hlt2 := List.idxOf_lt_length_iff.mpr ((hLΩ_mem _).mpr hxR_Ω)
        exact htXR_min t ht (Or.inl ((List.getElem_idxOf hlt1).symm.trans ((by congr 1 : L_Ω[L_Ω.idxOf _]'hlt1 = L_Ω[a1]'hlt2).trans (List.getElem_idxOf hlt2))))
      have hlt_a1 : L_Ω.idxOf ((radX ⟨8 * n - 2, by omega⟩).verts[t]'(by have := hbx ⟨8 * n - 2, by omega⟩; omega)) < a1 := by
        by_contra hge; exact htXR_min t ht (Or.inr (hLΩ_inG1 _ hvΩ (Nat.lt_of_le_of_ne (Nat.not_lt.mp hge) hne_a1.symm) hlt_b0))
      exact hinX_V _ (hLΩ_inX _ hvΩ hgt_a0 hlt_a1)
  have htYR_E := rad_prefix_edges_in_mixed T hR hCyl arcChoice hs hN rc rect (hRadY₀_orth (sel ⟨8 * n - 2, by omega⟩))
    (b := tYR) (by have h1 := ext.hbY0 (sel ⟨8 * n - 2, by omega⟩); have h2 : tYR ≤ ext.bY0 (sel ⟨8 * n - 2, by omega⟩) := htYR_le; omega) (fun t ht => hrad_noZ_Y _ t (le_trans ht htYR_le))
    (fun t ht => hlt_off_sides_Y _ t (lt_of_lt_of_le ht htYR_le)) fun t ht hvΩ => by
      have hvR : (radY ⟨8 * n - 2, by omega⟩).verts[t]'(by have := hby ⟨8 * n - 2, by omega⟩; omega) ∈ (R_all (iY0 (sel ⟨8 * n - 2, by omega⟩))).verts := by
        rw [hRa_Y]; exact List.getElem_mem _
      have hgt_a1 := hLΩ_lt_of_K (t₁ := iX0 (sel ⟨8 * n - 2, by omega⟩)) (t₂ := iY0 (sel ⟨8 * n - 2, by omega⟩))
        (hsel_pos ⟨8 * n - 2, by omega⟩ (by dsimp; omega))
        (Fin.mk_lt_mk.mpr (by have := (sel ⟨8 * n - 2, by omega⟩).2; omega)) hxR_mem_R hxR_Ω hvR hvΩ
      have hlt_b1 := hLΩ_lt_of_K (t₁ := iY0 (sel ⟨8 * n - 2, by omega⟩)) (t₂ := iY0 (sel ⟨1, by omega⟩))
        (Fin.mk_lt_mk.mpr (by dsimp [iX0, iY0]; omega))
        (Fin.mk_lt_mk.mpr (by have hlt : (sel ⟨1, by omega⟩).1 < (sel ⟨8 * n - 2, by omega⟩).1 := ext.hsel_mono (Fin.mk_lt_mk.mpr (by omega)); have := (sel ⟨8 * n - 2, by omega⟩).2; omega))
        hvR hvΩ hy1_mem_R hy1_Ω
      have hne_b0 : L_Ω.idxOf ((radY ⟨8 * n - 2, by omega⟩).verts[t]'(by have := hby ⟨8 * n - 2, by omega⟩; omega)) ≠ b0 := fun h => by
        have hlt1 := List.idxOf_lt_length_iff.mpr ((hLΩ_mem _).mpr hvΩ)
        have hlt2 := List.idxOf_lt_length_iff.mpr ((hLΩ_mem _).mpr hyR_Ω)
        exact htYR_min t ht (Or.inl ((List.getElem_idxOf hlt1).symm.trans ((by congr 1 : L_Ω[L_Ω.idxOf _]'hlt1 = L_Ω[b0]'hlt2).trans (List.getElem_idxOf hlt2))))
      have hgt_b0 : b0 < L_Ω.idxOf ((radY ⟨8 * n - 2, by omega⟩).verts[t]'(by have := hby ⟨8 * n - 2, by omega⟩; omega)) := by
        by_contra hle; exact htYR_min t ht (Or.inr (hLΩ_inG1 _ hvΩ hgt_a1 (Nat.lt_of_le_of_ne (Nat.not_lt.mp hle) hne_b0)))
      exact hinY_V _ (hLΩ_inY _ hvΩ hgt_b0 hlt_b1)
  have htX1_E := rad_prefix_edges_in_mixed T hR hCyl arcChoice hs hN rc rect (hRadX₀_orth (sel ⟨1, by omega⟩))
    (b := tX1) (by have h1 := ext.hbX0 (sel ⟨1, by omega⟩); have h2 : tX1 ≤ ext.bX0 (sel ⟨1, by omega⟩) := htX1_le; omega) (fun t ht => hrad_noZ_X _ t (le_trans ht htX1_le))
    (fun t ht => hlt_off_sides_X _ t (lt_of_lt_of_le ht htX1_le)) fun t ht hvΩ => by
      have hvR : (radX ⟨1, by omega⟩).verts[t]'(by have := hbx ⟨1, by omega⟩; omega) ∈ (R_all (iX0 (sel ⟨1, by omega⟩))).verts := by
        rw [hRa_X]; exact List.getElem_mem _
      have hlt_a1 := hLΩ_lt_of_K (t₁ := iX0 (sel ⟨1, by omega⟩)) (t₂ := iX0 (sel ⟨8 * n - 2, by omega⟩))
        (hsel_pos ⟨1, by omega⟩ le_rfl)
        (Fin.mk_lt_mk.mpr (ext.hsel_mono (show (⟨1, by omega⟩ : Fin (8 * n)) < ⟨8 * n - 2, by omega⟩ from Fin.mk_lt_mk.mpr (by omega))))
        hvR hvΩ hxR_mem_R hxR_Ω
      have hne_a0 : L_Ω.idxOf ((radX ⟨1, by omega⟩).verts[t]'(by have := hbx ⟨1, by omega⟩; omega)) ≠ a0 := fun h => by
        have hlt1 := List.idxOf_lt_length_iff.mpr ((hLΩ_mem _).mpr hvΩ)
        have hlt2 := List.idxOf_lt_length_iff.mpr ((hLΩ_mem _).mpr hx1_Ω)
        exact htX1_min t ht (Or.inl ((List.getElem_idxOf hlt1).symm.trans ((by congr 1 : L_Ω[L_Ω.idxOf _]'hlt1 = L_Ω[a0]'hlt2).trans (List.getElem_idxOf hlt2))))
      have hgt_a0 : a0 < L_Ω.idxOf ((radX ⟨1, by omega⟩).verts[t]'(by have := hbx ⟨1, by omega⟩; omega)) := by
        by_contra hle; exact htX1_min t ht (Or.inr (hLΩ_inG2 _ hvΩ (Or.inr (Nat.lt_of_le_of_ne (Nat.not_lt.mp hle) hne_a0))))
      exact hinX_V _ (hLΩ_inX _ hvΩ hgt_a0 hlt_a1)
  have htY1_E := rad_prefix_edges_in_mixed T hR hCyl arcChoice hs hN rc rect (hRadY₀_orth (sel ⟨1, by omega⟩))
    (b := tY1) (by have h1 := ext.hbY0 (sel ⟨1, by omega⟩); have h2 : tY1 ≤ ext.bY0 (sel ⟨1, by omega⟩) := htY1_le; omega) (fun t ht => hrad_noZ_Y _ t (le_trans ht htY1_le))
    (fun t ht => hlt_off_sides_Y _ t (lt_of_lt_of_le ht htY1_le)) fun t ht hvΩ => by
      have hvR : (radY ⟨1, by omega⟩).verts[t]'(by have := hby ⟨1, by omega⟩; omega) ∈ (R_all (iY0 (sel ⟨1, by omega⟩))).verts := by
        rw [hRa_Y]; exact List.getElem_mem _
      have hgt_b0 := hLΩ_lt_of_K (t₁ := iY0 (sel ⟨8 * n - 2, by omega⟩)) (t₂ := iY0 (sel ⟨1, by omega⟩))
        (Fin.mk_lt_mk.mpr (by dsimp [iX0, iY0]; omega))
        (Fin.mk_lt_mk.mpr (by have hlt : (sel ⟨1, by omega⟩).1 < (sel ⟨8 * n - 2, by omega⟩).1 := ext.hsel_mono (Fin.mk_lt_mk.mpr (by omega)); have := (sel ⟨8 * n - 2, by omega⟩).2; omega))
        hyR_mem_R hyR_Ω hvR hvΩ
      have hne_b1 : L_Ω.idxOf ((radY ⟨1, by omega⟩).verts[t]'(by have := hby ⟨1, by omega⟩; omega)) ≠ b1 := fun h => by
        have hlt1 := List.idxOf_lt_length_iff.mpr ((hLΩ_mem _).mpr hvΩ)
        have hlt2 := List.idxOf_lt_length_iff.mpr ((hLΩ_mem _).mpr hy1_Ω)
        exact htY1_min t ht (Or.inl ((List.getElem_idxOf hlt1).symm.trans ((by congr 1 : L_Ω[L_Ω.idxOf _]'hlt1 = L_Ω[b1]'hlt2).trans (List.getElem_idxOf hlt2))))
      have hlt_b1 : L_Ω.idxOf ((radY ⟨1, by omega⟩).verts[t]'(by have := hby ⟨1, by omega⟩; omega)) < b1 := by
        by_contra hge; exact htY1_min t ht (Or.inr (hLΩ_inG2 _ hvΩ (Or.inl (Nat.lt_of_le_of_ne (Nat.not_lt.mp hge) hne_b1.symm))))
      exact hinY_V _ (hLΩ_inY _ hvΩ hgt_b0 hlt_b1)
  -- Gap radial contacts, guard avoidance of `rect`, and middle-path facts:
  have hG1_mem_inG1 : ∀ j : Fin g1, ∀ v ∈ (radG1 j).verts, v ∈ rc.Ω_g → v ∈ inG1 := fun j v hvR hvΩ =>
    hLΩ_inG1 v hvΩ
      (hLΩ_lt_of_K (t₁ := iX0 (sel ⟨8 * n - 2, by omega⟩)) (t₂ := iG1 j)
        (hsel_pos ⟨8 * n - 2, by omega⟩ (by dsimp; omega))
        (Fin.mk_lt_mk.mpr (by have := (sel ⟨8 * n - 2, by omega⟩).2; omega))
        hxR_mem_R hxR_Ω (by rw [hRa_G1]; exact hvR) hvΩ)
      (hLΩ_lt_of_K (t₁ := iG1 j) (t₂ := iY0 (sel ⟨8 * n - 2, by omega⟩))
        (Fin.mk_lt_mk.mpr (by dsimp [iX0, iG1]; omega))
        (Fin.mk_lt_mk.mpr (by have := j.2; omega))
        (by rw [hRa_G1]; exact hvR) hvΩ hyR_mem_R hyR_Ω)
  have hG2_mem_inG2 : ∀ j : Fin g2, ∀ v ∈ (radG2 j).verts, v ∈ rc.Ω_g → v ∈ inG2 := fun j v hvR hvΩ =>
    hLΩ_inG2 v hvΩ (Or.inl (hLΩ_lt_of_K (t₁ := iY0 (sel ⟨1, by omega⟩)) (t₂ := iG2 j)
      (Fin.mk_lt_mk.mpr (by dsimp [iX0, iY0]; omega))
      (Fin.mk_lt_mk.mpr (by have := (sel ⟨1, by omega⟩).2; omega)) hy1_mem_R hy1_Ω (by rw [hRa_G2]; exact hvR) hvΩ))
  have hrect_E_ends : ∀ e0 ∈ rect.E_rect, ∃ h : e0 < rc.S_g.graph.m,
      (rc.S_g.graph.edge ⟨e0, h⟩).1 ∈ rect.V_rect ∧ (rc.S_g.graph.edge ⟨e0, h⟩).2 ∈ rect.V_rect := by
    intro e0 he0
    obtain ⟨ci, hci, _⟩ := rect.hcells_cov e0 he0
    obtain ⟨hlt, _, h1, h2⟩ := rect.hcells_edges _ (List.getElem_mem ci.2) e0 hci
    have hV := (rect.hcells_props _ (List.getElem_mem ci.2)).2.2.1
    exact ⟨hlt, hV _ h1, hV _ h2⟩
  have hguards_miss_rect : ∀ q ∈ guards,
      (∀ v ∈ q.verts, v ∉ rc.emb.vEmb '' rect.V_rect) ∧ (∀ e ∈ q.edges, e ∉ rc.emb.eEmb '' rect.E_rect) := by
    intro q hq; obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hq
    let jF : Fin guards.length := ⟨j, hj⟩
    have hV_miss : ∀ v ∈ (guards[j]'hj).verts, v ∉ rc.emb.vEmb '' rect.V_rect := by
      have hΩ_not_rect : ∀ v ∈ rc.Ω_g, v ∉ ext.X_g → v ∉ ext.Y_g → v ∉ rc.emb.vEmb '' rect.V_rect := by
        rintro v hvΩ hnX hnY ⟨u, huV, rfl⟩
        have hu_site : u ∈ rc.S_g.sites := by
          have hvΩ' : rc.emb.vEmb u ∈ rc.S_g.sites.map rc.emb.vEmb := rc.emb.hsites.symm ▸ hvΩ
          obtain ⟨w, hw, hwe⟩ := List.mem_map.mp hvΩ'
          exact (rc.emb.hv_inj (rc.hS_g.2.2 w hw) (st.hV_sub (rect.hV_sub_st huV)).1 hwe) ▸ hw
        have hb := rect.hV_sites u huV hu_site
        simp only [List.mem_append, List.mem_singleton] at hb
        rcases hb with ((((rfl | h) | rfl) | rfl) | h) | rfl
        · exact hnX (hA_sub_Xg.subset (List.mem_map_of_mem (by simp)))
        · exact hnX (hA_sub_Xg.subset (List.mem_map_of_mem (by simp [h])))
        · exact hnX (hA_sub_Xg.subset (List.mem_map_of_mem (by simp)))
        · exact hnY (hB_sub_Yg.subset (List.mem_map_of_mem (by simp)))
        · exact hnY (hB_sub_Yg.subset (List.mem_map_of_mem (by simp [h])))
        · exact hnY (hB_sub_Yg.subset (List.mem_map_of_mem (by simp)))
      have hpref_miss := rad_prefix_miss_rect T hR hCyl arcChoice hs hN rc rect (hR_orth (ext.gA jF)) (ext.hbR (ext.gA jF))
        (hΩ_not_rect _ (ext.hbR_Ω (ext.gA jF)) (ext.hgA_out jF _ (List.getElem_mem _) (ext.hbR_Ω _)).1 (ext.hgA_out jF _ (List.getElem_mem _) (ext.hbR_Ω _)).2)
        (rad_prefix_miss_Z1 T hR hCyl arcChoice hs hN (Fin.mk_lt_mk.mpr (by simp [Wall.lemma106L]; omega))
          (fun z hz => (hZ1_miss_rpen z hz).2) (hR_orth (ext.gA jF)) (ext.hbR (ext.gA jF)) (ext.hbR_Cg (ext.gA jF)))
        (fun t ht u hu heq => by
          obtain ⟨hqm, hqe⟩ := ext.hgPref jF t ht
          have hmem : (R_crop (ext.gA jF)).verts[t]'(by have := ext.hbR (ext.gA jF); omega) ∈ (guards[jF]).verts := hqe ▸ List.getElem_mem hqm
          rcases hsides_push u hu with h1 | hR'
          · exact Set.disjoint_left.mp (hguards_miss_P guards[jF] (List.getElem_mem hj) (sel ⟨1, by omega⟩)) hmem (heq ▸ hpush_in_P _ _ h1)
          · exact Set.disjoint_left.mp (hguards_miss_P guards[jF] (List.getElem_mem hj) (sel ⟨8 * n - 2, by omega⟩)) hmem (heq ▸ hpush_in_P _ _ hR'))
        (fun t ht hvΩ => hΩ_not_rect _ hvΩ (ext.hgA_out jF _ (List.getElem_mem _) hvΩ).1 (ext.hgA_out jF _ (List.getElem_mem _) hvΩ).2)
      have hsuff_miss := rad_prefix_miss_rect T hR hCyl arcChoice hs hN rc rect (hR_orth (ext.gB jF)) (ext.hbR (ext.gB jF))
        (hΩ_not_rect _ (ext.hbR_Ω (ext.gB jF)) (ext.hgB_out jF _ (List.getElem_mem _) (ext.hbR_Ω _)).1 (ext.hgB_out jF _ (List.getElem_mem _) (ext.hbR_Ω _)).2)
        (rad_prefix_miss_Z1 T hR hCyl arcChoice hs hN (Fin.mk_lt_mk.mpr (by simp [Wall.lemma106L]; omega))
          (fun z hz => (hZ1_miss_rpen z hz).2) (hR_orth (ext.gB jF)) (ext.hbR (ext.gB jF)) (ext.hbR_Cg (ext.gB jF)))
        (fun t ht u hu heq => by
          obtain ⟨_, hqe⟩ := ext.hgSuff jF t ht
          have hmem : (R_crop (ext.gB jF)).verts[t]'(by have := ext.hbR (ext.gB jF); omega) ∈ (guards[jF]).verts := hqe ▸ List.getElem_mem _
          rcases hsides_push u hu with h1 | hR'
          · exact Set.disjoint_left.mp (hguards_miss_P guards[jF] (List.getElem_mem hj) (sel ⟨1, by omega⟩)) hmem (heq ▸ hpush_in_P _ _ h1)
          · exact Set.disjoint_left.mp (hguards_miss_P guards[jF] (List.getElem_mem hj) (sel ⟨8 * n - 2, by omega⟩)) hmem (heq ▸ hpush_in_P _ _ hR'))
        (fun t ht hvΩ => hΩ_not_rect _ hvΩ (ext.hgB_out jF _ (List.getElem_mem _) hvΩ).1 (ext.hgB_out jF _ (List.getElem_mem _) hvΩ).2)
      intro v hv; obtain ⟨q_i, hqi, rfl⟩ := List.mem_iff_getElem.mp hv
      have hqi' : q_i < (guards[jF]).verts.length := hqi
      have hgl := ext.hgLen jF
      by_cases h1 : q_i ≤ ext.bR (ext.gA jF)
      · obtain ⟨_, hqe⟩ := ext.hgPref jF q_i h1
        have hpm := hpref_miss q_i h1
        change (guards[jF]).verts[q_i]'hqi' ∉ _
        rw [hqe]; exact hpm
      · by_cases h2 : q_i ≤ (guards[jF]).verts.length - 1 - ext.bR (ext.gB jF)
        · rintro ⟨u, huV, hueq⟩
          have hm : (guards[jF]).verts[q_i]'hqi' ∈ (rc.emb.pushPath (ext.gSub jF)).verts := by
            rw [ext.hgSub_push jF]; exact (Path.mem_subpath_verts_iff (by omega) (by omega) _).mpr ⟨q_i, by omega, h2, hqi', rfl⟩
          obtain ⟨u', hu', hu'eq⟩ := List.mem_map.mp hm
          have hu_eq : u' = u := rc.emb.hv_inj ((ext.hgSub_p jF).2.2.2.1 u' hu') (st.hV_sub (rect.hV_sub_st huV)).1 (hu'eq.trans hueq.symm)
          exact ext.hguards_miss_st jF u (hu_eq ▸ hu') (rect.hV_sub_st huV)
        · let L := (guards[jF]).verts.length
          have hqiL : q_i < L := hqi
          have h2L : ¬ q_i ≤ L - 1 - ext.bR (ext.gB jF) := h2
          let m := L - 1 - q_i
          have hm_le : m ≤ ext.bR (ext.gB jF) := by omega
          obtain ⟨_, hqe⟩ := ext.hgSuff jF m hm_le
          have hidx_eq : L - 1 - m = q_i := by omega
          have heq : (guards[jF]).verts[q_i]'hqi' = (R_crop (ext.gB jF)).verts[m]'(by have := ext.hbR (ext.gB jF); omega) := by
            have hstep : (guards[jF]).verts[q_i]'hqi' = (guards[jF]).verts[(guards[jF]).verts.length - 1 - m]'(by omega) := by congr 1; exact hidx_eq.symm
            exact hstep.trans hqe
          change (guards[jF]).verts[q_i]'hqi' ∉ _
          rw [heq]; exact hsuff_miss m hm_le
    refine ⟨hV_miss, ?_⟩
    rintro e he ⟨e0, he0, rfl⟩
    obtain ⟨k, hk, hget⟩ := List.mem_iff_getElem.mp he
    have hp := hL_path guards[jF] (hguards_in_L guards[jF] (List.getElem_mem hj))
    have hk' : k < (guards[jF]).edges.length := hk
    obtain ⟨hlt, _, hJ⟩ := hp.2.2.2.2 ⟨k, hk'⟩
    have hEL : (guards[jF]).edges.length + 1 = (guards[jF]).verts.length := hp.2.2.1
    rw [List.getD_eq_getElem _ _ (by omega : k < (guards[jF]).verts.length),
        List.getD_eq_getElem _ _ (by omega : k + 1 < (guards[jF]).verts.length)] at hJ
    obtain ⟨he0_lt, h1R, _⟩ := hrect_E_ends e0 he0
    have hends := rc.emb.he_ends e0 he0_lt
    have hfin : (⟨rc.emb.eEmb e0, rc.emb.he_lt e0 he0_lt⟩ : Fin S.graph.m) = ⟨(guards[jF]).edges[k]'hk, hlt⟩ := Fin.ext hget.symm
    rw [hfin] at hends
    rcases hJ with ⟨h1, _⟩ | ⟨h1, _⟩
    · exact hV_miss _ (List.getElem_mem _) ⟨_, h1R, (congrArg Prod.fst hends).symm.trans h1⟩
    · exact hV_miss _ (List.getElem_mem _) ⟨_, h1R, (congrArg Prod.fst hends).symm.trans h1⟩
  have hfull_miss_Z1 : ∀ k : Fin (8 * n), ∀ v ∈ (P_paths (sel k)).verts, v ∉ ext.Z_g.image rc.emb.vEmb := by
    intro k v hv; have hv' := (hfull_verts k v).mpr hv
    simp only [Path.append, Path.reverse, List.mem_append] at hv'
    rcases hv' with (h1 | h2) | h3
    · obtain ⟨q, _, hq2, _, rfl⟩ := (Path.mem_subpath_verts_iff (Nat.zero_le _) (Nat.lt_of_succ_lt (hbx k)) v).mp h1
      exact hrad_noZ_X k q hq2
    · obtain ⟨u, hu, rfl⟩ := List.mem_map.mp (List.mem_of_mem_tail h2)
      intro hmem
      obtain ⟨u', hu', heq⟩ := Finset.mem_image.mp hmem
      have hu_eq : u' = u := rc.emb.hv_inj (ext.hZg_props u' hu').1 (st.hV_sub (st.hrails_V k u hu)).1 heq
      exact (st.hV_sub (st.hrails_V k u hu)).2 (hu_eq ▸ hu')
    · obtain ⟨q, _, hq2, _, rfl⟩ := (Path.mem_subpath_verts_iff (Nat.zero_le _) (Nat.lt_of_succ_lt (hby k)) v).mp (List.mem_reverse.mp (List.mem_of_mem_tail h3))
      exact hrad_noZ_Y k q hq2
  have hmid_verts_or : ∀ m : Fin n, ∀ v ∈ (P_paths (sel ⟨3 * n + 4 + m.1, by omega⟩)).verts,
      v ∈ (T.outerSubgraph arcChoice rc.Γ_g).verts ∨ v ∈ rc.emb.vEmb '' rect.V_rect := by
    intro m v hv
    let km : Fin (8 * n) := ⟨3 * n + 4 + m.1, by omega⟩
    have hkm1 : 2 ≤ km.1 := by dsimp [km]; omega
    have hkm2 : km.1 ≤ 8 * n - 3 := by dsimp [km]; have := m.2; omega
    have hv' := (hfull_verts km v).mpr hv
    simp only [Path.append, Path.reverse, List.mem_append] at hv'
    have hpath_or : ∀ (P : Path), P.IsPathIn S.graph {w | w < S.graph.n} {e | e < S.graph.m} →
        (∀ e ∈ P.edges, e ∈ (T.outerSubgraph arcChoice rc.Γ_g).edges ∨ e ∈ rc.emb.eEmb '' rect.E_rect) →
        P.first ∈ (T.outerSubgraph arcChoice rc.Γ_g).verts →
        ∀ w ∈ P.verts, w ∈ (T.outerSubgraph arcChoice rc.Γ_g).verts ∨ w ∈ rc.emb.vEmb '' rect.V_rect := by
      intro P hP hPE hPf w hw
      obtain ⟨q, hq, rfl⟩ := List.mem_iff_getElem.mp hw
      by_cases hq0 : q = 0
      · subst hq0; left
        have h0 : P.verts[0]'hq = P.first := by unfold Path.first; rw [List.headD_eq_head?, List.head?_eq_getElem?, List.getElem?_eq_getElem hq]; rfl
        rwa [h0]
      · have he_lt : q - 1 < P.edges.length := by have := hP.2.2.1; omega
        obtain ⟨hem, _, hJ⟩ := hP.2.2.2.2 ⟨q - 1, he_lt⟩
        have hq1 : q - 1 + 1 = q := by omega
        rw [List.getD_eq_getElem _ _ (by omega : q - 1 < P.verts.length), hq1, List.getD_eq_getElem _ _ hq] at hJ
        rcases hPE _ (List.getElem_mem he_lt) with heO | ⟨e0, he0, he_eq⟩
        · left; obtain ⟨_, h1, h2⟩ := hO_sub.2 _ heO
          rcases hJ with ⟨_, h2'⟩ | ⟨h1', _⟩; exact h2' ▸ h2; exact h1' ▸ h1
        · right; obtain ⟨he0_lt, h1R, h2R⟩ := hrect_E_ends e0 he0
          have hends := rc.emb.he_ends e0 he0_lt
          have hfin : (⟨rc.emb.eEmb e0, rc.emb.he_lt e0 he0_lt⟩ : Fin S.graph.m) = ⟨P.edges[q - 1]'he_lt, hem⟩ := Fin.ext he_eq
          rw [hfin] at hends
          rcases hJ with ⟨_, h2'⟩ | ⟨h1', _⟩
          · exact ⟨_, h2R, (congrArg Prod.snd hends).symm.trans h2'⟩
          · exact ⟨_, h1R, (congrArg Prod.fst hends).symm.trans h1'⟩
    have hsites_O := hpart_g.2.2.2.2.2.2.1
    rcases hv' with (h1 | h2) | h3
    · exact hpath_or ((radX km).subpath 0 (bx km))
        (Path.subpath_isPathIn (hRadX₀_orth (sel km)).1.1 (Nat.zero_le _) (Nat.lt_of_succ_lt (hbx km)))
        (hbx_E km hkm1 hkm2)
        (by rw [Path.subpath_first (Nat.zero_le _) (Nat.lt_of_succ_lt (hbx km))]
            have hp := List.length_pos_of_ne_nil (hRadX₀_orth (sel km)).1.1.1
            have h0 : (radX km).verts[0]'hp = (radX km).first := by unfold Path.first; rw [List.headD_eq_head?, List.head?_eq_getElem?, List.getElem?_eq_getElem hp]; rfl
            rw [h0]; exact hsites_O _ (hRadX₀_orth (sel km)).1.2.1) v h1
    · right; obtain ⟨u, hu, rfl⟩ := List.mem_map.mp (List.mem_of_mem_tail h2)
      exact ⟨u, rect.hrails_V km hkm1 hkm2 u hu, rfl⟩
    · exact hpath_or ((radY km).subpath 0 (by_ km))
        (Path.subpath_isPathIn (hRadY₀_orth (sel km)).1.1 (Nat.zero_le _) (Nat.lt_of_succ_lt (hby km)))
        (hby_E km hkm1 hkm2)
        (by rw [Path.subpath_first (Nat.zero_le _) (Nat.lt_of_succ_lt (hby km))]
            have hp := List.length_pos_of_ne_nil (hRadY₀_orth (sel km)).1.1.1
            have h0 : (radY km).verts[0]'hp = (radY km).first := by unfold Path.first; rw [List.headD_eq_head?, List.head?_eq_getElem?, List.getElem?_eq_getElem hp]; rfl
            rw [h0]; exact hsites_O _ (hRadY₀_orth (sel km)).1.2.1) v (List.mem_reverse.mp (List.mem_of_mem_tail h3))
  exact ⟨{
    rect := rect, inG1 := inG1, inG2 := inG2, shift := shift, hrot := hrot
    hZ1_card := hZ1_card, hZ1_sub := hZ1_sub, hZ1_miss_Og := hZ1_miss_Og, hZ1_miss_rpen := hZ1_miss_rpen
    hY'_seg_fwd := hY'_seg_fwd, hbx_Ω_inX := hbx_Ω_inX, hby_Ω_inY := hby_Ω_inY
    hfull_verts := hfull_verts, hbx_disj_self := hbx_disj_self, hby_disj_self := hby_disj_self
    hbx_E := hbx_E, hby_E := hby_E
    tXR := tXR, tYR := tYR, tXM := tXM, tYM := tYM, tX0 := tX0, tY0 := tY0, tX1 := tX1, tY1 := tY1
    htXR_le := htXR_le, htYR_le := htYR_le, htXM_le := htXM_le, htYM_le := htYM_le
    htX0_le := htX0_le, htY0_le := htY0_le, htX1_le := htX1_le, htY1_le := htY1_le
    htXR_E := htXR_E, htYR_E := htYR_E, htXM_E := htXM_E, htYM_E := htYM_E
    htX0_E := htX0_E, htY0_E := htY0_E, htX1_E := htX1_E, htY1_E := htY1_E
    htXR_op1 := htXR_op1, htYR_op1 := htYR_op1, htXM_op1 := htXM_op1, htYM_op1 := htYM_op1
    htX0_op2 := htX0_op2, htY0_op2 := htY0_op2, htX1_op2 := htX1_op2, htY1_op2 := htY1_op2
    hG1_mem_inG1 := hG1_mem_inG1, hG2_mem_inG2 := hG2_mem_inG2
    hguards_miss_rect := hguards_miss_rect, hfull_miss_Z1 := hfull_miss_Z1, hmid_verts_or := hmid_verts_or }, rfl⟩

/-- Stage 2 preparation (`planarBand_rectPrep`), derived from `cutDrawnStripToRect` and
`planarBand_rectPrep_of`. -/
public theorem planarBand_rectPrep {S : Society} {R : Rendition} (T : TracedMap S R)
    (hR : R.IsRendition S) (hCyl : R.IsCylindrical) (arcChoice : Fin R.cells.length → Bool)
    {s p n c : ℕ} (hn : 10 ≤ n) (hs : 0 < s) {C : Fin s → Cycle} (hN : T.IsNest hR C)
    (hc_room : c + wallBandStepD p * n < s)
    {mP g1 g2 kR : ℕ} (P_paths : Fin mP → Path) (radX₀ radY₀ : Fin mP → Path)
    (radG1 : Fin g1 → Path) (radG2 : Fin g2 → Path)
    (hRadX₀_orth : ∀ i : Fin mP, T.IsOrthogonal arcChoice hs
      (fun m => T.fullTrace hR (hN.grounded m) (hN.avoids_center m)) C (radX₀ i))
    (hRadY₀_orth : ∀ i : Fin mP, T.IsOrthogonal arcChoice hs
      (fun m => T.fullTrace hR (hN.grounded m) (hN.avoids_center m)) C (radY₀ i))
    (hAll_disj :
      let all : List Path := List.ofFn radX₀ ++ List.ofFn radG1 ++ (List.ofFn radY₀).reverse ++ List.ofFn radG2
      ∀ a b : Fin all.length, a ≠ b → Disjoint {v | v ∈ all[a].verts} {v | v ∈ all[b].verts})
    (L_crop : List Path) (R_crop : Fin kR → Path)
    (hL_path : ∀ q ∈ L_crop, q.IsPathIn S.graph {v | v < S.graph.n} {e | e < S.graph.m})
    (hR_orth : ∀ r : Fin kR, T.IsOrthogonal arcChoice hs
      (fun m => T.fullTrace hR (hN.grounded m) (hN.avoids_center m)) C (R_crop r))
    (hP_in_crop : ∀ i : Fin mP, P_paths i ∈ L_crop ∧
      ∃ a b : Fin kR, a ≠ b ∧ R_crop a = radX₀ i ∧ R_crop b = radY₀ i ∧
        (P_paths i).first = (radX₀ i).first ∧ (P_paths i).last = (radY₀ i).first)
    (hP_disj : ∀ i j : Fin mP, i ≠ j → Disjoint {v | v ∈ (P_paths i).verts} {v | v ∈ (P_paths j).verts})
    (guards : List Path)
    (hguards_miss_P : ∀ q ∈ guards, ∀ i : Fin mP, Disjoint {v | v ∈ q.verts} {v | v ∈ (P_paths i).verts})
    (hguards_in_L : ∀ q ∈ guards, q ∈ L_crop)
    (ext : PlanarStripExtract T hR arcChoice hn hs hN hc_room P_paths radX₀ radY₀ radG1 radG2 R_crop guards) :
    Nonempty (PlanarRectPrep T hR arcChoice hn hs hN hc_room P_paths radX₀ radY₀ radG1 radG2 R_crop guards ext) := by
  obtain ⟨rect⟩ := cutDrawnStripToRect ext.rc.hS_g (bandStep_8n_ge4 hn) ext.st ext.hst_paths ext.hst_proper ext.hst_disj
  obtain ⟨prep, _⟩ := planarBand_rectPrep_of T hR hCyl arcChoice hn hs hN hc_room P_paths radX₀ radY₀
    radG1 radG2 hRadX₀_orth hRadY₀_orth hAll_disj L_crop R_crop hL_path hR_orth hP_in_crop hP_disj
    guards hguards_miss_P hguards_in_L ext rect
  exact ⟨prep⟩

public section

/-- Additional structural data from `runPlanarBandStep_full` needed to assemble `BandSphereData`:
node equivalence on `O(Γ_g)`, outer-cycle enclosure on `rbm.rb`, next-cycle disjointness,
cyclic gap order on `D1, D2`, middle-path boundary/edge bounds, and guard restriction
decompositions. -/
structure PlanarBandStepExtra {S : Society} {R : Rendition} (T : TracedMap S R)
    (hR : R.IsRendition S) (arcChoice : Fin R.cells.length → Bool)
    {s p n c : ℕ} (hn : 10 ≤ n) (hs : 0 < s) {C : Fin s → Cycle} (hN : T.IsNest hR C)
    (hc_room : c + wallBandStepD p * n < s)
    {mP g1 g2 kR : ℕ} (P_paths : Fin mP → Path) (radX₀ radY₀ : Fin mP → Path)
    (radG1 : Fin g1 → Path) (radG2 : Fin g2 → Path)
    (R_crop : Fin kR → Path) (guards : List Path)
    (out : PlanarBandStepOutput T hR arcChoice hn hs hN hc_room P_paths radX₀ radY₀ radG1 radG2 guards) where
  hM_out_node_iff : ∀ v ∈ (T.outerSubgraph arcChoice out.rc.Γ_g).verts, out.rc.M_out.IsNode v ↔ R.map.IsNode v
  hring_enclose : PlanarBandOuterRingEnclose T hR arcChoice hN
    ⟨c + Wall.lemma106L p + 1, bandStep_g_lt hn hc_room⟩ out.rc (bandStep_8n_ge4 hn)
    out.rect out.inG1 out.inG2 out.rbm.rb
  hD_miss_next : ∀ i : Fin (3 * n + 2),
    Disjoint {v | v ∈ (out.D1 i).verts}
      {v | v ∈ (C ⟨(c + Wall.lemma106L p + 1) + 2 + i.1, by have := bandStep_g_room hn hc_room; omega⟩).verts} ∧
    Disjoint {v | v ∈ (out.D2 i).verts}
      {v | v ∈ (C ⟨(c + Wall.lemma106L p + 1) + 2 + i.1, by have := bandStep_g_room hn hc_room; omega⟩).verts}
  hports_off_all : ∀ i : Fin (3 * n + 2),
    let ports0 := [out.rc.emb.vEmb out.rect.xR] ++ out.rect.inR.map out.rc.emb.vEmb ++
      [out.rc.emb.vEmb out.rect.yR] ++ out.inG1.reverse
    let ports1 := [out.rc.emb.vEmb out.rect.y1] ++ out.rect.inL.map out.rc.emb.vEmb ++
      [out.rc.emb.vEmb out.rect.x1] ++ out.inG2.reverse
    (∀ v ∈ ports0, v ∉ (out.D1 i).verts ∧ v ∉ (out.D2 i).verts) ∧
    (∀ v ∈ ports1, v ∉ (out.D1 i).verts ∧ v ∉ (out.D2 i).verts)
  hgap_order : ∀ i : Fin (3 * n + 2),
    (∀ w : Fin g1 → ℕ, (∀ j, w j ∈ ((radG1 j).subpath 0 (out.fg1 j)).verts ∧ w j ∈ (out.D1 i).verts) →
      CyclicSublist (List.ofFn w) (out.D1 i).verts ∨ CyclicSublist (List.ofFn w) (out.D1 i).verts.reverse) ∧
    (∀ w : Fin g2 → ℕ, (∀ j, w j ∈ ((radG2 j).subpath 0 (out.fg2 j)).verts ∧ w j ∈ (out.D2 i).verts) →
      CyclicSublist (List.ofFn w) (out.D2 i).verts ∨ CyclicSublist (List.ofFn w) (out.D2 i).verts.reverse)
  hmid_bx_E : ∀ m : Fin n,
    ∀ e ∈ ((radX₀ (out.sel ⟨3 * n + 4 + m.1, by omega⟩)).subpath 0 (out.bx ⟨3 * n + 4 + m.1, by omega⟩)).edges,
      e ∈ (T.outerSubgraph arcChoice out.rc.Γ_g).edges ∨ e ∈ out.rc.emb.eEmb '' out.rect.E_rect
  hmid_by_E : ∀ m : Fin n,
    ∀ e ∈ ((radY₀ (out.sel ⟨3 * n + 4 + m.1, by omega⟩)).subpath 0 (out.by_ ⟨3 * n + 4 + m.1, by omega⟩)).edges,
      e ∈ (T.outerSubgraph arcChoice out.rc.Γ_g).edges ∨ e ∈ out.rc.emb.eEmb '' out.rect.E_rect
  hmid_bx_Ω : ∀ m : Fin n,
    ∀ v ∈ ((radX₀ (out.sel ⟨3 * n + 4 + m.1, by omega⟩)).subpath 0 (out.bx ⟨3 * n + 4 + m.1, by omega⟩)).verts,
      v ∈ out.rc.Ω_g → v ∈ out.rect.inX.map out.rc.emb.vEmb
  hmid_by_Ω : ∀ m : Fin n,
    ∀ v ∈ ((radY₀ (out.sel ⟨3 * n + 4 + m.1, by omega⟩)).subpath 0 (out.by_ ⟨3 * n + 4 + m.1, by omega⟩)).verts,
      v ∈ out.rc.Ω_g → v ∈ out.rect.inY.map out.rc.emb.vEmb
  hmid_st_props : ∀ m : Fin n,
    let km : Fin (8 * n) := ⟨3 * n + 4 + m.1, by omega⟩
    (out.st.rails km).IsPathIn out.rc.S_g.graph {v | v < out.rc.S_g.graph.n} {e | e < out.rc.S_g.graph.m} ∧
    (∀ v ∈ (out.st.rails km).inner, v ∉ out.rc.S_g.sites) ∧
    out.rc.emb.vEmb (out.st.rails km).first = (radX₀ (out.sel km)).verts[out.bx km]'(Nat.lt_of_succ_lt (out.hbx km)) ∧
    out.rc.emb.vEmb (out.st.rails km).last = (radY₀ (out.sel km)).verts[out.by_ km]'(Nat.lt_of_succ_lt (out.hby km)) ∧
    Disjoint {u | u ∈ (out.st.rails km).verts} {u | u ∈ (out.st.rails ⟨1, by omega⟩).verts} ∧
    Disjoint {u | u ∈ (out.st.rails km).verts} {u | u ∈ (out.st.rails ⟨8 * n - 2, by omega⟩).verts}
  bR : Fin kR → ℕ
  hbR : ∀ r, bR r < (R_crop r).verts.length
  hbR_Ω : ∀ r, (R_crop r).verts[bR r]'(hbR r) ∈ out.rc.Ω_g
  hbR_Cg : ∀ r, (R_crop r).verts[bR r]'(hbR r) ∈ (C ⟨c + Wall.lemma106L p + 1, bandStep_g_lt hn hc_room⟩).verts
  gA : Fin guards.length → Fin kR
  gB : Fin guards.length → Fin kR
  gSub : Fin guards.length → Path
  hgLen : ∀ j : Fin guards.length, bR (gA j) + bR (gB j) + 1 < (guards[j]).verts.length
  hgPref : ∀ j : Fin guards.length, ∀ m (hm : m ≤ bR (gA j)), ∃ hqm : m < (guards[j]).verts.length,
    (guards[j]).verts[m]'hqm = (R_crop (gA j)).verts[m]'(by have := hbR (gA j); omega)
  hgSuff : ∀ j : Fin guards.length, ∀ m (hm : m ≤ bR (gB j)), ∃ hqm : m < (guards[j]).verts.length,
    (guards[j]).verts[(guards[j]).verts.length - 1 - m]'(by omega) = (R_crop (gB j)).verts[m]'(by have := hbR (gB j); omega)
  hgSub_p : ∀ j : Fin guards.length, (gSub j).IsPathIn out.rc.S_g.graph {v | v < out.rc.S_g.graph.n} {e | e < out.rc.S_g.graph.m}
  hgSub_push : ∀ j : Fin guards.length, out.rc.emb.pushPath (gSub j) =
    (guards[j]).subpath (bR (gA j)) ((guards[j]).verts.length - 1 - bR (gB j))

private lemma cyclicSublist_reverse_iff {A D : List ℕ} :
    CyclicSublist A.reverse D ↔ CyclicSublist A D.reverse := by
  have hrev_rot : ∀ (L : List ℕ) (r : ℕ), ∃ r', (L.rotate r).reverse = L.reverse.rotate r' := by
    intro L r
    by_cases h0 : L.length = 0
    · have hL : L = [] := List.eq_nil_of_length_eq_zero h0; subst hL; exact ⟨0, rfl⟩
    · have hpos : 0 < L.length := Nat.pos_of_ne_zero h0
      let k := r % L.length
      have hk : k < L.length := Nat.mod_lt r hpos
      refine ⟨L.length - k, ?_⟩
      rw [← List.rotate_mod L r, List.rotate_eq_drop_append_take (le_of_lt hk), List.reverse_append]
      have hsplit : L.reverse = (L.drop k).reverse ++ (L.take k).reverse := by
        rw [← List.reverse_append, List.take_append_drop]
      conv_rhs => rw [hsplit]
      have hlen : (L.drop k).reverse.length = L.length - k := by simp
      rw [← hlen, List.rotate_append_length_eq]
  constructor
  · rintro ⟨r, hr⟩
    obtain ⟨r', hr'⟩ := hrev_rot D r
    exact ⟨r', hr' ▸ by simpa using List.reverse_sublist.mpr hr⟩
  · rintro ⟨r, hr⟩
    obtain ⟨r', hr'⟩ := hrev_rot D.reverse r
    have hsub : A.reverse.Sublist (D.reverse.rotate r).reverse := List.reverse_sublist.mpr hr
    rw [hr', List.reverse_reverse] at hsub
    exact ⟨r', hsub⟩

private lemma path_in_cycle_cyclicSublist {G : Graph} {P : Path} {D : Cycle}
    (hP : P.IsPathIn G {v | v < G.n} {e | e < G.m}) (hD : D.IsCycleIn G)
    (hP_len : 2 ≤ P.verts.length) (hP_E : ∀ e ∈ P.edges, e ∈ D.edges) :
    CyclicSublist P.verts D.verts ∨ CyclicSublist P.verts D.verts.reverse := by
  let L := D.verts.length
  have hL_pos : 0 < L := hD.1
  have hEL : P.edges.length + 1 = P.verts.length := hP.2.2.1
  have hD_nd : D.verts.Nodup := hD.2.2.1
  have hP_nd : P.verts.Nodup := hP.2.1
  have hstep : ∀ k (hk : k + 1 < P.verts.length),
      P.verts[k]'(by omega) ∈ D.verts ∧ P.verts[k + 1]'hk ∈ D.verts ∧
      (D.verts.idxOf (P.verts[k + 1]'hk) = (D.verts.idxOf (P.verts[k]'(by omega)) + 1) % L ∨
       D.verts.idxOf (P.verts[k + 1]'hk) = (D.verts.idxOf (P.verts[k]'(by omega)) + L - 1) % L) := by
    intro k hk
    have hke : k < P.edges.length := by omega
    obtain ⟨heP_lt, _, hJP⟩ := hP.2.2.2.2 ⟨k, hke⟩
    rw [List.getD_eq_getElem _ _ (by omega), List.getD_eq_getElem _ _ hk] at hJP
    obtain ⟨j, hj, hj_eq⟩ := List.mem_iff_getElem.mp (hP_E _ (List.getElem_mem hke))
    obtain ⟨heD_lt, hJD⟩ := hD.2.2.2.2.2 ⟨j, hj⟩
    have hjL : j < L := by dsimp [L]; have := hD.2.1; omega
    simp only [Fin.getElem_fin] at hJP hJD
    rw [List.getD_eq_getElem _ _ hjL, List.getD_eq_getElem _ _ (Nat.mod_lt _ hL_pos)] at hJD
    have hedge_eq : G.edge ⟨D.edges[j]'hj, heD_lt⟩ = G.edge ⟨P.edges[k]'hke, heP_lt⟩ := by
      congr 1; exact Fin.ext hj_eq
    rw [hedge_eq] at hJD
    have hor : (P.verts[k]'(by omega) = D.verts[j]'hjL ∧ P.verts[k + 1]'hk = D.verts[(j + 1) % L]'(Nat.mod_lt _ hL_pos)) ∨
        (P.verts[k]'(by omega) = D.verts[(j + 1) % L]'(Nat.mod_lt _ hL_pos) ∧ P.verts[k + 1]'hk = D.verts[j]'hjL) := by
      rcases hJP with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rcases hJD with ⟨h3, h4⟩ | ⟨h3, h4⟩
      · exact Or.inl ⟨h1.symm.trans h3, h2.symm.trans h4⟩
      · exact Or.inr ⟨h1.symm.trans h3, h2.symm.trans h4⟩
      · exact Or.inr ⟨h2.symm.trans h4, h1.symm.trans h3⟩
      · exact Or.inl ⟨h2.symm.trans h4, h1.symm.trans h3⟩
    rcases hor with ⟨ha, hb⟩ | ⟨ha, hb⟩
    · refine ⟨ha ▸ List.getElem_mem hjL, hb ▸ List.getElem_mem _, Or.inl ?_⟩
      rw [ha, hb, List.Nodup.idxOf_getElem hD_nd j hjL, List.Nodup.idxOf_getElem hD_nd _ (Nat.mod_lt _ hL_pos)]
    · refine ⟨ha ▸ List.getElem_mem _, hb ▸ List.getElem_mem hjL, Or.inr ?_⟩
      rw [ha, hb, List.Nodup.idxOf_getElem hD_nd _ (Nat.mod_lt _ hL_pos), List.Nodup.idxOf_getElem hD_nd j hjL]
      by_cases h1 : j + 1 < L
      · rw [Nat.mod_eq_of_lt h1]; show j = (j + 1 + L - 1) % L
        rw [show j + 1 + L - 1 = j + L by omega, Nat.add_mod_right, Nat.mod_eq_of_lt hjL]
      · have hj_eq' : j + 1 = L := by omega
        rw [hj_eq', Nat.mod_self]; show j = (0 + L - 1) % L
        rw [Nat.mod_eq_of_lt (by omega : 0 + L - 1 < L)]; omega
  have hP_sub_D : ∀ k (hk : k < P.verts.length), P.verts[k]'hk ∈ D.verts := by
    intro k hk
    by_cases hk1 : k + 1 < P.verts.length
    · exact (hstep k hk1).1
    · have hkp : k - 1 + 1 = k := by omega
      have h' := (hstep (k - 1) (by omega)).2.1
      convert h' using 2; omega
  have hP_le_L : P.verts.length ≤ L := by
    have hsub : P.verts.toFinset ⊆ D.verts.toFinset := fun v hv => by
      obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp (List.mem_toFinset.mp hv)
      exact List.mem_toFinset.mpr (hP_sub_D k hk)
    have hcard := Finset.card_le_card hsub
    simpa [List.toFinset_card_of_nodup hP_nd, List.toFinset_card_of_nodup hD_nd] using hcard
  have hi0_lt : D.verts.idxOf (P.verts[0]'(by omega)) < L :=
    List.idxOf_lt_length_iff.mpr (hP_sub_D 0 (by omega))
  let i0 := D.verts.idxOf (P.verts[0]'(by omega))
  rcases (hstep 0 (by omega)).2.2 with hfwd | hrev
  · left
    have hind : ∀ k (hk : k < P.verts.length), D.verts.idxOf (P.verts[k]'hk) = (i0 + k) % L := by
      intro k
      induction k using Nat.strong_induction_on with
      | _ k ih =>
        intro hk
        match k with
        | 0 => simp [i0, Nat.mod_eq_of_lt hi0_lt]
        | 1 => simpa [i0] using hfwd
        | m + 2 =>
          have hm1 := ih (m + 1) (by omega) (by omega)
          have hm0 := ih m (by omega) (by omega)
          rcases (hstep (m + 1) hk).2.2 with h1 | h2
          · rw [h1, hm1, Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, show i0 + (m + 1) + 1 = i0 + (m + 2) by omega]
          · exfalso
            have hmod_eq : ((i0 + (m + 1)) % L + L - 1) % L = (i0 + m) % L := by
              have hlt := Nat.mod_lt (i0 + (m + 1)) hL_pos
              have h1' : (i0 + (m + 1)) % L + L - 1 = (i0 + (m + 1)) % L + (L - 1) := by omega
              rw [h1', Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
              have h2' : i0 + (m + 1) + (L - 1) = i0 + m + L := by omega
              rw [h2', Nat.add_mod_right]
            have hidx_eq : D.verts.idxOf (P.verts[m + 2]'hk) = D.verts.idxOf (P.verts[m]'(by omega)) := by
              rw [h2, hm1, hmod_eq, hm0]
            have hv_eq : P.verts[m + 2]'hk = P.verts[m]'(by omega) := by
              have h1' := List.getElem_idxOf (List.idxOf_lt_length_iff.mpr (hP_sub_D (m + 2) hk))
              have h2' := List.getElem_idxOf (List.idxOf_lt_length_iff.mpr (hP_sub_D m (by omega)))
              rw [← h1', ← h2']; congr 1
            have := (List.Nodup.getElem_inj_iff hP_nd).mp hv_eq; omega
    refine ⟨i0, ?_⟩
    have htake : (D.verts.rotate i0).take P.verts.length = P.verts := by
      apply List.ext_getElem (by simp; omega)
      intro k hk1 hk2
      rw [List.getElem_take, List.getElem_rotate]
      have hidx := hind k hk2
      have hget := List.getElem_idxOf (List.idxOf_lt_length_iff.mpr (hP_sub_D k hk2))
      rw [← hget]; congr 1; rw [hidx, Nat.add_comm]
    rw [← htake]; exact List.take_sublist _ _
  · right
    let r0 := L - 1 - i0
    have hr0_lt : r0 < L := by dsimp [r0]; omega
    have hstep_rev : ∀ a < L, (L - 1 - a + L - 1) % L = L - 1 - (a + 1) % L := by
      intro a ha
      by_cases ha1 : a + 1 < L
      · rw [Nat.mod_eq_of_lt ha1, show L - 1 - a + L - 1 = (L - 1 - (a + 1)) + L by omega,
            Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      · have hae : a = L - 1 := by omega
        subst hae
        rw [show L - 1 + 1 = L by omega, Nat.mod_self, show L - 1 - (L - 1) + L - 1 = L - 1 by omega,
            Nat.mod_eq_of_lt (by omega)]; omega
    have hind : ∀ k (hk : k < P.verts.length), D.verts.idxOf (P.verts[k]'hk) = L - 1 - (r0 + k) % L := by
      intro k
      induction k using Nat.strong_induction_on with
      | _ k ih =>
        intro hk
        match k with
        | 0 =>
          have h0 : (r0 + 0) % L = r0 := Nat.mod_eq_of_lt hr0_lt
          rw [h0]; change i0 = L - 1 - (L - 1 - i0); omega
        | 1 =>
          have h1 : (i0 + L - 1) % L = L - 1 - (r0 + 1) % L := by
            have := hstep_rev r0 hr0_lt
            rwa [show L - 1 - r0 = i0 by dsimp [r0]; omega] at this
          exact hrev.trans h1
        | m + 2 =>
          have hm1 := ih (m + 1) (by omega) (by omega)
          have hm0 := ih m (by omega) (by omega)
          rcases (hstep (m + 1) hk).2.2 with h1 | h2
          · exfalso
            have hlt := Nat.mod_lt (r0 + m) hL_pos
            have hmod_eq : (L - 1 - (r0 + (m + 1)) % L + 1) % L = L - 1 - (r0 + m) % L := by
              have hstep1 : (r0 + (m + 1)) % L = ((r0 + m) % L + 1) % L := by
                simp only [← Nat.add_assoc, Nat.add_mod, Nat.mod_mod]
              rw [hstep1]
              by_cases ha : (r0 + m) % L + 1 < L
              · rw [Nat.mod_eq_of_lt ha, show L - 1 - ((r0 + m) % L + 1) + 1 = L - 1 - (r0 + m) % L by omega,
                    Nat.mod_eq_of_lt (by omega)]
              · have hae : (r0 + m) % L = L - 1 := by omega
                rw [hae, show L - 1 + 1 = L by omega, Nat.mod_self, show L - 1 - 0 + 1 = L by omega, Nat.mod_self]
                omega
            have hidx_eq : D.verts.idxOf (P.verts[m + 2]'hk) = D.verts.idxOf (P.verts[m]'(by omega)) := by
              rw [h1, hm1, hmod_eq, hm0]
            have hv_eq : P.verts[m + 2]'hk = P.verts[m]'(by omega) := by
              have h1' := List.getElem_idxOf (List.idxOf_lt_length_iff.mpr (hP_sub_D (m + 2) hk))
              have h2' := List.getElem_idxOf (List.idxOf_lt_length_iff.mpr (hP_sub_D m (by omega)))
              rw [← h1', ← h2']; congr 1
            have := (List.Nodup.getElem_inj_iff hP_nd).mp hv_eq; omega
          · rw [h2, hm1, hstep_rev _ (Nat.mod_lt _ hL_pos)]
            congr 1; simp only [show r0 + (m + 2) = r0 + (m + 1) + 1 by omega, Nat.add_mod, Nat.mod_mod]
    refine ⟨r0, ?_⟩
    have htake : (D.verts.reverse.rotate r0).take P.verts.length = P.verts := by
      apply List.ext_getElem (by simp; omega)
      intro k hk1 hk2
      rw [List.getElem_take, List.getElem_rotate, List.getElem_reverse]
      have hidx := hind k hk2
      have hget := List.getElem_idxOf (List.idxOf_lt_length_iff.mpr (hP_sub_D k hk2))
      rw [← hget]; congr 1; simp only [List.length_reverse]; rw [hidx, Nat.add_comm]
    rw [← htake]; exact List.take_sublist _ _

/-- Parametric planar band step (`runPlanarBandStep_of_choices`): accepts an explicit strip
extraction `ext` (built from any `rc` and Lemma 10.6 strip `(Z_g, sel, st)` via
`planarStripExtract_of_strip`), any retained rectangle `rect`, and explicit non-vortex cell
refinements `ms_out_sfs` and `ms_r`, returning `(out, extra)` built from those exact objects. -/
theorem runPlanarBandStep_of_choices {S : Society} {R : Rendition} (T : TracedMap S R)
    (hS : S.IsValid) (hR : R.IsRendition S) (hCyl : R.IsCylindrical)
    (arcChoice : Fin R.cells.length → Bool)
    {s p n c : ℕ} (hn : 10 ≤ n) (hs : 0 < s)
    {C : Fin s → Cycle} (hN : T.IsNest hR C)
    (hc_room : c + wallBandStepD p * n < s)
    {mP g1 g2 : ℕ}
    (P_paths : Fin mP → Path) (radX₀ radY₀ : Fin mP → Path)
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
      let all : List Path := List.ofFn radX₀ ++ List.ofFn radG1 ++ (List.ofFn radY₀).reverse ++ List.ofFn radG2
      ∀ a b : Fin all.length, a ≠ b → Disjoint {v | v ∈ all[a].verts} {v | v ∈ all[b].verts})
    (hAll_cyc :
      let all : List Path := List.ofFn radX₀ ++ List.ofFn radG1 ++ (List.ofFn radY₀).reverse ++ List.ofFn radG2
      CyclicSublist (all.map Path.first) S.sites)
    {kR : ℕ} (L_crop : List Path) (R_crop : Fin kR → Path)
    (hL_path : ∀ q ∈ L_crop, q.IsPathIn S.graph {v | v < S.graph.n} {e | e < S.graph.m})
    (hR_orth : ∀ r : Fin kR, T.IsOrthogonal arcChoice hs
      (fun m => T.fullTrace hR (hN.grounded m) (hN.avoids_center m)) C (R_crop r))
    (hP_in_crop : ∀ i : Fin mP, P_paths i ∈ L_crop ∧
      ∃ a b : Fin kR, a ≠ b ∧ R_crop a = radX₀ i ∧ R_crop b = radY₀ i ∧
        (P_paths i).first = (radX₀ i).first ∧ (P_paths i).last = (radY₀ i).first)
    (hP_disj : ∀ i j : Fin mP, i ≠ j → Disjoint {v | v ∈ (P_paths i).verts} {v | v ∈ (P_paths j).verts})
    (guards : List Path)
    (hguards_miss_P : ∀ q ∈ guards, ∀ i : Fin mP, Disjoint {v | v ∈ q.verts} {v | v ∈ (P_paths i).verts})
    (hguards_in_L : ∀ q ∈ guards, q ∈ L_crop)
    (ext : PlanarStripExtract T hR arcChoice hn hs hN hc_room P_paths radX₀ radY₀ radG1 radG2 R_crop guards)
    (hM_out_node_iff : ∀ v ∈ (T.outerSubgraph arcChoice ext.rc.Γ_g).verts, ext.rc.M_out.IsNode v ↔ R.map.IsNode v)
    (hrings : RingCropOuterRings T hR arcChoice hN ⟨c + Wall.lemma106L p + 1, bandStep_g_lt hn hc_room⟩ ext.rc)
    (rect : RetainedRectData ext.rc.S_g ext.Z_g (8 * n) (bandStep_8n_ge4 hn) ext.st)
    (ms_out_sfs : MultiCellStepSfs { toNodeMap := ext.rc.M_out, real := fun _ => false } ext.rc.outerCells)
    (ms_r : MultiCellStep { toNodeMap := rectMapLift ext.rc rect, real := fun _ => false } (liftRectCells ext.rc rect)) :
    ∃ (out : PlanarBandStepOutput T hR arcChoice hn hs hN hc_room P_paths radX₀ radY₀ radG1 radG2 guards),
      Nonempty (PlanarBandStepExtra T hR arcChoice hn hs hN hc_room P_paths radX₀ radY₀ radG1 radG2 R_crop guards out) ∧
      out.rc = ext.rc ∧ out.Z_g = ext.Z_g ∧ out.sel = ext.sel ∧
      HEq out.st ext.st ∧ HEq out.rect rect ∧
      out.rbm.rb.surfCells = ext.rc.outerCells ++ liftRectCells ext.rc rect ∧
      ∃ (skel : PlanarBandSkeletonSpec (ext.rc.emb.vEmb rect.x1) (ext.rc.emb.vEmb rect.xR)
          (ext.rc.emb.vEmb rect.yR) (ext.rc.emb.vEmb rect.y1)
          (rect.inX.map ext.rc.emb.vEmb) out.inG1 (rect.inY.map ext.rc.emb.vEmb) out.inG2
          (rect.inR.map ext.rc.emb.vEmb) (rect.inL.map ext.rc.emb.vEmb))
        (h1 : ms_out_sfs.ms.M'.toNodeMap.toMap.IsClosed) (hB : skel.B.toMap.IsClosed)
        (hL1 : ms_out_sfs.ms.M'.toNodeMap.faceLength
          (ms_out_sfs.ms.M'.toNodeMap.faceStep^[out.shift] ⟨ext.rc.hole_out.1, Nat.lt_of_lt_of_le ext.rc.hole_out.2 ms_out_sfs.ms.hF⟩) =
          skel.B.faceLength skel.b₁)
        (hSb1 : skel.B.IsSimpleFace skel.b₁)
        (hP1 : (ms_out_sfs.ms.M'.toNodeMap.pasteSimpleFace skel.B
          (ms_out_sfs.ms.M'.toNodeMap.faceStep^[out.shift] ⟨ext.rc.hole_out.1, Nat.lt_of_lt_of_le ext.rc.hole_out.2 ms_out_sfs.ms.hF⟩)
          skel.b₁ h1 hB hL1 hSb1).toMap.IsClosed)
        (h2 : ms_r.M'.toNodeMap.toMap.IsClosed)
        (hL2 : (ms_out_sfs.ms.M'.toNodeMap.pasteSimpleFace skel.B
          (ms_out_sfs.ms.M'.toNodeMap.faceStep^[out.shift] ⟨ext.rc.hole_out.1, Nat.lt_of_lt_of_le ext.rc.hole_out.2 ms_out_sfs.ms.hF⟩)
          skel.b₁ h1 hB hL1 hSb1).faceLength
          (Map.pasteInR ms_out_sfs.ms.M'.toNodeMap.toMap skel.B.toMap
            (ms_out_sfs.ms.M'.toNodeMap.faceStep^[out.shift] ⟨ext.rc.hole_out.1, Nat.lt_of_lt_of_le ext.rc.hole_out.2 ms_out_sfs.ms.hF⟩)
            skel.b₁ h1 hB hL1 hSb1 skel.b₂ skel.hb12) =
          ms_r.M'.toNodeMap.faceLength ⟨rect.f_rect.1, Nat.lt_of_lt_of_le rect.f_rect.2 ms_r.hF⟩)
        (hS2 : ms_r.M'.toNodeMap.IsSimpleFace ⟨rect.f_rect.1, Nat.lt_of_lt_of_le rect.f_rect.2 ms_r.hF⟩),
        out.rbm.rb.M_ref =
          (ms_out_sfs.ms.M'.toNodeMap.pasteSimpleFace skel.B
            (ms_out_sfs.ms.M'.toNodeMap.faceStep^[out.shift] ⟨ext.rc.hole_out.1, Nat.lt_of_lt_of_le ext.rc.hole_out.2 ms_out_sfs.ms.hF⟩)
            skel.b₁ h1 hB hL1 hSb1).pasteSimpleFace ms_r.M'.toNodeMap
            (Map.pasteInR ms_out_sfs.ms.M'.toNodeMap.toMap skel.B.toMap
              (ms_out_sfs.ms.M'.toNodeMap.faceStep^[out.shift] ⟨ext.rc.hole_out.1, Nat.lt_of_lt_of_le ext.rc.hole_out.2 ms_out_sfs.ms.hF⟩)
              skel.b₁ h1 hB hL1 hSb1 skel.b₂ skel.hb12)
            ⟨rect.f_rect.1, Nat.lt_of_lt_of_le rect.f_rect.2 ms_r.hF⟩
            hP1 h2 hL2 hS2 := by
  classical
  let g : Fin s := ⟨c + Wall.lemma106L p + 1, bandStep_g_lt hn hc_room⟩
  obtain ⟨prep, hprep_rect⟩ := planarBand_rectPrep_of T hR hCyl arcChoice hn hs hN hc_room P_paths radX₀ radY₀
    radG1 radG2 hRadX₀_orth hRadY₀_orth hAll_disj L_crop R_crop hL_path hR_orth hP_in_crop hP_disj
    guards hguards_miss_P hguards_in_L ext rect
  subst hprep_rect
  let rc := ext.rc
  let sel := ext.sel
  let st := ext.st
  let rect := prep.rect
  let radX : Fin (8 * n) → Path := fun k => radX₀ (sel k)
  let radY : Fin (8 * n) → Path := fun k => radY₀ (sel k)
  let bx : Fin (8 * n) → ℕ := fun k => ext.bX0 (sel k)
  let by_ : Fin (8 * n) → ℕ := fun k => ext.bY0 (sel k)
  have hbx : ∀ k, bx k + 1 < (radX k).verts.length := fun k => ext.hbX0 (sel k)
  have hby : ∀ k, by_ k + 1 < (radY k).verts.length := fun k => ext.hbY0 (sel k)
  -- Refine and paste the mixed planar band `rbm` with outer-cycle enclosure:
  obtain ⟨rbm, hring_enclose, hrbm_cells, skel, h1_cl, hB_cl, hL1_eq, hSb1, hP1_cl, h2_cl, hL2_eq, hS2, hrbm_Mref⟩ :=
    refineAndPastePlanarBandMixed_with_rings_of T hR hCyl arcChoice hN g rc hrings
      (bandStep_8n_ge4 hn) rect prep.inG1 prep.inG2 prep.shift prep.hrot ms_out_sfs ms_r
  -- Sublist disjointness and cyclic order for `radX, radG1, radY.rev, radG2`:
  have hSubAll_disj :
      let all : List Path := List.ofFn radX ++ List.ofFn radG1 ++ (List.ofFn radY).reverse ++ List.ofFn radG2
      ∀ a b : Fin all.length, a ≠ b → Disjoint {v | v ∈ all[a].verts} {v | v ∈ all[b].verts} := by
    intro all a b hab
    let all0 : List Path := List.ofFn radX₀ ++ List.ofFn radG1 ++ (List.ofFn radY₀).reverse ++ List.ofFn radG2
    have hlen0 : all0.length = mP + g1 + mP + g2 := by simp [all0]; omega
    let f : Fin all.length → ℕ := fun p =>
      if h1 : p.1 < 8 * n then (sel ⟨p.1, h1⟩).1
      else if h2 : p.1 < 8 * n + g1 then mP + (p.1 - 8 * n)
      else if h3 : p.1 < 8 * n + g1 + 8 * n then mP + g1 + (mP - 1 - (sel ⟨8 * n - 1 - (p.1 - (8 * n + g1)), by omega⟩).1)
      else mP + g1 + mP + (p.1 - (8 * n + g1 + 8 * n))
    have hlen : all.length = 8 * n + g1 + 8 * n + g2 := by simp [all]; omega
    have hf_lt : ∀ p : Fin all.length, f p < all0.length := fun p => by
      have hp2 : p.1 < 8 * n + g1 + 8 * n + g2 := hlen ▸ p.2
      rw [hlen0]; dsimp only [f]; split_ifs with h1 h2 h3
      · have := (sel ⟨p.1, h1⟩).2; omega
      · omega
      · have := (sel ⟨8 * n - 1 - (p.1 - (8 * n + g1)), by omega⟩).2; omega
      · omega
    have hmap_eq : ∀ p : Fin all.length, all[p] = all0[f p]'(hf_lt p) := fun p => by
      have hp2 : p.1 < 8 * n + g1 + 8 * n + g2 := hlen ▸ p.2
      simp only [Fin.getElem_fin]; dsimp only [all, all0, f]; split_ifs with h1 h2 h3
      · rw [List.getElem_append_left (by simp; omega), List.getElem_append_left (by simp; omega),
            List.getElem_append_left (by simp; omega), List.getElem_ofFn,
            List.getElem_append_left (by simp; omega), List.getElem_append_left (by simp; omega),
            List.getElem_append_left (by simp), List.getElem_ofFn]
      · rw [List.getElem_append_left (by simp; omega), List.getElem_append_left (by simp; omega),
            List.getElem_append_right (by simp; omega), List.getElem_ofFn,
            List.getElem_append_left (by simp; omega), List.getElem_append_left (by simp; omega),
            List.getElem_append_right (by simp), List.getElem_ofFn]
        simp only [List.length_ofFn]; congr 1; exact Fin.ext (by dsimp; omega)
      · rw [List.getElem_append_left (by simp; omega), List.getElem_append_right (by simp; omega),
            List.getElem_reverse, List.getElem_ofFn,
            List.getElem_append_left (by simp; omega), List.getElem_append_right (by simp),
            List.getElem_reverse, List.getElem_ofFn]
        simp only [radY, List.length_append, List.length_ofFn]; congr 1
        exact Fin.ext (by dsimp; have := (sel ⟨8 * n - 1 - (p.1 - (8 * n + g1)), by omega⟩).2; omega)
      · rw [List.getElem_append_right (by simp; omega), List.getElem_ofFn,
            List.getElem_append_right (by simp; omega), List.getElem_ofFn]
        simp only [List.length_append, List.length_reverse, List.length_ofFn]; congr 1; exact Fin.ext (by dsimp; omega)
    rw [hmap_eq a, hmap_eq b]
    exact hAll_disj ⟨f a, hf_lt a⟩ ⟨f b, hf_lt b⟩ fun h => hab (by
      have hv : f a = f b := congrArg Fin.val h
      have ha_lt : a.1 < 8 * n + g1 + 8 * n + g2 := hlen ▸ a.2
      have hb_lt : b.1 < 8 * n + g1 + 8 * n + g2 := hlen ▸ b.2
      dsimp only [f] at hv
      by_cases ha1 : a.1 < 8 * n <;> by_cases hb1 : b.1 < 8 * n
      · simp only [ha1, hb1, ↓reduceDIte] at hv
        have heq : (⟨a.1, ha1⟩ : Fin (8 * n)) = ⟨b.1, hb1⟩ := ext.hsel_mono.injective (Fin.ext hv)
        have hval := congrArg Fin.val heq
        exact Fin.ext hval
      · simp only [ha1, hb1, ↓reduceDIte] at hv
        have hsa := (sel ⟨a.1, ha1⟩).2
        split_ifs at hv with hb2 hb3
        · omega
        · have hsb := (sel ⟨8 * n - 1 - (b.1 - (8 * n + g1)), by omega⟩).2; omega
        · omega
      · simp only [ha1, hb1, ↓reduceDIte] at hv
        have hsb := (sel ⟨b.1, hb1⟩).2
        split_ifs at hv with ha2 ha3
        · omega
        · have hsa := (sel ⟨8 * n - 1 - (a.1 - (8 * n + g1)), by omega⟩).2; omega
        · omega
      · simp only [ha1, hb1, ↓reduceDIte] at hv
        by_cases ha2 : a.1 < 8 * n + g1 <;> by_cases hb2 : b.1 < 8 * n + g1
        · simp only [ha2, hb2, ↓reduceDIte] at hv; exact Fin.ext (by omega)
        · simp only [ha2, hb2, ↓reduceDIte] at hv
          split_ifs at hv with hb3
          · have hsb := (sel ⟨8 * n - 1 - (b.1 - (8 * n + g1)), by omega⟩).2; omega
          · omega
        · simp only [ha2, hb2, ↓reduceDIte] at hv
          split_ifs at hv with ha3
          · have hsa := (sel ⟨8 * n - 1 - (a.1 - (8 * n + g1)), by omega⟩).2; omega
          · omega
        · simp only [ha2, hb2, ↓reduceDIte] at hv
          by_cases ha3 : a.1 < 8 * n + g1 + 8 * n <;> by_cases hb3 : b.1 < 8 * n + g1 + 8 * n
          · simp only [ha3, hb3, ↓reduceDIte] at hv
            have hsa := (sel ⟨8 * n - 1 - (a.1 - (8 * n + g1)), by omega⟩).2
            have hsb := (sel ⟨8 * n - 1 - (b.1 - (8 * n + g1)), by omega⟩).2
            have heq := ext.hsel_mono.injective (Fin.ext (by omega : (sel ⟨8 * n - 1 - (a.1 - (8 * n + g1)), by omega⟩).1 = (sel ⟨8 * n - 1 - (b.1 - (8 * n + g1)), by omega⟩).1))
            have := congrArg Fin.val heq; dsimp at this; exact Fin.ext (by omega)
          · simp only [ha3, hb3, ↓reduceDIte] at hv; have := (sel ⟨8 * n - 1 - (a.1 - (8 * n + g1)), by omega⟩).2; omega
          · simp only [ha3, hb3, ↓reduceDIte] at hv; have := (sel ⟨8 * n - 1 - (b.1 - (8 * n + g1)), by omega⟩).2; omega
          · simp only [ha3, hb3, ↓reduceDIte] at hv; exact Fin.ext (by omega))
  have hSubAll_cyc :
      let all : List Path := List.ofFn radX ++ List.ofFn radG1 ++ (List.ofFn radY).reverse ++ List.ofFn radG2
      CyclicSublist (all.map Path.first) S.sites := by
    intro all
    have hsub : all.Sublist (List.ofFn radX₀ ++ List.ofFn radG1 ++ (List.ofFn radY₀).reverse ++ List.ofFn radG2) :=
      (((sublist_ofFn_strictMono sel ext.hsel_mono radX₀).append (List.Sublist.refl _)).append
        (List.reverse_sublist.mpr (sublist_ofFn_strictMono sel ext.hsel_mono radY₀))).append (List.Sublist.refl _)
    obtain ⟨r, hr⟩ := hAll_cyc
    exact ⟨r, (hsub.map Path.first).trans hr⟩
  -- Build mixed face cycles `cyc` and trace/2-color them `tr`:
  obtain ⟨cyc⟩ := buildPlanarFaceCycles_mixed T hS hR hCyl arcChoice hn hs hN (bandStep_g_room hn hc_room) rc
    radX radY (fun k => hRadX₀_orth (sel k)) (fun k => hRadY₀_orth (sel k))
    bx by_ hbx hby (fun k => ext.hbX0_Cg (sel k)) (fun k => ext.hbY0_Cg (sel k))
    (rc.emb.eEmb '' rect.E_rect) {v | v ∈ rect.inX.map rc.emb.vEmb} {v | v ∈ rect.inY.map rc.emb.vEmb}
    prep.hbx_E prep.hby_E prep.hbx_Ω_inX prep.hby_Ω_inY st.rails ext.hst_paths ext.hst_proper
    (fun k => by rw [(ext.hst_orig k).2.1]; exact (ext.hcrop_P (sel k)).2.2.2.2.2.1)
    (fun k => by rw [(ext.hst_orig k).2.2]; exact (ext.hcrop_P (sel k)).2.2.2.2.2.2.1)
    (fun k hk1 hk2 e he => by obtain ⟨e0, he0, rfl⟩ := List.mem_map.mp he; exact ⟨e0, rect.hrails_E k hk1 hk2 e0 he0, rfl⟩)
    prep.hbx_disj_self prep.hby_disj_self
    (fun k₁ k₂ hk => Set.disjoint_left.mpr fun v hv1 hv2 =>
      Set.disjoint_left.mp (hP_disj (sel k₁) (sel k₂) (fun h => hk (ext.hsel_mono.injective h)))
        ((prep.hfull_verts k₁ v).mp hv1) ((prep.hfull_verts k₂ v).mp hv2))
    radG1 radG2 hG1_orth hG2_orth hSubAll_disj hSubAll_cyc
  obtain ⟨tr⟩ := tracePlanarFaceCycles_mixed T hR hCyl arcChoice hn hs hN (bandStep_g_room hn hc_room) rc
    rect prep.inG1 prep.inG2 rbm radX radY (fun k => hRadX₀_orth (sel k)) (fun k => hRadY₀_orth (sel k))
    bx by_ hbx hby (fun k => ext.hbX0_Ω (sel k)) (fun k => ext.hbY0_Ω (sel k)) prep.hbx_E
    prep.tXR prep.tYR prep.tXM prep.tYM prep.tX0 prep.tY0 prep.tX1 prep.tY1
    prep.htXR_le prep.htYR_le prep.htXM_le prep.htYM_le prep.htX0_le prep.htY0_le prep.htX1_le prep.htY1_le
    prep.htXR_E prep.htYR_E prep.htXM_E prep.htYM_E prep.htX0_E prep.htY0_E prep.htX1_E prep.htY1_E
    prep.htXR_op1 prep.htYR_op1 prep.htXM_op1 prep.htYM_op1 prep.htX0_op2 prep.htY0_op2 prep.htX1_op2 prep.htY1_op2
    (fun b₁ b₂ k₁ k₂ hne => by
      let all : List Path := List.ofFn radX ++ List.ofFn radG1 ++ (List.ofFn radY).reverse ++ List.ofFn radG2
      let f : Bool × Fin (8 * n) → Fin all.length := fun q =>
        if q.1 then ⟨q.2.1, by simp [all]; omega⟩ else ⟨8 * n + g1 + (8 * n - 1 - q.2.1), by simp [all]; omega⟩
      have hf_eq : ∀ q : Bool × Fin (8 * n), all[f q] = if q.1 then radX q.2 else radY q.2 := by
        rintro ⟨b, k⟩; cases b
        · simp only [Fin.getElem_fin]; dsimp [f, all]
          rw [List.getElem_append_left (by simp; omega), List.getElem_append_right (by simp), List.getElem_reverse, List.getElem_ofFn]
          simp only [List.length_append, List.length_ofFn]; congr 1; exact Fin.ext (by dsimp; have := k.2; omega)
        · simp only [Fin.getElem_fin]; dsimp [f, all]
          rw [List.getElem_append_left (by simp; omega), List.getElem_append_left (by simp; omega), List.getElem_append_left (by simp), List.getElem_ofFn]
      have hf_ne : f (b₁, k₁) ≠ f (b₂, k₂) := fun h => hne (by
        have hv : (f (b₁, k₁)).1 = (f (b₂, k₂)).1 := congrArg Fin.val h
        have hk1 := k₁.2; have hk2 := k₂.2
        cases b₁ <;> cases b₂
        · have hv' : 8 * n + g1 + (8 * n - 1 - k₁.1) = 8 * n + g1 + (8 * n - 1 - k₂.1) := hv
          have hk_eq : k₁.1 = k₂.1 := by omega
          exact Prod.ext rfl (Fin.ext hk_eq)
        · have hv' : 8 * n + g1 + (8 * n - 1 - k₁.1) = k₂.1 := hv; omega
        · have hv' : k₁.1 = 8 * n + g1 + (8 * n - 1 - k₂.1) := hv; omega
        · have hv' : k₁.1 = k₂.1 := hv; exact Prod.ext rfl (Fin.ext hv'))
      have hd := hSubAll_disj (f (b₁, k₁)) (f (b₂, k₂)) hf_ne
      rwa [hf_eq (b₁, k₁), hf_eq (b₂, k₂)] at hd)
    ext.hst_paths
    (fun k => by rw [(ext.hst_orig k).2.1]; exact (ext.hcrop_P (sel k)).2.2.2.2.2.1)
    (fun k => by rw [(ext.hst_orig k).2.2]; exact (ext.hcrop_P (sel k)).2.2.2.2.2.2.1)
    ext.hst_disj
    (fun v hv => let ⟨r, hr⟩ := st.hX'_seg; List.mem_rotate.mp (hr.sublist.subset hv))
    (fun v hv => let ⟨r, hr⟩ := prep.hY'_seg_fwd; List.mem_rotate.mp (hr.sublist.subset hv))
    radG1 radG2 cyc
  let out : PlanarBandStepOutput T hR arcChoice hn hs hN hc_room P_paths radX₀ radY₀ radG1 radG2 guards := {
    rc := rc, Z_g := ext.Z_g, Z1 := ext.Z_g.image rc.emb.vEmb, hZ1_eq := rfl
    hZ1_card := prep.hZ1_card, hZ1_sub := prep.hZ1_sub
    hZ_g_lt := fun z hz => ⟨(ext.hZg_props z hz).1, (ext.hZg_props z hz).2.1⟩
    hZ1_miss_rpen := prep.hZ1_miss_rpen, hZ1_miss_Og := prep.hZ1_miss_Og
    sel := sel, hsel_mono := ext.hsel_mono, st := st, rect := rect
    inG1 := prep.inG1, inG2 := prep.inG2, shift := prep.shift, hrot := prep.hrot, rbm := rbm
    bx := bx, by_ := by_, hbx := hbx, hby := hby
    fullRail := fun k => (((radX k).subpath 0 (bx k)).append (rc.emb.pushPath (st.rails k))).append ((radY k).subpath 0 (by_ k)).reverse
    hfull_eq := fun _ => rfl, hfull_verts := prep.hfull_verts, hfull_miss_Z1 := prep.hfull_miss_Z1
    hmid_in_rect := fun m =>
      ⟨fun v hv => let ⟨u, hu, heq⟩ := List.mem_map.mp hv; ⟨u, rect.hrails_V ⟨3 * n + 4 + m.1, by have := m.2; omega⟩ (by dsimp; omega) (by dsimp; have := m.2; omega) u hu, heq⟩,
       fun e he => let ⟨e0, he0, heq⟩ := List.mem_map.mp he; ⟨e0, rect.hrails_E ⟨3 * n + 4 + m.1, by have := m.2; omega⟩ (by dsimp; omega) (by dsimp; have := m.2; omega) e0 he0, heq⟩⟩
    hmid_verts_or := prep.hmid_verts_or, hguards_miss_rect := prep.hguards_miss_rect
    D1 := cyc.D1, D2 := cyc.D2, Γ1 := tr.Γ1, Γ2 := tr.Γ2
    fg1 := cyc.fg1, fg2 := cyc.fg2, hfg1 := cyc.hfg1, hfg2 := cyc.hfg2
    hG1_inG1 := fun j => prep.hG1_mem_inG1 j _ (List.getElem_mem _) (cyc.hG1_trim j).1
    hG2_inG2 := fun j => prep.hG2_mem_inG2 j _ (List.getElem_mem _) (cyc.hG2_trim j).1
    hG1_mem_inG1 := prep.hG1_mem_inG1
    hG2_mem_inG2 := prep.hG2_mem_inG2
    hD_cyc := cyc.hD_cyc, hD_E := cyc.hD_E
    hD_parts := fun i =>
      ⟨fun v hv => (cyc.hD_parts i).1 v hv |>.imp id (prep.hfull_verts ⟨8 * n - 3 - i.1, by omega⟩ v).mp,
       fun v hv => (cyc.hD_parts i).2 v hv |>.imp id (prep.hfull_verts ⟨2 + i.1, by omega⟩ v).mp⟩
    hD_enc := cyc.hD_enc, hD_disj := cyc.hD_disj, hD12_disj := cyc.hD12_disj
    hmid_D := fun m i =>
      ⟨Set.disjoint_left.mpr fun v hv => Set.disjoint_left.mp (cyc.hmid_D m i).1 ((prep.hfull_verts _ v).mpr hv),
       Set.disjoint_left.mpr fun v hv => Set.disjoint_left.mp (cyc.hmid_D m i).2 ((prep.hfull_verts _ v).mpr hv)⟩
    hmid_G := fun m =>
      ⟨fun j => Set.disjoint_left.mpr fun v hv => Set.disjoint_left.mp ((cyc.hmid_G m).1 j) ((prep.hfull_verts _ v).mpr hv),
       fun j => Set.disjoint_left.mpr fun v hv => Set.disjoint_left.mp ((cyc.hmid_G m).2 j) ((prep.hfull_verts _ v).mpr hv)⟩
    hG1_trim := cyc.hG1_trim, hG2_trim := cyc.hG2_trim
    hΓ_props := tr.hΓ_props, hΓ_len4 := tr.hΓ_len4, hsep := tr.hsep, hnest := tr.hnest
    hmutual := tr.hmutual, hG_ord := tr.hG_ord, hpieces := tr.hpieces }
  have hports_off_all : ∀ i : Fin (3 * n + 2),
      let ports0 := [rc.emb.vEmb rect.xR] ++ rect.inR.map rc.emb.vEmb ++
        [rc.emb.vEmb rect.yR] ++ prep.inG1.reverse
      let ports1 := [rc.emb.vEmb rect.y1] ++ rect.inL.map rc.emb.vEmb ++
        [rc.emb.vEmb rect.x1] ++ prep.inG2.reverse
      (∀ v ∈ ports0, v ∉ (cyc.D1 i).verts ∧ v ∉ (cyc.D2 i).verts) ∧
      (∀ v ∈ ports1, v ∉ (cyc.D1 i).verts ∧ v ∉ (cyc.D2 i).verts) := by
    have hΩ_nd_rot : ([rc.emb.vEmb rect.x1] ++ rect.inX.map rc.emb.vEmb ++ [rc.emb.vEmb rect.xR] ++ prep.inG1 ++
        [rc.emb.vEmb rect.yR] ++ rect.inY.map rc.emb.vEmb ++ [rc.emb.vEmb rect.y1] ++ prep.inG2).Nodup :=
      prep.hrot ▸ List.nodup_rotate.mpr rc.hΩ_nd
    have hpos_in_full : ∀ v ∈ (T.innerSubgraph arcChoice rc.Γ_g).verts,
        v ∈ (T.innerSubgraph arcChoice (T.fullTrace hR (hN.grounded g) (hN.avoids_center g))).verts := by
      intro v hv; rw [rc.hΓ_eq] at hv
      rcases hv with (⟨c0, hc0, hlc0⟩ | ⟨idx, hd, hv'⟩) | ⟨z, hlz, hd⟩
      · obtain ⟨d, hd, hse⟩ := (T.posTrace_onCycle_iff _ c0).mp ⟨c0, hc0, T.map.toMap.sameEdge_refl c0⟩
        have hF := T.fullTrace_isCycle hR (hN.grounded g) (hN.avoids_center g)
        left; left
        rcases (T.map.toMap.sameEdge_iff T.valid.1).mp hse with h | h | h | h
        · exact ⟨d, hd, h ▸ hlc0⟩
        · obtain ⟨q, hq, rfl⟩ := List.mem_iff_getElem.mp hd
          exact ⟨_, List.getElem_mem _, (T.valid.lab_eq_of_sameVertex (hF.2.2.2 ⟨q, hq⟩)).symm.trans (h ▸ hlc0)⟩
        · exact ⟨d, hd, (T.valid.lab_eq_of_sameVertex (T.map.toMap.sameVertex_t2 d)).trans (h ▸ hlc0)⟩
        · obtain ⟨q, hq, rfl⟩ := List.mem_iff_getElem.mp hd
          have h1 : T.map.lab (T.map.t0 (T.map.t2 _)) = some v := h ▸ hlc0
          rw [T.valid.1.t0_t2] at h1
          exact ⟨_, List.getElem_mem _, (T.valid.lab_eq_of_sameVertex (hF.2.2.2 ⟨q, hq⟩)).symm.trans
            ((T.valid.lab_eq_of_sameVertex (T.map.toMap.sameVertex_t2 _)).trans h1)⟩
      · exact Or.inl (Or.inr ⟨idx, (T.posTrace_sameFaceSide_iff _ _ _).mp hd, hv'⟩)
      · exact Or.inr ⟨z, hlz, (T.posTrace_sameFaceSide_iff _ _ _).mp hd⟩
    have hport_in_Ig : ∀ v, (v ∈ [rc.emb.vEmb rect.xR] ++ rect.inR.map rc.emb.vEmb ++ [rc.emb.vEmb rect.yR] ++ prep.inG1.reverse ∨
        v ∈ [rc.emb.vEmb rect.y1] ++ rect.inL.map rc.emb.vEmb ++ [rc.emb.vEmb rect.x1] ++ prep.inG2.reverse) →
        v ∈ (T.innerSubgraph arcChoice rc.Γ_g).verts := by
      intro v hv
      have hst_in : ∀ k : Fin (8 * n), ∀ u ∈ (st.rails k).verts, rc.emb.vEmb u ∈ (T.innerSubgraph arcChoice rc.Γ_g).verts :=
        fun k u hu => (rc.emb.hv_img _).mpr ⟨u, (ext.hst_paths k).2.2.2.1 u hu, rfl⟩
      have hmem_first : ∀ k : Fin (8 * n), (st.rails k).first ∈ (st.rails k).verts := fun k => by
        have hp := List.length_pos_of_ne_nil (ext.hst_paths k).1
        unfold Path.first; rw [List.headD_eq_head?, List.head?_eq_getElem?, List.getElem?_eq_getElem hp]; exact List.getElem_mem hp
      have hmem_last : ∀ k : Fin (8 * n), (st.rails k).last ∈ (st.rails k).verts := fun k => by
        have hp := List.length_pos_of_ne_nil (ext.hst_paths k).1
        unfold Path.last; rw [List.getLastD_eq_getLast?, List.getLast?_eq_getElem?, List.getElem?_eq_getElem (Nat.sub_lt hp Nat.zero_lt_one)]; exact List.getElem_mem _
      have hΩ_in : ∀ w ∈ rc.Ω_g, w ∈ (T.innerSubgraph arcChoice rc.Γ_g).verts := fun w hw =>
        Or.inl (Or.inl ((rc.hΩ_track w).mp hw))
      simp only [List.mem_append, List.mem_singleton, List.mem_map, List.mem_reverse] at hv
      rcases hv with (((rfl | ⟨u, hu, rfl⟩) | rfl) | hg1) | (((rfl | ⟨u, hu, rfl⟩) | rfl) | hg2)
      · exact hst_in ⟨8 * n - 2, by omega⟩ _ (rect.hxR ▸ hmem_first _)
      · exact hst_in ⟨8 * n - 2, by omega⟩ u (List.mem_of_mem_tail ((List.dropLast_sublist _).subset (rect.hR_sub u hu)))
      · exact hst_in ⟨8 * n - 2, by omega⟩ _ (rect.hyR ▸ hmem_last _)
      · exact hΩ_in v (List.mem_rotate.mp (by rw [prep.hrot]; simp [hg1]))
      · exact hst_in ⟨1, by omega⟩ _ (rect.hy1 ▸ hmem_last _)
      · exact hst_in ⟨1, by omega⟩ u (List.mem_of_mem_tail ((List.dropLast_sublist _).subset (rect.hL_sub u hu)))
      · exact hst_in ⟨1, by omega⟩ _ (rect.hx1 ▸ hmem_first _)
      · exact hΩ_in v (List.mem_rotate.mp (by rw [prep.hrot]; simp [hg2]))
    have hport_miss_rail : ∀ (k : Fin (8 * n)), 2 ≤ k.1 → k.1 ≤ 8 * n - 3 →
        ∀ v, (v ∈ [rc.emb.vEmb rect.xR] ++ rect.inR.map rc.emb.vEmb ++ [rc.emb.vEmb rect.yR] ++ prep.inG1.reverse ∨
          v ∈ [rc.emb.vEmb rect.y1] ++ rect.inL.map rc.emb.vEmb ++ [rc.emb.vEmb rect.x1] ++ prep.inG2.reverse) →
        v ∉ (P_paths (sel k)).verts := by
      intro k hk1 hk2 v hv hvp
      have hpush_sub : ∀ (q : Fin (8 * n)) (u : ℕ), u ∈ (st.rails q).verts → rc.emb.vEmb u ∈ (P_paths (sel q)).verts := fun q u hu => by
        apply (prep.hfull_verts q _).mp
        simp only [Path.append, Path.reverse, List.mem_append]
        by_cases huf : u = (st.rails q).first
        · left; left
          have hfx := (ext.hst_orig q).2.1 ▸ (ext.hcrop_P (sel q)).2.2.2.2.2.1
          rw [huf, hfx]
          exact (Path.mem_subpath_verts_iff (Nat.zero_le _) (Nat.lt_of_succ_lt (hbx q)) _).mpr ⟨bx q, Nat.zero_le _, le_refl _, Nat.lt_of_succ_lt (hbx q), rfl⟩
        · left; right
          have hpos := List.length_pos_of_ne_nil (ext.hst_paths q).1
          obtain ⟨idx, hidx, rfl⟩ := List.mem_iff_getElem.mp hu
          have hidx_pos : 0 < idx := by
            by_contra h0; have he0 : idx = 0 := by omega
            apply huf; unfold Path.first; rw [List.headD_eq_head?, List.head?_eq_getElem?, List.getElem?_eq_getElem hpos]; simp [he0, st]
          have htail : (rc.emb.pushPath (st.rails q)).verts.tail[idx - 1]'(by simp [SocietyEmbed.pushPath]; omega) = rc.emb.vEmb ((st.rails q).verts[idx]'hidx) := by
            rw [List.getElem_tail]; simp only [SocietyEmbed.pushPath, List.getElem_map]; congr 2; omega
          exact htail ▸ List.getElem_mem _
      have hmem_first : ∀ q : Fin (8 * n), (st.rails q).first ∈ (st.rails q).verts := fun q => by
        have hp := List.length_pos_of_ne_nil (ext.hst_paths q).1
        unfold Path.first; rw [List.headD_eq_head?, List.head?_eq_getElem?, List.getElem?_eq_getElem hp]; exact List.getElem_mem hp
      have hmem_last : ∀ q : Fin (8 * n), (st.rails q).last ∈ (st.rails q).verts := fun q => by
        have hp := List.length_pos_of_ne_nil (ext.hst_paths q).1
        unfold Path.last; rw [List.getLastD_eq_getLast?, List.getLast?_eq_getElem?, List.getElem?_eq_getElem (Nat.sub_lt hp Nat.zero_lt_one)]; exact List.getElem_mem _
      have hne_R : sel k ≠ sel ⟨8 * n - 2, by omega⟩ := fun h => by
        have := congrArg Fin.val (ext.hsel_mono.injective h); dsimp at this; omega
      have hne_1 : sel k ≠ sel ⟨1, by omega⟩ := fun h => by
        have := congrArg Fin.val (ext.hsel_mono.injective h); dsimp at this; omega
      have hnot_inXY_of_inG : ∀ w, (w ∈ prep.inG1 ∨ w ∈ prep.inG2) →
          w ∉ rect.inX.map rc.emb.vEmb ∧ w ∉ rect.inY.map rc.emb.vEmb := by
        intro w hwg
        have hnd := hΩ_nd_rot
        simp only [List.nodup_append, List.mem_append, List.mem_singleton] at hnd
        rcases hwg with hg1 | hg2
        · refine ⟨fun hx => hnd.1.1.1.1.2.2 w (Or.inl (Or.inr hx)) w hg1 rfl,
                  fun hy => hnd.1.1.2.2 w (Or.inl (Or.inr hg1)) w hy rfl⟩
        · refine ⟨fun hx => hnd.2.2 w (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hx)))))) w hg2 rfl,
                  fun hy => hnd.2.2 w (Or.inl (Or.inr hy)) w hg2 rfl⟩
      have hfull_Ω_inXY : ∀ w ∈ (P_paths (sel k)).verts, w ∈ rc.Ω_g →
          w ∈ rect.inX.map rc.emb.vEmb ∨ w ∈ rect.inY.map rc.emb.vEmb := by
        intro w hwp hwΩ
        have hf := (prep.hfull_verts k w).mpr hwp
        simp only [Path.append, Path.reverse, List.mem_append] at hf
        rcases hf with (h1 | h2) | h3
        · exact Or.inl (prep.hbx_Ω_inX k hk1 hk2 w h1 hwΩ)
        · obtain ⟨u, hu, rfl⟩ := List.mem_map.mp (List.mem_of_mem_tail h2)
          have hu_s : u ∈ rc.S_g.sites := by
            have hm : rc.emb.vEmb u ∈ rc.S_g.sites.map rc.emb.vEmb := rc.emb.hsites.symm ▸ hwΩ
            obtain ⟨u', hu', heq⟩ := List.mem_map.mp hm
            exact (rc.emb.hv_inj (rc.hS_g.2.2 u' hu') ((ext.hst_paths k).2.2.2.1 u hu) heq) ▸ hu'
          by_cases huf : u = (st.rails k).first
          · left; rw [huf, (ext.hst_orig k).2.1, (ext.hcrop_P (sel k)).2.2.2.2.2.1]
            exact prep.hbx_Ω_inX k hk1 hk2 _ ((Path.mem_subpath_verts_iff (Nat.zero_le _) (Nat.lt_of_succ_lt (hbx k)) _).mpr ⟨bx k, Nat.zero_le _, le_refl _, Nat.lt_of_succ_lt (hbx k), rfl⟩) (ext.hbX0_Ω (sel k))
          · by_cases hul : u = (st.rails k).last
            · right; rw [hul, (ext.hst_orig k).2.2, (ext.hcrop_P (sel k)).2.2.2.2.2.2.1]
              exact prep.hby_Ω_inY k hk1 hk2 _ ((Path.mem_subpath_verts_iff (Nat.zero_le _) (Nat.lt_of_succ_lt (hby k)) _).mpr ⟨by_ k, Nat.zero_le _, le_refl _, Nat.lt_of_succ_lt (hby k), rfl⟩) (ext.hbY0_Ω (sel k))
            · exact (ext.hst_proper k u ((Path.mem_inner_iff (ext.hst_paths k).2.1 (ext.hst_paths k).1 u).mpr ⟨hu, huf, hul⟩) hu_s).elim
        · exact Or.inr (prep.hby_Ω_inY k hk1 hk2 w (List.mem_reverse.mp (List.mem_of_mem_tail h3)) hwΩ)
      simp only [List.mem_append, List.mem_singleton, List.mem_map, List.mem_reverse] at hv
      rcases hv with (((rfl | ⟨u, hu, rfl⟩) | rfl) | hg1) | (((rfl | ⟨u, hu, rfl⟩) | rfl) | hg2)
      · exact Set.disjoint_left.mp (hP_disj _ _ hne_R) hvp (hpush_sub ⟨8 * n - 2, by omega⟩ _ (rect.hxR ▸ hmem_first _))
      · exact Set.disjoint_left.mp (hP_disj _ _ hne_R) hvp (hpush_sub ⟨8 * n - 2, by omega⟩ u (List.mem_of_mem_tail ((List.dropLast_sublist _).subset (rect.hR_sub u hu))))
      · exact Set.disjoint_left.mp (hP_disj _ _ hne_R) hvp (hpush_sub ⟨8 * n - 2, by omega⟩ _ (rect.hyR ▸ hmem_last _))
      · have hxy := hfull_Ω_inXY v hvp (List.mem_rotate.mp (by rw [prep.hrot]; simp [hg1]))
        have hnot := hnot_inXY_of_inG v (Or.inl hg1)
        exact hxy.elim hnot.1 hnot.2
      · exact Set.disjoint_left.mp (hP_disj _ _ hne_1) hvp (hpush_sub ⟨1, by omega⟩ _ (rect.hy1 ▸ hmem_last _))
      · exact Set.disjoint_left.mp (hP_disj _ _ hne_1) hvp (hpush_sub ⟨1, by omega⟩ u (List.mem_of_mem_tail ((List.dropLast_sublist _).subset (rect.hL_sub u hu))))
      · exact Set.disjoint_left.mp (hP_disj _ _ hne_1) hvp (hpush_sub ⟨1, by omega⟩ _ (rect.hx1 ▸ hmem_first _))
      · have hxy := hfull_Ω_inXY v hvp (List.mem_rotate.mp (by rw [prep.hrot]; simp [hg2]))
        have hnot := hnot_inXY_of_inG v (Or.inr hg2)
        exact hxy.elim hnot.1 hnot.2
    intro i
    let r_i : Fin s := ⟨g.1 + 1 + i.1, planarMergeRingLt i.2 (bandStep_g_room hn hc_room)⟩
    have hdisj_Ci : Disjoint (T.closedInnerSubgraph arcChoice (T.fullTrace hR (hN.grounded g) (hN.avoids_center g)) (C g)).verts
        ((T.outerSubgraph arcChoice (T.fullTrace hR (hN.grounded r_i) (hN.avoids_center r_i))).union (C r_i).toSubgraph).verts :=
      (T.lemma_10_3_part1 hR hCyl arcChoice hN (show g < r_i from Nat.lt_of_succ_le (Nat.le_add_right _ _))).1
    have hmiss : ∀ v, (v ∈ [rc.emb.vEmb rect.xR] ++ rect.inR.map rc.emb.vEmb ++ [rc.emb.vEmb rect.yR] ++ prep.inG1.reverse ∨
        v ∈ [rc.emb.vEmb rect.y1] ++ rect.inL.map rc.emb.vEmb ++ [rc.emb.vEmb rect.x1] ++ prep.inG2.reverse) →
        v ∉ (cyc.D1 i).verts ∧ v ∉ (cyc.D2 i).verts := fun v hv => by
      have hv_Ig := hpos_in_full v (hport_in_Ig v hv)
      refine ⟨fun hv1 => ?_, fun hv2 => ?_⟩
      · rcases (cyc.hD_parts i).1 v hv1 with hCi | hP1
        · exact Set.disjoint_left.mp hdisj_Ci (Or.inl hv_Ig) (Or.inr hCi)
        · exact hport_miss_rail ⟨8 * n - 3 - i.1, by omega⟩ (by dsimp; have := i.2; omega) (by dsimp; omega) v hv
            ((prep.hfull_verts ⟨8 * n - 3 - i.1, by omega⟩ v).mp hP1)
      · rcases (cyc.hD_parts i).2 v hv2 with hCi | hP2
        · exact Set.disjoint_left.mp hdisj_Ci (Or.inl hv_Ig) (Or.inr hCi)
        · exact hport_miss_rail ⟨2 + i.1, by omega⟩ (by dsimp; omega) (by dsimp; have := i.2; omega) v hv
            ((prep.hfull_verts ⟨2 + i.1, by omega⟩ v).mp hP2)
    exact ⟨fun v hv => hmiss v (Or.inl hv), fun v hv => hmiss v (Or.inr hv)⟩
  refine ⟨out, ⟨{
    hM_out_node_iff := hM_out_node_iff
    hring_enclose := hring_enclose
    hD_miss_next := cyc.hD_miss_next
    hports_off_all := hports_off_all
    hgap_order := fun i =>
      ⟨fun w hw => by
        have hsub := (cyc.hPout1 i).2.2.2.2.2.2.2.2.1 w hw
        rcases path_in_cycle_cyclicSublist (cyc.hPout1 i).1 (cyc.hD_cyc i).1 (cyc.hPout1 i).2.1
            (fun e he => ((cyc.hPout1 i).2.2.2.2.2.2.1 e).mpr (Or.inl he)) with ⟨r, hr⟩ | ⟨r, hr⟩
        · exact Or.inl ⟨r, hsub.trans hr⟩
        · exact Or.inr ⟨r, hsub.trans hr⟩,
       fun w hw => by
        have hsub := (cyc.hPout2 i).2.2.2.2.2.2.2.2.1 w hw
        rcases path_in_cycle_cyclicSublist (cyc.hPout2 i).1 (cyc.hD_cyc i).2 (cyc.hPout2 i).2.1
            (fun e he => ((cyc.hPout2 i).2.2.2.2.2.2.1 e).mpr (Or.inl he)) with ⟨r, hr⟩ | ⟨r, hr⟩
        · exact Or.inr (cyclicSublist_reverse_iff.mp ⟨r, hsub.trans hr⟩)
        · exact Or.inl (by
            have h1 := cyclicSublist_reverse_iff.mp ⟨r, hsub.trans hr⟩
            rwa [List.reverse_reverse] at h1)⟩
    hmid_bx_E := fun m => prep.hbx_E ⟨3 * n + 4 + m.1, by have := m.2; omega⟩ (by dsimp; omega) (by dsimp; have := m.2; omega)
    hmid_by_E := fun m => prep.hby_E ⟨3 * n + 4 + m.1, by have := m.2; omega⟩ (by dsimp; omega) (by dsimp; have := m.2; omega)
    hmid_bx_Ω := fun m => prep.hbx_Ω_inX ⟨3 * n + 4 + m.1, by have := m.2; omega⟩ (by dsimp; omega) (by dsimp; have := m.2; omega)
    hmid_by_Ω := fun m => prep.hby_Ω_inY ⟨3 * n + 4 + m.1, by have := m.2; omega⟩ (by dsimp; omega) (by dsimp; have := m.2; omega)
    hmid_st_props := fun m =>
      ⟨ext.hst_paths _, ext.hst_proper _,
       by rw [(ext.hst_orig _).2.1]; exact (ext.hcrop_P (sel _)).2.2.2.2.2.1,
       by rw [(ext.hst_orig _).2.2]; exact (ext.hcrop_P (sel _)).2.2.2.2.2.2.1,
       ext.hst_disj _ ⟨1, by omega⟩ (fun h => by have := Fin.mk.inj h; omega),
       ext.hst_disj _ ⟨8 * n - 2, by omega⟩ (fun h => by have := Fin.mk.inj h; have := m.2; omega)⟩
    bR := ext.bR, hbR := ext.hbR, hbR_Ω := ext.hbR_Ω, hbR_Cg := ext.hbR_Cg
    gA := ext.gA, gB := ext.gB, gSub := ext.gSub
    hgLen := ext.hgLen, hgPref := ext.hgPref, hgSuff := ext.hgSuff
    hgSub_p := ext.hgSub_p, hgSub_push := ext.hgSub_push }⟩,
    rfl, rfl, rfl, HEq.rfl, HEq.rfl, hrbm_cells,
    skel, h1_cl, hB_cl, hL1_eq, hSb1, hP1_cl, h2_cl, hL2_eq, hS2, hrbm_Mref⟩

/-- Extended unconditional planar band step (`AA^R`, Lemma 10.7): builds `PlanarBandStepOutput`
together with `PlanarBandStepExtra` (outer-cycle enclosure, `R.map.IsNode` equivalence on `O(Γ_g)`,
next-cycle disjointness, cyclic gap order, middle-path bounds, and guard decompositions). -/
theorem runPlanarBandStep_full {S : Society} {R : Rendition} (T : TracedMap S R)
    (hS : S.IsValid) (hR : R.IsRendition S) (hCyl : R.IsCylindrical)
    (arcChoice : Fin R.cells.length → Bool)
    {s p n c : ℕ} (hp : 5 ≤ p) (hn : 10 ≤ n) (hs : 0 < s)
    {C : Fin s → Cycle} (hN : T.IsNest hR C)
    (hc_room : c + wallBandStepD p * n < s)
    (hnoKp : ¬ (completeGraph p).HasMinor S.graph)
    {mP g1 g2 : ℕ} (hmP : wallBandStepD p * n ≤ mP)
    (P_paths : Fin mP → Path) (radX₀ radY₀ : Fin mP → Path)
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
      let all : List Path := List.ofFn radX₀ ++ List.ofFn radG1 ++ (List.ofFn radY₀).reverse ++ List.ofFn radG2
      ∀ a b : Fin all.length, a ≠ b → Disjoint {v | v ∈ all[a].verts} {v | v ∈ all[b].verts})
    (hAll_cyc :
      let all : List Path := List.ofFn radX₀ ++ List.ofFn radG1 ++ (List.ofFn radY₀).reverse ++ List.ofFn radG2
      CyclicSublist (all.map Path.first) S.sites)
    {kR : ℕ} (L_crop : List Path) (R_crop : Fin kR → Path)
    (hL_path : ∀ q ∈ L_crop, q.IsPathIn S.graph {v | v < S.graph.n} {e | e < S.graph.m})
    (hL_disj : ∀ i j : Fin L_crop.length, i ≠ j → Disjoint {v | v ∈ L_crop[i].verts} {v | v ∈ L_crop[j].verts})
    (hR_orth : ∀ r : Fin kR, T.IsOrthogonal arcChoice hs
      (fun m => T.fullTrace hR (hN.grounded m) (hN.avoids_center m)) C (R_crop r))
    (hR_disj : ∀ r₁ r₂ : Fin kR, r₁ ≠ r₂ → Disjoint {v | v ∈ (R_crop r₁).verts} {v | v ∈ (R_crop r₂).verts})
    (hcot : IsCoterminal L_crop (List.ofFn R_crop)
      (T.outerSubgraph arcChoice
        (T.fullTrace hR (hN.grounded ⟨c, bandStep_c_lt hn hc_room⟩) (hN.avoids_center ⟨c, bandStep_c_lt hn hc_room⟩))))
    (hP_in_crop : ∀ i : Fin mP, P_paths i ∈ L_crop ∧
      ∃ a b : Fin kR, a ≠ b ∧ R_crop a = radX₀ i ∧ R_crop b = radY₀ i ∧
        (P_paths i).first = (radX₀ i).first ∧ (P_paths i).last = (radY₀ i).first)
    (hP_disj : ∀ i j : Fin mP, i ≠ j → Disjoint {v | v ∈ (P_paths i).verts} {v | v ∈ (P_paths j).verts})
    (guards : List Path)
    (hguards_disj : ∀ i j : Fin guards.length, i ≠ j → ∀ v ∈ guards[i].verts, v ∉ guards[j].verts)
    (hguards_miss_P : ∀ q ∈ guards, ∀ i : Fin mP, Disjoint {v | v ∈ q.verts} {v | v ∈ (P_paths i).verts})
    (hguards_in_crop : ∀ q ∈ guards, q ∈ L_crop ∧
      ∃ a b : Fin kR, a ≠ b ∧ q.first = (R_crop a).first ∧ q.last = (R_crop b).first ∧
        (∀ i : Fin mP, Disjoint {v | v ∈ (R_crop a).verts} {v | v ∈ (radX₀ i).verts} ∧
          Disjoint {v | v ∈ (R_crop a).verts} {v | v ∈ (radY₀ i).verts}) ∧
        (∀ i : Fin mP, Disjoint {v | v ∈ (R_crop b).verts} {v | v ∈ (radX₀ i).verts} ∧
          Disjoint {v | v ∈ (R_crop b).verts} {v | v ∈ (radY₀ i).verts}) ∧
        (∀ hm0 : 0 < mP,
          (CyclicSublist [(radX₀ ⟨0, hm0⟩).first, (radX₀ ⟨mP - 1, by omega⟩).first, (R_crop a).first,
            (radY₀ ⟨mP - 1, by omega⟩).first, (radY₀ ⟨0, hm0⟩).first] S.sites ∨
          CyclicSublist [(radX₀ ⟨0, hm0⟩).first, (radX₀ ⟨mP - 1, by omega⟩).first,
            (radY₀ ⟨mP - 1, by omega⟩).first, (radY₀ ⟨0, hm0⟩).first, (R_crop a).first] S.sites) ∧
          (CyclicSublist [(radX₀ ⟨0, hm0⟩).first, (radX₀ ⟨mP - 1, by omega⟩).first, (R_crop b).first,
            (radY₀ ⟨mP - 1, by omega⟩).first, (radY₀ ⟨0, hm0⟩).first] S.sites ∨
          CyclicSublist [(radX₀ ⟨0, hm0⟩).first, (radX₀ ⟨mP - 1, by omega⟩).first,
            (radY₀ ⟨mP - 1, by omega⟩).first, (radY₀ ⟨0, hm0⟩).first, (R_crop b).first] S.sites))) :
    ∃ out : PlanarBandStepOutput T hR arcChoice hn hs hN hc_room P_paths radX₀ radY₀ radG1 radG2 guards,
      Nonempty (PlanarBandStepExtra T hR arcChoice hn hs hN hc_room P_paths radX₀ radY₀ radG1 radG2 R_crop guards out) := by
  obtain ⟨ext, hM_out_node_iff, hrings⟩ := runPlanarStripExtract_full T hS hR hCyl arcChoice hp hn hs hN hc_room hnoKp hmP
    P_paths radX₀ radY₀ radG1 radG2 hRadX₀_orth hRadY₀_orth hG1_orth hG2_orth hAll_disj hAll_cyc
    L_crop R_crop hL_path hL_disj hR_orth hR_disj hcot hP_in_crop hP_disj
    guards hguards_disj hguards_miss_P hguards_in_crop
  obtain ⟨rect⟩ := cutDrawnStripToRect ext.rc.hS_g (bandStep_8n_ge4 hn) ext.st ext.hst_paths ext.hst_proper ext.hst_disj
  let BM_out : BaseMap := { toNodeMap := ext.rc.M_out, real := fun _ => false }
  have hBM_out : BM_out.IsValid :=
    ⟨ext.rc.hM_out_valid, fun _ => ⟨rfl, rfl⟩, fun _ h => by simp [BM_out] at h, fun _ _ h => by simp [BM_out] at h⟩
  obtain ⟨ms_out_sfs⟩ := exists_refine_ordinaryCells_sfs hBM_out ext.rc.outerCells
    (fun c hc => let ⟨hnd, _, _, hf, happ, _, _⟩ := ext.rc.houterCells_props c hc; ⟨hnd, ext.rc.houterCells_ord c hc, hf, happ⟩)
    ext.rc.houterCells_disj
  obtain ⟨hMr_val, _, _, _, _, _, _, _, _, hcsr_props, hcsr_disj, _, _, _, _, _⟩ := rectMapLift_props ext.rc rect
  let BM_r : BaseMap := { toNodeMap := rectMapLift ext.rc rect, real := fun _ => false }
  have hBM_r : BM_r.IsValid :=
    ⟨hMr_val, fun _ => ⟨rfl, rfl⟩, fun _ h => by simp [BM_r] at h, fun _ _ h => by simp [BM_r] at h⟩
  obtain ⟨ms_r⟩ := exists_refine_ordinaryCells hBM_r (liftRectCells ext.rc rect)
    (fun c hc => let ⟨hnd, hle, _, _, hf, happ, _⟩ := hcsr_props c hc; ⟨hnd, hle, hf, happ⟩) hcsr_disj
  obtain ⟨out, hextra, _⟩ := runPlanarBandStep_of_choices T hS hR hCyl arcChoice hn hs hN hc_room
    P_paths radX₀ radY₀ radG1 radG2 hRadX₀_orth hRadY₀_orth hG1_orth hG2_orth hAll_disj hAll_cyc
    L_crop R_crop hL_path hR_orth hP_in_crop hP_disj guards hguards_miss_P (fun q hq => (hguards_in_crop q hq).1)
    ext hM_out_node_iff hrings rect ms_out_sfs ms_r
  exact ⟨out, hextra⟩

end

end MinorDecomp
