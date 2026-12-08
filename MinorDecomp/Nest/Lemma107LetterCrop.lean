module

public import MinorDecomp.Nest.Lemma107LetterStrip
public import MinorDecomp.Nest.Lemma107PlanarCrop
public import MinorDecomp.Nest.Lemma107LetterCropAt
import all MinorDecomp.Nest.Lemma107PlanarCrop
import Mathlib.Data.List.GetD
import Mathlib.Data.List.OfFn
import Mathlib.Data.List.Rotate
import MinorDecomp.Wram.FastArithHook

/-!
# The restriction of a crosscap family (`AA`, Lemma 10.7)

Lemma 10.7 (`lem:band-step`) of M. Hajiaghayi and M. JafariRaviz, *Graph Minor
Decomposition in Almost-Linear Time* (version of November 27, 2026) restricts the cylinder at the
cycle `C_g`, `g = c + L + 1`, and runs Lemma 10.6 on the restriction of each family. For a crosscap
family the ends on the two boundaries come in the same order: path `i` joins the `X` radial path `i`
to the `Y` radial path `i`, and around the society the radial paths read `X`, the first gap, `Y`,
the second gap, each in index order.

`runLetterCrossExtract` is `runPlanarStripExtract_full` (`Lemma107PlanarCrop`) for this
order. It
restricts the radial paths and paths with the planar tools, orders the contacts with
`planar_build_XY_segs` (fed the `Y` radial paths in reverse), and calls `letter_crosscap_strip`.
There are no guards.

The program of Lemma 10.7 makes the restricted graph and the strip itself, so the proof is split at
these choices:
* `letterCrossCrop_of_rc`: the facts of the restricted graph (`LetterCrossCrop`) for a given cycle
  restriction `rc` and given restriction points, the last places of the radial paths on `Ω_g`;
* `LetterCrossExtract.ofStrip`: the restricted graph with a given strip of Lemma 10.6
  (`LetterCrossStripPost`), whose objects are exactly the ones given;
* `runLetterCrossExtract`: the same extract, with the choices made by existence proofs.
-/

namespace MinorDecomp

public section

/-- Reading a list built from `f ∘ Fin.rev` backwards gives the list built from `f`. -/
theorem letter_ofFn_rev_reverse {α : Type*} {m : ℕ} (f : Fin m → α) :
    (List.ofFn fun i => f (Fin.rev i)).reverse = List.ofFn f := by
  apply List.ext_getElem (by simp)
  intro k h1 h2
  simp only [List.getElem_reverse, List.getElem_ofFn, List.length_ofFn]
  congr 1
  ext
  simp only [Fin.val_rev]
  simp only [List.length_ofFn] at h2
  omega

/-- The restriction of a crosscap family at `C_g` and its strip (`AA`, Lemma 10.7). -/
structure LetterCrossExtract {S : Society} {R : Rendition} (T : TracedMap S R)
    (hR : R.IsRendition S) (arcChoice : Fin R.cells.length → Bool)
    {s p n c : ℕ} (hn : 10 ≤ n) (hs : 0 < s) {C : Fin s → Cycle} (hN : T.IsNest hR C)
    (hc_room : c + wallBandStepD p * n < s)
    {mP g1 g2 : ℕ} (P_paths : Fin mP → Path) (radX₀ radY₀ : Fin mP → Path)
    (radG1 : Fin g1 → Path) (radG2 : Fin g2 → Path) where
  rc : RingCropData T hR arcChoice hN ⟨c + Wall.lemma106L p + 1, bandStep_g_lt hn hc_room⟩
  /-- On the outer graph, the nodes of the outer annulus are the nodes of `R`
  (`cropAtRing_exists_full`). -/
  hM_out_node : ∀ v ∈ (T.outerSubgraph arcChoice rc.Γ_g).verts, rc.M_out.IsNode v ↔ R.map.IsNode v
  /-- For every later cycle `C_r`, a list of flags of the outer annulus splits it into the side of
  the hole and the outer side. The labels and the cells on the side of the hole are in the inner
  graph of `C_r`, and the labels on the outer side are in its outer graph
  (`cropAtRing_exists_full`). -/
  hrings : RingCropOuterRings T hR arcChoice hN
    ⟨c + Wall.lemma106L p + 1, bandStep_g_lt hn hc_room⟩ rc
  bX0 : Fin mP → ℕ
  bY0 : Fin mP → ℕ
  hbX0 : ∀ i, bX0 i + 1 < (radX₀ i).verts.length
  hbY0 : ∀ i, bY0 i + 1 < (radY₀ i).verts.length
  hbX0_Ω : ∀ i, (radX₀ i).verts[bX0 i]'(Nat.lt_of_succ_lt (hbX0 i)) ∈ rc.Ω_g
  hbY0_Ω : ∀ i, (radY₀ i).verts[bY0 i]'(Nat.lt_of_succ_lt (hbY0 i)) ∈ rc.Ω_g
  hbX0_Cg : ∀ i, (radX₀ i).verts[bX0 i]'(Nat.lt_of_succ_lt (hbX0 i)) ∈ (C ⟨c + Wall.lemma106L p + 1,
      bandStep_g_lt hn hc_room⟩).verts
  hbY0_Cg : ∀ i, (radY₀ i).verts[bY0 i]'(Nat.lt_of_succ_lt (hbY0 i)) ∈ (C ⟨c + Wall.lemma106L p + 1,
      bandStep_g_lt hn hc_room⟩).verts
  hcrop_P : ∀ i : Fin mP,
    bX0 i + bY0 i + 1 < (P_paths i).verts.length ∧
    (∀ m (hm : m ≤ bX0 i), ∃ hqm : m < (P_paths i).verts.length, (P_paths i).verts[m]'hqm = (radX₀
        i).verts[m]'(by have := hbX0 i; omega)) ∧
    (∀ m (hm : m ≤ bY0 i), ∃ hqm : m < (P_paths i).verts.length,
      (P_paths i).verts[(P_paths i).verts.length - 1 - m]'(by omega) = (radY₀ i).verts[m]'(by
          have := hbY0 i; omega)) ∧
    (let Q_mid := (P_paths i).subpath (bX0 i) ((P_paths i).verts.length - 1 - bY0 i)
     let Q_sub := pullPath rc.vInv rc.eInv Q_mid
     Q_sub.IsPathIn rc.S_g.graph {v | v < rc.S_g.graph.n} {e | e < rc.S_g.graph.m} ∧
     (∀ v ∈ Q_sub.inner, v ∉ rc.S_g.sites) ∧
     rc.emb.vEmb Q_sub.first = (radX₀ i).verts[bX0 i]'(Nat.lt_of_succ_lt (hbX0 i)) ∧
     rc.emb.vEmb Q_sub.last = (radY₀ i).verts[bY0 i]'(Nat.lt_of_succ_lt (hbY0 i)) ∧
     rc.emb.pushPath Q_sub = Q_mid)
  rot_g : ℕ
  lo_g : Fin (mP + g1 + mP + g2) → ℕ
  hi_g : Fin (mP + g1 + mP + g2) → ℕ
  hhi_g : ∀ t₁ t₂ : Fin (mP + g1 + mP + g2), t₁ < t₂ → hi_g t₁ < lo_g t₂
  hcont_g :
    let all : List Path := List.ofFn radX₀ ++ List.ofFn radG1 ++ List.ofFn radY₀ ++ List.ofFn radG2
    let Cori_g := T.orientedVerts hR (hN.grounded ⟨c + Wall.lemma106L p + 1, bandStep_g_lt hn
        hc_room⟩)
      (hN.avoids_center ⟨c + Wall.lemma106L p + 1, bandStep_g_lt hn hc_room⟩)
    ∀ (t : Fin (mP + g1 + mP + g2)) (v : ℕ),
      (v ∈ (all[t.1]'(by
          simp [all]; omega)).verts ∧ v ∈ (C ⟨c + Wall.lemma106L p + 1,
          bandStep_g_lt hn hc_room⟩).verts) ↔
      ∃ q, lo_g t ≤ q ∧ q ≤ hi_g t ∧ ∃ hq : q < (Cori_g.rotate rot_g).length, (Cori_g.rotate
          rot_g)[q]'hq = v
  x0_v : ℕ
  hmP_pos : 0 < mP
  hx0_v : x0_v = (radX₀ ⟨0, hmP_pos⟩).verts[bX0 ⟨0, hmP_pos⟩]'(Nat.lt_of_succ_lt (hbX0 ⟨0,
      hmP_pos⟩))
  X_g : List ℕ
  Y_g : List ℕ
  hXg_eq : X_g = (rc.Ω_g.rotate (rc.Ω_g.idxOf x0_v)).take
    ((rc.Ω_g.rotate (rc.Ω_g.idxOf x0_v)).idxOf ((radX₀ ⟨mP - 1, by
        omega⟩).verts[bX0 ⟨mP - 1, by omega⟩]'(Nat.lt_of_succ_lt (hbX0 ⟨mP - 1, by omega⟩))) + 1)
  hYg_eq : Y_g = ((rc.Ω_g.rotate (rc.Ω_g.idxOf x0_v)).drop
    ((rc.Ω_g.rotate (rc.Ω_g.idxOf x0_v)).idxOf ((radY₀ ⟨0, hmP_pos⟩).verts[bY0 ⟨0,
        hmP_pos⟩]'(Nat.lt_of_succ_lt (hbY0 ⟨0, hmP_pos⟩))))).take
    ((rc.Ω_g.rotate (rc.Ω_g.idxOf x0_v)).idxOf ((radY₀ ⟨mP - 1, by
        omega⟩).verts[bY0 ⟨mP - 1, by omega⟩]'(Nat.lt_of_succ_lt (hbY0 ⟨mP - 1, by omega⟩))) -
     (rc.Ω_g.rotate (rc.Ω_g.idxOf x0_v)).idxOf ((radY₀ ⟨0, hmP_pos⟩).verts[bY0 ⟨0,
         hmP_pos⟩]'(Nat.lt_of_succ_lt (hbY0 ⟨0, hmP_pos⟩))) + 1)
  hidx_xy :
    let L_Ω := rc.Ω_g.rotate (rc.Ω_g.idxOf x0_v)
    L_Ω.idxOf ((radX₀ ⟨mP - 1, by
        omega⟩).verts[bX0 ⟨mP - 1, by omega⟩]'(Nat.lt_of_succ_lt (hbX0 ⟨mP - 1, by omega⟩))) <
      L_Ω.idxOf ((radY₀ ⟨0, hmP_pos⟩).verts[bY0 ⟨0, hmP_pos⟩]'(Nat.lt_of_succ_lt (hbY0 ⟨0,
          hmP_pos⟩))) ∧
    L_Ω.idxOf ((radY₀ ⟨0, hmP_pos⟩).verts[bY0 ⟨0, hmP_pos⟩]'(Nat.lt_of_succ_lt (hbY0 ⟨0,
        hmP_pos⟩))) <
      L_Ω.idxOf ((radY₀ ⟨mP - 1, by
          omega⟩).verts[bY0 ⟨mP - 1, by omega⟩]'(Nat.lt_of_succ_lt (hbY0 ⟨mP - 1, by omega⟩))) ∧
    L_Ω.idxOf ((radY₀ ⟨mP - 1, by
        omega⟩).verts[bY0 ⟨mP - 1, by omega⟩]'(Nat.lt_of_succ_lt (hbY0 ⟨mP - 1, by
        omega⟩))) < L_Ω.length
  hX_seg : Wall.IsSegmentList rc.S_g.sites (X_g.map rc.vInv)
  hY_seg : Wall.IsSegmentList rc.S_g.sites (Y_g.map rc.vInv)
  hXY_sub_LΩ : (X_g ++ Y_g).Sublist (rc.Ω_g.rotate (rc.Ω_g.idxOf x0_v))
  hxs0_sub : (List.ofFn fun i : Fin mP => (radX₀ i).verts[bX0 i]'(Nat.lt_of_succ_lt (hbX0
      i))).Sublist X_g
  hys0_sub : (List.ofFn fun i : Fin mP => (radY₀ i).verts[bY0 i]'(Nat.lt_of_succ_lt (hbY0
      i))).Sublist Y_g
  Z_g : Finset ℕ
  sel : Fin (8 * n) → Fin mP
  hsel_mono : StrictMono sel
  st : DrawnIsolatedStrip rc.S_g Z_g (8 * n) (bandStep_8n_ge2 hn)
  hZg_card : Z_g.card ≤ Wall.lemma106A p
  hZg_props : ∀ z ∈ Z_g, z < rc.S_g.graph.n ∧ z ∉ rc.S_g.sites ∧
    z ∉ (rc.C_sub ⟨c + 1 + (p + 17), by simp [Wall.lemma106L]; omega⟩).verts ∧
    z ∉ (rc.T_g.outerSubgraph rc.arcChoice_g
      (rc.T_g.fullTrace rc.hR_g
        (rc.hN_g.grounded ⟨c + 1 + (p + 17), by simp [Wall.lemma106L]; omega⟩)
        (rc.hN_g.avoids_center ⟨c + 1 + (p + 17), by simp [Wall.lemma106L]; omega⟩))).verts
  hst_paths : ∀ k : Fin (8 * n), (st.rails k).IsPathIn rc.S_g.graph {v | v < rc.S_g.graph.n} {e | e
      < rc.S_g.graph.m}
  hst_orig : ∀ k : Fin (8 * n),
    let Q_sub := pullPath rc.vInv rc.eInv ((P_paths (sel k)).subpath (bX0 (sel k)) ((P_paths (sel
        k)).verts.length - 1 - bY0 (sel k)))
    (st.rails k).verts = Q_sub.verts ∧ (st.rails k).first = Q_sub.first ∧ (st.rails k).last =
        Q_sub.last
  hst_disj : ∀ a b : Fin (8 * n), a ≠ b → Disjoint {u | u ∈ (st.rails a).verts} {u | u ∈ (st.rails
      b).verts}
  hst_proper : ∀ k : Fin (8 * n), ∀ v ∈ (st.rails k).inner, v ∉ rc.S_g.sites
  hX'_sub_X : st.X'.Sublist (X_g.map rc.vInv)
  hY'_sub_Y : st.Y'.Sublist (Y_g.map rc.vInv).reverse

/-- **The restriction of a crosscap family at a given cycle restriction** (`AA`, Lemma 10.7).
The restriction `rc` and the restriction points `bX0`, `bY0` of the radial paths are given. The
fields are those of `LetterCrossExtract` that do not involve the strip, and the hypotheses of Lemma
10.6 for one crosscap (`letter_crosscap_strip`) on the transaction `letterCropTx rc P_paths bX0 bY0`
of the cut paths:
* `hOT`: it is an orthogonal crosscap transaction of the restricted graph, with boundaries `X_g` and
  `Y_g`;
* `hP_last`, `hP_Xsub`: its paths end on `Y_g`, and they start on `X_g` in order. -/
structure LetterCrossCrop {S : Society} {R : Rendition} (T : TracedMap S R)
    (hR : R.IsRendition S) (arcChoice : Fin R.cells.length → Bool)
    {s p n c : ℕ} (hn : 10 ≤ n) (hs : 0 < s) {C : Fin s → Cycle} (hN : T.IsNest hR C)
    (hc_room : c + wallBandStepD p * n < s)
    {mP g1 g2 : ℕ} (P_paths : Fin mP → Path) (radX₀ radY₀ : Fin mP → Path)
    (radG1 : Fin g1 → Path) (radG2 : Fin g2 → Path)
    (rc : RingCropData T hR arcChoice hN ⟨c + Wall.lemma106L p + 1, bandStep_g_lt hn hc_room⟩)
    (bX0 bY0 : Fin mP → ℕ) where
  hbX0 : ∀ i, bX0 i + 1 < (radX₀ i).verts.length
  hbY0 : ∀ i, bY0 i + 1 < (radY₀ i).verts.length
  hbX0_Ω : ∀ i, (radX₀ i).verts[bX0 i]'(Nat.lt_of_succ_lt (hbX0 i)) ∈ rc.Ω_g
  hbY0_Ω : ∀ i, (radY₀ i).verts[bY0 i]'(Nat.lt_of_succ_lt (hbY0 i)) ∈ rc.Ω_g
  hbX0_Cg : ∀ i, (radX₀ i).verts[bX0 i]'(Nat.lt_of_succ_lt (hbX0 i)) ∈ (C ⟨c + Wall.lemma106L p + 1,
      bandStep_g_lt hn hc_room⟩).verts
  hbY0_Cg : ∀ i, (radY₀ i).verts[bY0 i]'(Nat.lt_of_succ_lt (hbY0 i)) ∈ (C ⟨c + Wall.lemma106L p + 1,
      bandStep_g_lt hn hc_room⟩).verts
  hcrop_P : ∀ i : Fin mP,
    bX0 i + bY0 i + 1 < (P_paths i).verts.length ∧
    (∀ m (hm : m ≤ bX0 i), ∃ hqm : m < (P_paths i).verts.length, (P_paths i).verts[m]'hqm = (radX₀
        i).verts[m]'(by have := hbX0 i; omega)) ∧
    (∀ m (hm : m ≤ bY0 i), ∃ hqm : m < (P_paths i).verts.length,
      (P_paths i).verts[(P_paths i).verts.length - 1 - m]'(by omega) = (radY₀ i).verts[m]'(by
          have := hbY0 i; omega)) ∧
    (let Q_mid := (P_paths i).subpath (bX0 i) ((P_paths i).verts.length - 1 - bY0 i)
     let Q_sub := pullPath rc.vInv rc.eInv Q_mid
     Q_sub.IsPathIn rc.S_g.graph {v | v < rc.S_g.graph.n} {e | e < rc.S_g.graph.m} ∧
     (∀ v ∈ Q_sub.inner, v ∉ rc.S_g.sites) ∧
     rc.emb.vEmb Q_sub.first = (radX₀ i).verts[bX0 i]'(Nat.lt_of_succ_lt (hbX0 i)) ∧
     rc.emb.vEmb Q_sub.last = (radY₀ i).verts[bY0 i]'(Nat.lt_of_succ_lt (hbY0 i)) ∧
     rc.emb.pushPath Q_sub = Q_mid)
  rot_g : ℕ
  lo_g : Fin (mP + g1 + mP + g2) → ℕ
  hi_g : Fin (mP + g1 + mP + g2) → ℕ
  hhi_g : ∀ t₁ t₂ : Fin (mP + g1 + mP + g2), t₁ < t₂ → hi_g t₁ < lo_g t₂
  hcont_g :
    let all : List Path := List.ofFn radX₀ ++ List.ofFn radG1 ++ List.ofFn radY₀ ++ List.ofFn radG2
    let Cori_g := T.orientedVerts hR (hN.grounded ⟨c + Wall.lemma106L p + 1, bandStep_g_lt hn
        hc_room⟩)
      (hN.avoids_center ⟨c + Wall.lemma106L p + 1, bandStep_g_lt hn hc_room⟩)
    ∀ (t : Fin (mP + g1 + mP + g2)) (v : ℕ),
      (v ∈ (all[t.1]'(by
          simp [all]; omega)).verts ∧ v ∈ (C ⟨c + Wall.lemma106L p + 1,
          bandStep_g_lt hn hc_room⟩).verts) ↔
      ∃ q, lo_g t ≤ q ∧ q ≤ hi_g t ∧ ∃ hq : q < (Cori_g.rotate rot_g).length, (Cori_g.rotate
          rot_g)[q]'hq = v
  x0_v : ℕ
  hmP_pos : 0 < mP
  hx0_v : x0_v = (radX₀ ⟨0, hmP_pos⟩).verts[bX0 ⟨0, hmP_pos⟩]'(Nat.lt_of_succ_lt (hbX0 ⟨0,
      hmP_pos⟩))
  X_g : List ℕ
  Y_g : List ℕ
  hXg_eq : X_g = (rc.Ω_g.rotate (rc.Ω_g.idxOf x0_v)).take
    ((rc.Ω_g.rotate (rc.Ω_g.idxOf x0_v)).idxOf ((radX₀ ⟨mP - 1, by
        omega⟩).verts[bX0 ⟨mP - 1, by omega⟩]'(Nat.lt_of_succ_lt (hbX0 ⟨mP - 1, by omega⟩))) + 1)
  hYg_eq : Y_g = ((rc.Ω_g.rotate (rc.Ω_g.idxOf x0_v)).drop
    ((rc.Ω_g.rotate (rc.Ω_g.idxOf x0_v)).idxOf ((radY₀ ⟨0, hmP_pos⟩).verts[bY0 ⟨0,
        hmP_pos⟩]'(Nat.lt_of_succ_lt (hbY0 ⟨0, hmP_pos⟩))))).take
    ((rc.Ω_g.rotate (rc.Ω_g.idxOf x0_v)).idxOf ((radY₀ ⟨mP - 1, by
        omega⟩).verts[bY0 ⟨mP - 1, by omega⟩]'(Nat.lt_of_succ_lt (hbY0 ⟨mP - 1, by omega⟩))) -
     (rc.Ω_g.rotate (rc.Ω_g.idxOf x0_v)).idxOf ((radY₀ ⟨0, hmP_pos⟩).verts[bY0 ⟨0,
         hmP_pos⟩]'(Nat.lt_of_succ_lt (hbY0 ⟨0, hmP_pos⟩))) + 1)
  hidx_xy :
    let L_Ω := rc.Ω_g.rotate (rc.Ω_g.idxOf x0_v)
    L_Ω.idxOf ((radX₀ ⟨mP - 1, by
        omega⟩).verts[bX0 ⟨mP - 1, by omega⟩]'(Nat.lt_of_succ_lt (hbX0 ⟨mP - 1, by omega⟩))) <
      L_Ω.idxOf ((radY₀ ⟨0, hmP_pos⟩).verts[bY0 ⟨0, hmP_pos⟩]'(Nat.lt_of_succ_lt (hbY0 ⟨0,
          hmP_pos⟩))) ∧
    L_Ω.idxOf ((radY₀ ⟨0, hmP_pos⟩).verts[bY0 ⟨0, hmP_pos⟩]'(Nat.lt_of_succ_lt (hbY0 ⟨0,
        hmP_pos⟩))) <
      L_Ω.idxOf ((radY₀ ⟨mP - 1, by
          omega⟩).verts[bY0 ⟨mP - 1, by omega⟩]'(Nat.lt_of_succ_lt (hbY0 ⟨mP - 1, by omega⟩))) ∧
    L_Ω.idxOf ((radY₀ ⟨mP - 1, by
        omega⟩).verts[bY0 ⟨mP - 1, by omega⟩]'(Nat.lt_of_succ_lt (hbY0 ⟨mP - 1, by
        omega⟩))) < L_Ω.length
  hX_seg : Wall.IsSegmentList rc.S_g.sites (X_g.map rc.vInv)
  hY_seg : Wall.IsSegmentList rc.S_g.sites (Y_g.map rc.vInv)
  hXY_sub_LΩ : (X_g ++ Y_g).Sublist (rc.Ω_g.rotate (rc.Ω_g.idxOf x0_v))
  hxs0_sub : (List.ofFn fun i : Fin mP => (radX₀ i).verts[bX0 i]'(Nat.lt_of_succ_lt (hbX0
      i))).Sublist X_g
  hys0_sub : (List.ofFn fun i : Fin mP => (radY₀ i).verts[bY0 i]'(Nat.lt_of_succ_lt (hbY0
      i))).Sublist Y_g
  hOT : Wall.IsOrthogonalCrosscapTransaction rc.T_g rc.hR_g rc.arcChoice_g
    (by simp [Wall.lemma106L]) (letterBandRings_isNest hn hc_room rc)
    (letterCropTx rc P_paths bX0 bY0) (X_g.map rc.vInv) (Y_g.map rc.vInv)
  hP_last : ∀ i : Fin (letterCropTx rc P_paths bX0 bY0).paths.length,
    (letterCropTx rc P_paths bX0 bY0).paths[i].last ∈ Y_g.map rc.vInv
  hP_Xsub : (List.ofFn fun i : Fin (letterCropTx rc P_paths bX0 bY0).paths.length =>
    (letterCropTx rc P_paths bX0 bY0).paths[i].first).Sublist (X_g.map rc.vInv)

section OfStrip

variable {S : Society} {R : Rendition} {T : TracedMap S R} {hR : R.IsRendition S}
  {arcChoice : Fin R.cells.length → Bool} {s p n c : ℕ} {hn : 10 ≤ n} {hs : 0 < s}
  {C : Fin s → Cycle} {hN : T.IsNest hR C} {hc_room : c + wallBandStepD p * n < s}
  {mP g1 g2 : ℕ} {P_paths : Fin mP → Path} {radX₀ radY₀ : Fin mP → Path}
  {radG1 : Fin g1 → Path} {radG2 : Fin g2 → Path}
  {rc : RingCropData T hR arcChoice hN ⟨c + Wall.lemma106L p + 1, bandStep_g_lt hn hc_room⟩}
  {bX0 bY0 : Fin mP → ℕ}
  (cr : LetterCrossCrop T hR arcChoice hn hs hN hc_room P_paths radX₀ radY₀ radG1 radG2 rc bX0 bY0)
  {Z_g : Finset ℕ} {sel : Fin (8 * n) → Fin (letterCropTx rc P_paths bX0 bY0).paths.length}
  {st : DrawnIsolatedStrip rc.S_g Z_g (8 * n) (bandStep_8n_ge2 hn)}

/-- The paths of a strip on the cut paths, read with the indices of the family: path `k` is the
cut path `sel k`. This is `LetterCrossStripPost.orig` with `letterCropTx_get`. -/
theorem LetterCrossStripPost.orig_cut
    (h : LetterCrossStripPost rc.T_g rc.hR_g rc.arcChoice_g (bandStep_8n_ge2 hn)
      (letterBandRings_isNest hn hc_room rc) (letterCropTx rc P_paths bX0 bY0)
      (cr.X_g.map rc.vInv) (cr.Y_g.map rc.vInv) Z_g sel st) (k : Fin (8 * n)) :
    let i := Fin.cast (letterCropTx_length rc P_paths bX0 bY0) (sel k)
    (st.rails k).verts = (letterCropPath rc (P_paths i) (bX0 i) (bY0 i)).verts ∧
    (st.rails k).first = (letterCropPath rc (P_paths i) (bX0 i) (bY0 i)).first ∧
    (st.rails k).last = (letterCropPath rc (P_paths i) (bX0 i) (bY0 i)).last := by
  have h1 := h.orig k
  rw [letterCropTx_get] at h1
  exact h1

/-- **The restricted graph with a given strip** (`AA`, Lemma 10.7): the `LetterCrossExtract`
made of the given restriction `rc` (with the fields of `cropAtRing_exists_full`), the restriction
points and facts `cr`, and the strip `(Z_g, sel, st)` of Lemma 10.6 on the cut paths. Each of
these objects is the one of the result, by definition. Two paths are disjoint, since the cut
paths of a transaction are. A path has no inner society vertex, since its cut path has none. -/
def LetterCrossExtract.ofStrip
    (hM_out_node : ∀ v ∈ (T.outerSubgraph arcChoice rc.Γ_g).verts,
      rc.M_out.IsNode v ↔ R.map.IsNode v)
    (hrings : RingCropOuterRings T hR arcChoice hN
      ⟨c + Wall.lemma106L p + 1, bandStep_g_lt hn hc_room⟩ rc)
    (h : LetterCrossStripPost rc.T_g rc.hR_g rc.arcChoice_g (bandStep_8n_ge2 hn)
      (letterBandRings_isNest hn hc_room rc) (letterCropTx rc P_paths bX0 bY0)
      (cr.X_g.map rc.vInv) (cr.Y_g.map rc.vInv) Z_g sel st) :
    LetterCrossExtract T hR arcChoice hn hs hN hc_room P_paths radX₀ radY₀ radG1 radG2 where
  rc := rc
  hM_out_node := hM_out_node
  hrings := hrings
  bX0 := bX0
  bY0 := bY0
  hbX0 := cr.hbX0
  hbY0 := cr.hbY0
  hbX0_Ω := cr.hbX0_Ω
  hbY0_Ω := cr.hbY0_Ω
  hbX0_Cg := cr.hbX0_Cg
  hbY0_Cg := cr.hbY0_Cg
  hcrop_P := cr.hcrop_P
  rot_g := cr.rot_g
  lo_g := cr.lo_g
  hi_g := cr.hi_g
  hhi_g := cr.hhi_g
  hcont_g := cr.hcont_g
  x0_v := cr.x0_v
  hmP_pos := cr.hmP_pos
  hx0_v := cr.hx0_v
  X_g := cr.X_g
  Y_g := cr.Y_g
  hXg_eq := cr.hXg_eq
  hYg_eq := cr.hYg_eq
  hidx_xy := cr.hidx_xy
  hX_seg := cr.hX_seg
  hY_seg := cr.hY_seg
  hXY_sub_LΩ := cr.hXY_sub_LΩ
  hxs0_sub := cr.hxs0_sub
  hys0_sub := cr.hys0_sub
  Z_g := Z_g
  sel := fun k => Fin.cast (letterCropTx_length rc P_paths bX0 bY0) (sel k)
  hsel_mono := fun _ _ hab => h.mono hab
  st := st
  hZg_card := h.card
  hZg_props := h.miss
  hst_paths := h.paths
  hst_orig := fun k => h.orig_cut cr k
  hst_disj := fun a b hab => Set.disjoint_left.mpr fun u ha hb => by
    have ha' : u ∈ (letterCropTx rc P_paths bX0 bY0).paths[sel a].verts := (h.orig a).1 ▸ ha
    have hb' : u ∈ (letterCropTx rc P_paths bX0 bY0).paths[sel b].verts := (h.orig b).1 ▸ hb
    exact cr.hOT.1.1.2.1 (sel a) (sel b) (fun e => hab (h.mono.injective e)) u ha' hb'
  hst_proper := fun k v hv => by
    have ho := h.orig_cut cr k
    have hc := cr.hcrop_P (Fin.cast (letterCropTx_length rc P_paths bX0 bY0) (sel k))
    rw [Path.mem_inner_iff (h.paths k).2.1 (h.paths k).1] at hv
    exact hc.2.2.2.2.1 v ((Path.mem_inner_iff hc.2.2.2.1.2.1 hc.2.2.2.1.1 v).mpr
      ⟨ho.1 ▸ hv.1, ho.2.1 ▸ hv.2.1, ho.2.2 ▸ hv.2.2⟩)
  hX'_sub_X := h.X'_sub
  hY'_sub_Y := h.Y'_sub

end OfStrip

set_option maxHeartbeats 2000000 in
/-- **The restriction of a crosscap family at a given cycle restriction** (`AA`, Lemma 10.7).
The restriction `rc` and the restriction points of the radial paths, their last places on `Ω_g`, are
given. This is `runPlanarStripExtract_full` (`Lemma107PlanarCrop`) for the crosscap order, up to the
strip.
1. The restriction points lie on `C_g`, before the ends of the radial paths (`letterCropPoint`).
2. Cut every path of the family at the restriction points of its radial paths
   (`letterCropPath_facts`).
3. Order the contacts on `C_g` with `planar_build_XY_segs`, fed the `Y` radial paths in
   reverse.
4. The cut paths form an orthogonal crosscap transaction of the restricted graph, with boundaries
   `X_g` and `Y_g`. -/
theorem letterCrossCrop_of_rc {S : Society} {R : Rendition} (T : TracedMap S R)
    (hS : S.IsValid) (hR : R.IsRendition S) (hCyl : R.IsCylindrical)
    (arcChoice : Fin R.cells.length → Bool)
    {s p n c : ℕ} (hn : 10 ≤ n) (hs : 0 < s)
    {C : Fin s → Cycle} (hN : T.IsNest hR C)
    (hc_room : c + wallBandStepD p * n < s)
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
      let all : List Path :=
          List.ofFn radX₀ ++ List.ofFn radG1 ++ List.ofFn radY₀ ++ List.ofFn radG2
      ∀ a b : Fin all.length, a ≠ b → Disjoint {v | v ∈ all[a].verts} {v | v ∈ all[b].verts})
    (hAll_cyc :
      let all : List Path :=
          List.ofFn radX₀ ++ List.ofFn radG1 ++ List.ofFn radY₀ ++ List.ofFn radG2
      CyclicSublist (all.map Path.first) S.sites)
    {kR : ℕ} (L_crop : List Path) (R_crop : Fin kR → Path)
    (hL_path : ∀ q ∈ L_crop, q.IsPathIn S.graph {v | v < S.graph.n} {e | e < S.graph.m})
    (hL_disj : ∀ i j : Fin L_crop.length, i ≠ j → Disjoint {v | v ∈ L_crop[i].verts} {v | v ∈
        L_crop[j].verts})
    (hR_orth : ∀ r : Fin kR, T.IsOrthogonal arcChoice hs
      (fun m => T.fullTrace hR (hN.grounded m) (hN.avoids_center m)) C (R_crop r))
    (hR_disj : ∀ r₁ r₂ : Fin kR, r₁ ≠ r₂ → Disjoint {v | v ∈ (R_crop r₁).verts} {v | v ∈ (R_crop
        r₂).verts})
    (hcot : IsCoterminal L_crop (List.ofFn R_crop)
      (T.outerSubgraph arcChoice
        (T.fullTrace hR (hN.grounded ⟨c, bandStep_c_lt hn hc_room⟩) (hN.avoids_center ⟨c,
            bandStep_c_lt hn hc_room⟩))))
    (hP_in_crop : ∀ i : Fin mP, P_paths i ∈ L_crop ∧
      ∃ a b : Fin kR, a ≠ b ∧ R_crop a = radX₀ i ∧ R_crop b = radY₀ i ∧
        (P_paths i).first = (radX₀ i).first ∧ (P_paths i).last = (radY₀ i).first)
    (hP_disj : ∀ i j : Fin mP, i ≠ j → Disjoint {v | v ∈ (P_paths i).verts} {v | v ∈ (P_paths
        j).verts})
    (rc : RingCropData T hR arcChoice hN ⟨c + Wall.lemma106L p + 1, bandStep_g_lt hn hc_room⟩)
    (bX0 bY0 : Fin mP → ℕ) (hbX0_lt : ∀ i, bX0 i < (radX₀ i).verts.length)
    (hbY0_lt : ∀ i, bY0 i < (radY₀ i).verts.length)
    (hbX0_Ω : ∀ i, (radX₀ i).verts[bX0 i]'(hbX0_lt i) ∈ rc.Ω_g)
    (hbY0_Ω : ∀ i, (radY₀ i).verts[bY0 i]'(hbY0_lt i) ∈ rc.Ω_g)
    (hbX0_last : ∀ i k (hk : k < (radX₀ i).verts.length), bX0 i < k →
      (radX₀ i).verts[k]'hk ∉ rc.Ω_g)
    (hbY0_last : ∀ i k (hk : k < (radY₀ i).verts.length), bY0 i < k →
      (radY₀ i).verts[k]'hk ∉ rc.Ω_g) :
    Nonempty (LetterCrossCrop T hR arcChoice hn hs hN hc_room P_paths radX₀ radY₀ radG1 radG2 rc
      bX0 bY0) := by
  classical
  let g : Fin s := ⟨c + Wall.lemma106L p + 1, bandStep_g_lt hn hc_room⟩
  have hg_pos : 0 < g.1 := by dsimp only [g]; omega
  have hmP_ge : 8 * Wall.lemma106A p * n ≤ mP := by
    have h1 := bandStepD_ge_8a Wall.lemma106A Wall.lemma106L p
    have h2 : (8 * Wall.lemma106A p) * n ≤ wallBandStepD p * n := Nat.mul_le_mul_right n h1
    omega
  have hmP_ge80 : 80 ≤ mP := by
    have h80 : 8 * 1 * 10 ≤ 8 * Wall.lemma106A p * n := Nat.mul_le_mul (Nat.mul_le_mul_left 8
        (wall_lemma106A_pos p)) hn
    omega
  have hmP_pos : 0 < mP := by omega
  have hmP_ge2 : 2 ≤ mP := by omega
  -- 1. The restriction points lie on `C_g`, before the ends of the radial paths.
  have hX_pt := fun i => letterCropPoint hCyl hs g hg_pos rc (hRadX₀_orth i) (hbX0_lt i)
    (hbX0_Ω i) (hbX0_last i)
  have hY_pt := fun i => letterCropPoint hCyl hs g hg_pos rc (hRadY₀_orth i) (hbY0_lt i)
    (hbY0_Ω i) (hbY0_last i)
  have hbX0 : ∀ i, bX0 i + 1 < (radX₀ i).verts.length := fun i => (hX_pt i).1
  have hbY0 : ∀ i, bY0 i + 1 < (radY₀ i).verts.length := fun i => (hY_pt i).1
  have hbX0_Cg : ∀ i, (radX₀ i).verts[bX0 i]'(Nat.lt_of_succ_lt (hbX0 i)) ∈ (C g).verts :=
    fun i => (hX_pt i).2.1
  have hbY0_Cg : ∀ i, (radY₀ i).verts[bY0 i]'(Nat.lt_of_succ_lt (hbY0 i)) ∈ (C g).verts :=
    fun i => (hY_pt i).2.1
  -- 2. Cut every path `P_paths i` at the restriction points of its radial paths.
  have hL_pos : 0 < Wall.lemma106L p := by simp [Wall.lemma106L]
  have hN_off := letterBandRings_isNest hn hc_room rc
  have hcrop_P : ∀ i : Fin mP,
      bX0 i + bY0 i + 1 < (P_paths i).verts.length ∧
      (∀ m (hm : m ≤ bX0 i), ∃ hqm : m < (P_paths i).verts.length, (P_paths i).verts[m]'hqm =
          (radX₀ i).verts[m]'(by have := hbX0 i; omega)) ∧
      (∀ m (hm : m ≤ bY0 i), ∃ hqm : m < (P_paths i).verts.length,
        (P_paths i).verts[(P_paths i).verts.length - 1 - m]'(by omega) = (radY₀ i).verts[m]'(by
            have := hbY0 i; omega)) ∧
      (let Q_mid := (P_paths i).subpath (bX0 i) ((P_paths i).verts.length - 1 - bY0 i)
       let Q_sub := pullPath rc.vInv rc.eInv Q_mid
       Q_sub.IsPathIn rc.S_g.graph {v | v < rc.S_g.graph.n} {e | e < rc.S_g.graph.m} ∧
       (∀ v ∈ Q_sub.inner, v ∉ rc.S_g.sites) ∧
       rc.emb.vEmb Q_sub.first = (radX₀ i).verts[bX0 i]'(Nat.lt_of_succ_lt (hbX0 i)) ∧
       rc.emb.vEmb Q_sub.last = (radY₀ i).verts[bY0 i]'(Nat.lt_of_succ_lt (hbY0 i)) ∧
       rc.emb.pushPath Q_sub = Q_mid ∧
       Wall.IsOrthogonalTransactionPath rc.T_g rc.hR_g rc.arcChoice_g hL_pos hN_off Q_sub) := by
    intro i
    obtain ⟨hPinL, a, b, hab, hRa, hRb, hPf, hPl⟩ := hP_in_crop i
    exact letterCropPath_facts hCyl hs hn hc_room rc hL_path hL_disj hR_orth hR_disj hcot hPinL
      hab hRa hRb hPf hPl (hbX0_lt i) (hbY0_lt i) (hbX0_Ω i) (hbY0_Ω i) (hbX0_last i)
      (hbY0_last i)
  let P_sub (i : Fin mP) : Path :=
    pullPath rc.vInv rc.eInv ((P_paths i).subpath (bX0 i) ((P_paths i).verts.length - 1 - bY0 i))
  -- 3. Order the contacts on `C_g`. The helper reads the `Y` radial paths in reverse, so we feed
  -- it the `Y` radial paths in reverse order.
  have hrevY : (List.ofFn fun i => radY₀ (Fin.rev i)).reverse = List.ofFn radY₀ := by
    apply List.ext_getElem (by simp)
    intro k h1 h2
    simp only [List.getElem_reverse, List.getElem_ofFn, List.length_ofFn]
    congr 1
    ext
    simp only [Fin.val_rev]
    simp only [List.length_ofFn] at h2
    omega
  have hAll_eq : List.ofFn radX₀ ++ List.ofFn radG1 ++ (List.ofFn fun i => radY₀ (Fin.rev
      i)).reverse ++
      List.ofFn radG2 = List.ofFn radX₀ ++ List.ofFn radG1 ++ List.ofFn radY₀ ++ List.ofFn radG2 :=
          by
    rw [hrevY]
  have hAll_disj' :
      let all : List Path := List.ofFn radX₀ ++ List.ofFn radG1 ++
        (List.ofFn fun i => radY₀ (Fin.rev i)).reverse ++ List.ofFn radG2
      ∀ a b : Fin all.length, a ≠ b → Disjoint {v | v ∈ all[a].verts} {v | v ∈ all[b].verts} := by
    have hcongr : ∀ {L L' : List Path}, L' = L →
        (∀ a b : Fin L.length, a ≠ b → Disjoint {v | v ∈ L[a].verts} {v | v ∈ L[b].verts}) →
        ∀ a b : Fin L'.length, a ≠ b → Disjoint {v | v ∈ L'[a].verts} {v | v ∈ L'[b].verts} := by
      intro L L' h; subst h; exact id
    exact hcongr hAll_eq hAll_disj
  have hAll_cyc' :
      let all : List Path := List.ofFn radX₀ ++ List.ofFn radG1 ++
        (List.ofFn fun i => radY₀ (Fin.rev i)).reverse ++ List.ofFn radG2
      CyclicSublist (all.map Path.first) S.sites := by
    intro all
    dsimp only [all]
    rw [hAll_eq]
    exact hAll_cyc
  have hrM : Fin.rev (⟨mP - 1, by omega⟩ : Fin mP) = ⟨0, hmP_pos⟩ := by
    ext; simp only [Fin.val_rev]; omega
  have hr0 : Fin.rev (⟨0, hmP_pos⟩ : Fin mP) = ⟨mP - 1, by omega⟩ := by
    ext; simp only [Fin.val_rev]
  obtain ⟨⟨rot_g, lo_g, hi_g, hhi_g, hcont_g⟩, hidx_xy, hX_seg, hY_seg, hXY_disj_sub, hXY_sub_LΩ,
      hXY_cyc_sub, hxs0_sub_Xg, hys0_sub_Yg⟩ :=
    planar_build_XY_segs T hS hR hCyl arcChoice hs hmP_pos hmP_ge2 hN g rc
      radX₀ (fun i => radY₀ (Fin.rev i)) radG1 radG2 hRadX₀_orth (fun i => hRadY₀_orth _) hG1_orth
      hG2_orth hAll_disj' hAll_cyc' bX0 (fun i => bY0 (Fin.rev i)) hbX0 (fun i => hbY0 _) hbX0_Ω
      (fun i => hbY0_Ω _)
  simp only [hrM, hr0] at hidx_xy
  simp only [hrM, hr0] at hY_seg
  simp only [hrM, hr0] at hXY_disj_sub
  simp only [hrM, hr0] at hXY_sub_LΩ
  simp only [hrM, hr0] at hXY_cyc_sub
  simp only [hrM, hr0] at hys0_sub_Yg
  let x0_v := (radX₀ ⟨0, hmP_pos⟩).verts[bX0 ⟨0, hmP_pos⟩]'(Nat.lt_of_succ_lt (hbX0 ⟨0, hmP_pos⟩))
  let L_Ω := rc.Ω_g.rotate (rc.Ω_g.idxOf x0_v)
  let X_g : List ℕ := L_Ω.take (L_Ω.idxOf ((radX₀ ⟨mP - 1, by
      omega⟩).verts[bX0 ⟨mP - 1, by omega⟩]'(Nat.lt_of_succ_lt (hbX0 ⟨mP - 1, by omega⟩))) + 1)
  let Y_g : List ℕ := (L_Ω.drop (L_Ω.idxOf ((radY₀ ⟨0, hmP_pos⟩).verts[bY0 ⟨0,
      hmP_pos⟩]'(Nat.lt_of_succ_lt (hbY0 ⟨0, hmP_pos⟩))))).take
    (L_Ω.idxOf ((radY₀ ⟨mP - 1, by
        omega⟩).verts[bY0 ⟨mP - 1, by omega⟩]'(Nat.lt_of_succ_lt (hbY0 ⟨mP - 1, by omega⟩))) -
     L_Ω.idxOf ((radY₀ ⟨0, hmP_pos⟩).verts[bY0 ⟨0, hmP_pos⟩]'(Nat.lt_of_succ_lt (hbY0 ⟨0,
         hmP_pos⟩))) + 1)
  let X_sub : List ℕ := X_g.map rc.vInv
  let Y_sub : List ℕ := Y_g.map rc.vInv
  let xs0_Ω : List ℕ := List.ofFn fun i : Fin mP => (radX₀ i).verts[bX0 i]'(Nat.lt_of_succ_lt (hbX0
      i))
  let ys0_Ω : List ℕ := List.ofFn fun i : Fin mP => (radY₀ i).verts[bY0 i]'(Nat.lt_of_succ_lt (hbY0
      i))
  have hys0_sub : ys0_Ω.Sublist Y_g := by
    convert hys0_sub_Yg using 1
    exact (letter_ofFn_rev_reverse
      (fun j : Fin mP => (radY₀ j).verts[bY0 j]'(Nat.lt_of_succ_lt (hbY0 j)))).symm
  -- 4. Build `P_tx : Transaction` in `rc.S_g`:
  let P_tx : Transaction := ⟨List.ofFn P_sub⟩
  have hPsub_ends : ∀ i : Fin mP, (P_sub i).first = rc.vInv ((radX₀ i).verts[bX0
      i]'(Nat.lt_of_succ_lt (hbX0 i))) ∧
      (P_sub i).last = rc.vInv ((radY₀ i).verts[bY0 i]'(Nat.lt_of_succ_lt (hbY0 i))) := fun i => by
    have hp := (hcrop_P i).2.2.2
    have hf_lt : (P_sub i).first < rc.S_g.graph.n := hp.1.2.2.2.1 _ (by
      have hne := List.length_pos_of_ne_nil hp.1.1
      unfold Path.first; rw [List.headD_eq_head?, List.head?_eq_getElem?, List.getElem?_eq_getElem
          hne]; exact List.getElem_mem hne)
    have hl_lt : (P_sub i).last < rc.S_g.graph.n := hp.1.2.2.2.1 _ (by
      have hne : 0 < (P_sub i).verts.length := List.length_pos_of_ne_nil hp.1.1
      unfold Path.last; rw [List.getLastD_eq_getLast?, List.getLast?_eq_getElem?,
          List.getElem?_eq_getElem (Nat.sub_lt hne Nat.zero_lt_one)]; exact List.getElem_mem _)
    exact ⟨by rw [← rc.hv_left _ hf_lt, hp.2.2.1], by rw [← rc.hv_left _ hl_lt, hp.2.2.2.1]⟩
  have hisSeg_of_list : ∀ {Ω S_l : List ℕ}, Wall.IsSegmentList Ω S_l → IsSegment Ω {v | v ∈ S_l} :=
      by
    intro Ω S_l ⟨r, hr⟩
    refine ⟨r, S_l.length, by have := hr.length_le; simpa using this, ?_⟩
    ext v; simp only [Set.mem_ofPred_eq]
    by_cases h0 : Ω.length = 0
    · have hΩ0 : Ω = [] := List.eq_nil_of_length_eq_zero h0
      subst hΩ0
      have hlen : S_l.length ≤ 0 := by have := hr.length_le; simpa using this
      have hS0 : S_l = [] := List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero hlen)
      subst hS0; simp
    · have hpos : 0 < Ω.length := Nat.pos_of_ne_zero h0
      constructor
      · intro hv; obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hv
        refine ⟨j, hj, ?_⟩
        rw [List.getD_eq_getElem _ _ (Nat.mod_lt _ hpos)]
        have hget : S_l[j]'hj = Ω[(j + r) % Ω.length]'(Nat.mod_lt _ hpos) := by
          simpa [List.getElem_rotate] using hr.getElem hj
        rw [hget]; congr 1; rw [Nat.add_comm]
      · rintro ⟨j, hj, rfl⟩
        rw [List.getD_eq_getElem _ _ (Nat.mod_lt _ hpos)]
        have hget : S_l[j]'hj = Ω[(r + j) % Ω.length]'(Nat.mod_lt _ hpos) := by
          have h := hr.getElem hj
          rw [List.getElem_rotate, Nat.add_comm j r] at h
          exact h
        exact hget ▸ List.getElem_mem hj
  have hPtx_isTx : P_tx.IsTransaction rc.S_g := by
    refine ⟨fun q hq => ?_, fun a b hab u hu1 hu2 => ?_, {v | v ∈ X_sub}, {v | v ∈ Y_sub},
      hisSeg_of_list hX_seg, hisSeg_of_list hY_seg, hXY_disj_sub, fun q hq => ?_⟩
    · obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hq
      exact ⟨(hcrop_P i).2.2.2.1, (hcrop_P i).2.2.2.2.1⟩
    · have ha : a.1 < mP := by simpa [P_tx] using a.2
      have hb : b.1 < mP := by simpa [P_tx] using b.2
      have hu1' : rc.emb.vEmb u ∈ (P_paths ⟨a.1, ha⟩).verts := by
        have h1 : rc.emb.vEmb u ∈ (rc.emb.pushPath (P_sub ⟨a.1, ha⟩)).verts :=
            List.mem_map_of_mem (by simpa [P_tx] using hu1)
        rw [(hcrop_P ⟨a.1, ha⟩).2.2.2.2.2.2.2.1] at h1
        have hlen1 := (hcrop_P ⟨a.1, ha⟩).1
        obtain ⟨q, _, _, hq, heq⟩ := (Path.mem_subpath_verts_iff (by omega) (by omega) _).mp h1
        exact heq ▸ List.getElem_mem hq
      have hu2' : rc.emb.vEmb u ∈ (P_paths ⟨b.1, hb⟩).verts := by
        have h2 : rc.emb.vEmb u ∈ (rc.emb.pushPath (P_sub ⟨b.1, hb⟩)).verts :=
            List.mem_map_of_mem (by simpa [P_tx] using hu2)
        rw [(hcrop_P ⟨b.1, hb⟩).2.2.2.2.2.2.2.1] at h2
        have hlen2 := (hcrop_P ⟨b.1, hb⟩).1
        obtain ⟨q, _, _, hq, heq⟩ := (Path.mem_subpath_verts_iff (by omega) (by omega) _).mp h2
        exact heq ▸ List.getElem_mem hq
      have hne_ab : (⟨a.1, ha⟩ : Fin mP) ≠ ⟨b.1, hb⟩ := fun h => hab (Fin.ext (congrArg (fun x :
          Fin mP => x.1) h))
      exact Set.disjoint_left.mp (hP_disj ⟨a.1, ha⟩ ⟨b.1, hb⟩ hne_ab) hu1' hu2'
    · obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hq
      left; constructor
      · exact (hxs0_sub_Xg.map rc.vInv).subset (by
          rw [(hPsub_ends i).1]; exact List.mem_map_of_mem (List.mem_ofFn.mpr ⟨i, rfl⟩))
      · exact (hys0_sub.map rc.vInv).subset (by
          rw [(hPsub_ends i).2]; exact List.mem_map_of_mem (List.mem_ofFn.mpr ⟨i, rfl⟩))
  have hxs_eq : xs0_Ω.map rc.vInv = List.ofFn fun i : Fin mP => (P_sub i).first := by
    apply List.ext_getElem (by simp [xs0_Ω]); intro k hk1 hk2
    simp only [xs0_Ω, List.getElem_map, List.getElem_ofFn]; exact (hPsub_ends ⟨k, by
        simpa [xs0_Ω] using hk1⟩).1.symm
  have hys_eq : ys0_Ω.map rc.vInv = List.ofFn fun i : Fin mP => (P_sub i).last := by
    apply List.ext_getElem (by simp [ys0_Ω]); intro k hk1 hk2
    simp only [ys0_Ω, List.getElem_map, List.getElem_ofFn]; exact (hPsub_ends ⟨k, by
        simpa [ys0_Ω] using hk1⟩).2.symm
  have hOT : Wall.IsOrthogonalCrosscapTransaction rc.T_g rc.hR_g rc.arcChoice_g hL_pos hN_off P_tx
      X_sub Y_sub := by
    refine ⟨⟨hPtx_isTx, by
        simp [P_tx]; exact hmP_pos, hX_seg, hY_seg, hXY_disj_sub, Or.inl hXY_cyc_sub,
      xs0_Ω.map rc.vInv, ys0_Ω.map rc.vInv, by simp [P_tx, xs0_Ω], by simp [P_tx, ys0_Ω], ?_,
      hxs0_sub_Xg.map rc.vInv, hys0_sub.map rc.vInv⟩, ?_⟩
    · intro i; left; simp only [P_tx, Fin.getElem_fin, List.getElem_ofFn, xs0_Ω, ys0_Ω,
        List.getElem_map]
      exact hPsub_ends ⟨i.1, by simpa [P_tx] using i.2⟩
    · intro q hq; obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hq; exact (hcrop_P i).2.2.2.2.2.2.2.2
  -- 5. The ends of the cut paths, for Lemma 10.6.
  have hPtx_last : ∀ i : Fin P_tx.paths.length, P_tx.paths[i].last ∈ Y_sub := fun i => by
    have hmem : (P_sub ⟨i.1, by simpa [P_tx] using i.2⟩).last ∈ ys0_Ω.map rc.vInv := by
      rw [hys_eq]; exact List.mem_ofFn.mpr ⟨_, rfl⟩
    have hsub : (P_sub ⟨i.1, by simpa [P_tx] using i.2⟩).last ∈ Y_sub := (hys0_sub.map
        rc.vInv).subset hmem
    simpa only [P_tx, Fin.getElem_fin, List.getElem_ofFn] using hsub
  have hPtx_Xsub : (List.ofFn fun i : Fin P_tx.paths.length =>
      P_tx.paths[i].first).Sublist X_sub := by
    have heq : (List.ofFn fun i : Fin P_tx.paths.length => P_tx.paths[i].first) =
        xs0_Ω.map rc.vInv := by
      rw [hxs_eq]; apply List.ext_getElem (by simp [P_tx]); intro k hk1 hk2; simp [P_tx]
    rw [heq]; exact hxs0_sub_Xg.map rc.vInv
  exact ⟨{
    hbX0 := hbX0, hbY0 := hbY0, hbX0_Ω := hbX0_Ω, hbY0_Ω := hbY0_Ω
    hbX0_Cg := hbX0_Cg, hbY0_Cg := hbY0_Cg
    hcrop_P := fun i => ⟨(hcrop_P i).1, (hcrop_P i).2.1, (hcrop_P i).2.2.1,
      (hcrop_P i).2.2.2.1, (hcrop_P i).2.2.2.2.1, (hcrop_P i).2.2.2.2.2.1, (hcrop_P
          i).2.2.2.2.2.2.1, (hcrop_P i).2.2.2.2.2.2.2.1⟩
    rot_g := rot_g, lo_g := lo_g, hi_g := hi_g, hhi_g := hhi_g
    hcont_g := fun t v => by
      have h := hcont_g t v
      rwa [List.getElem_of_eq hAll_eq] at h
    x0_v := x0_v, hmP_pos := hmP_pos, hx0_v := rfl
    X_g := X_g, Y_g := Y_g, hXg_eq := rfl, hYg_eq := rfl, hidx_xy := hidx_xy
    hX_seg := hX_seg, hY_seg := hY_seg, hXY_sub_LΩ := hXY_sub_LΩ
    hxs0_sub := hxs0_sub_Xg, hys0_sub := hys0_sub
    hOT := hOT, hP_last := hPtx_last, hP_Xsub := hPtx_Xsub }⟩

/-- **The restriction of a crosscap family and its strip exist** (`AA`, Lemma 10.7).
The cycle restriction comes from `cropAtRing_exists_full`, the restriction point of a radial path is
its last place on `Ω_g` (`cropOrthogonalRadialAtRing`), the rest of the restriction from
`letterCrossCrop_of_rc`, and the strip from Lemma 10.6 for one crosscap
(`letter_crosscap_strip_post`). `LetterCrossExtract.ofStrip` puts them together. -/
theorem runLetterCrossExtract (hX : Wall.Lemma106CrosscapStatement)
    {S : Society} {R : Rendition} (T : TracedMap S R)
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
      let all : List Path :=
          List.ofFn radX₀ ++ List.ofFn radG1 ++ List.ofFn radY₀ ++ List.ofFn radG2
      ∀ a b : Fin all.length, a ≠ b → Disjoint {v | v ∈ all[a].verts} {v | v ∈ all[b].verts})
    (hAll_cyc :
      let all : List Path :=
          List.ofFn radX₀ ++ List.ofFn radG1 ++ List.ofFn radY₀ ++ List.ofFn radG2
      CyclicSublist (all.map Path.first) S.sites)
    {kR : ℕ} (L_crop : List Path) (R_crop : Fin kR → Path)
    (hL_path : ∀ q ∈ L_crop, q.IsPathIn S.graph {v | v < S.graph.n} {e | e < S.graph.m})
    (hL_disj : ∀ i j : Fin L_crop.length, i ≠ j → Disjoint {v | v ∈ L_crop[i].verts} {v | v ∈
        L_crop[j].verts})
    (hR_orth : ∀ r : Fin kR, T.IsOrthogonal arcChoice hs
      (fun m => T.fullTrace hR (hN.grounded m) (hN.avoids_center m)) C (R_crop r))
    (hR_disj : ∀ r₁ r₂ : Fin kR, r₁ ≠ r₂ → Disjoint {v | v ∈ (R_crop r₁).verts} {v | v ∈ (R_crop
        r₂).verts})
    (hcot : IsCoterminal L_crop (List.ofFn R_crop)
      (T.outerSubgraph arcChoice
        (T.fullTrace hR (hN.grounded ⟨c, bandStep_c_lt hn hc_room⟩) (hN.avoids_center ⟨c,
            bandStep_c_lt hn hc_room⟩))))
    (hP_in_crop : ∀ i : Fin mP, P_paths i ∈ L_crop ∧
      ∃ a b : Fin kR, a ≠ b ∧ R_crop a = radX₀ i ∧ R_crop b = radY₀ i ∧
        (P_paths i).first = (radX₀ i).first ∧ (P_paths i).last = (radY₀ i).first)
    (hP_disj : ∀ i j : Fin mP, i ≠ j → Disjoint {v | v ∈ (P_paths i).verts} {v | v ∈ (P_paths
        j).verts}) :
    Nonempty (LetterCrossExtract T hR arcChoice hn hs hN hc_room P_paths radX₀ radY₀ radG1
        radG2) := by
  classical
  let g : Fin s := ⟨c + Wall.lemma106L p + 1, bandStep_g_lt hn hc_room⟩
  have hg_pos : 0 < g.1 := by dsimp only [g]; omega
  obtain ⟨rc, hrc_node, hrc_rings⟩ := cropAtRing_exists_full T hR hCyl arcChoice hN g
  have hlast : ∀ {P : Path}, T.IsOrthogonal arcChoice hs
      (fun m => T.fullTrace hR (hN.grounded m) (hN.avoids_center m)) C P →
      ∃ (b : ℕ) (hb : b < P.verts.length), P.verts[b]'hb ∈ rc.Ω_g ∧
        ∀ k (hk : k < P.verts.length), b < k → P.verts[k]'hk ∉ rc.Ω_g := fun hP =>
    let ⟨b, hb, h1, _, h3, _⟩ :=
      cropOrthogonalRadialAtRing T hR hCyl arcChoice hs hN g hg_pos rc hP
    ⟨b, hb, h1, fun k hk hlt => (h3 k hk hlt).2⟩
  choose bX0 hbX0 hbX0_Ω hbX0_last using fun i => hlast (hRadX₀_orth i)
  choose bY0 hbY0 hbY0_Ω hbY0_last using fun i => hlast (hRadY₀_orth i)
  obtain ⟨cr⟩ := letterCrossCrop_of_rc T hS hR hCyl arcChoice hn hs hN hc_room hmP P_paths radX₀
    radY₀ radG1 radG2 hRadX₀_orth hRadY₀_orth hG1_orth hG2_orth hAll_disj hAll_cyc L_crop R_crop
    hL_path hL_disj hR_orth hR_disj hcot hP_in_crop hP_disj rc bX0 bY0 hbX0 hbY0 hbX0_Ω hbY0_Ω
    hbX0_last hbY0_last
  have hmP_ge : 8 * Wall.lemma106A p * n ≤ mP := by
    have h1 := bandStepD_ge_8a Wall.lemma106A Wall.lemma106L p
    have h2 : (8 * Wall.lemma106A p) * n ≤ wallBandStepD p * n := Nat.mul_le_mul_right n h1
    omega
  obtain ⟨Z_g, sel, st, hpost⟩ := letter_crosscap_strip_post hX rc.T_g rc.hS_g rc.hR_g rc.hCyl_g
    rc.arcChoice_g hp (bandStep_8n_ge2 hn) (letterBandRings_isNest hn hc_room rc) cr.hOT
    (by rw [letterCropTx_length, Nat.mul_left_comm, ← Nat.mul_assoc]; exact hmP_ge) cr.hP_last
    cr.hP_Xsub (fun hm => hnoKp (societyEmbed_hasMinor rc.emb hm))
  exact ⟨LetterCrossExtract.ofStrip cr hrc_node hrc_rings hpost⟩

end

end MinorDecomp
