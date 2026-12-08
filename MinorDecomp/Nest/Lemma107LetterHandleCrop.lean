module

public import MinorDecomp.Nest.Lemma107LetterCrop
import MinorDecomp.Wram.FastArithHook

/-!
# The restriction of a handle (`ABA^RB^R`, Lemma 10.7)

Lemma 10.7 (`lem:band-step`) of M. Hajiaghayi and M. JafariRaviz, *Graph Minor
Decomposition in Almost-Linear Time* (version of November 27, 2026) restricts the cylinder at the
cycle `C_g`, `g = c + L + 1`, and runs Lemma 10.6 on the restriction of the two families of a handle
at once. Both families are planar: path `i` of family `φ` joins the `X` radial path `i` to the `Y`
radial path `i`, and around the society the radial paths read the `X` radial paths of `A`, the `X`
radial paths of `B`, the `Y` radial paths of `A` backwards, the `Y` radial paths of `B` backwards,
and the gap radial paths.

Here we only state what the restricted graph gives (`LetterHandleExtract`). The families are indexed
by `φ : Fin 2`, with `A = 0` and `B = 1`. The fields are those of `PlanarStripExtract` that the
later steps use, for both families, with one set of deletions and two disjoint strips
(`wall_lemma_10_6_two_strip`).
-/

namespace MinorDecomp

@[expose] public section

/-- The radial paths of a handle in their order around the society: the `X` radial paths of `A`, the
`X` radial paths of `B`, the `Y` radial paths of `A` backwards, the `Y` radial paths of `B`
backwards, and the gap radial paths. -/
abbrev letterHandleAll {mP g : ℕ} (radX₀ radY₀ : Fin 2 → Fin mP → Path) (radG : Fin g → Path) :
    List Path :=
  List.ofFn (radX₀ 0) ++ List.ofFn (radX₀ 1) ++ (List.ofFn (radY₀ 0)).reverse ++
    (List.ofFn (radY₀ 1)).reverse ++ List.ofFn radG

/-- The number of radial paths of a handle. -/
theorem letterHandleAll_length {mP g : ℕ} (radX₀ radY₀ : Fin 2 → Fin mP → Path)
    (radG : Fin g → Path) : (letterHandleAll radX₀ radY₀ radG).length = 4 * mP + g := by
  simp only [letterHandleAll, List.length_append, List.length_reverse, List.length_ofFn]
  omega

/-- **The restriction of a handle at `C_g` and its two strips** (`ABA^RB^R`, Lemma 10.7).

* `rc`: the restriction at `C_g`, with the nodes of the outer annulus as in `LetterCrossExtract`.
* `bX0 φ i`, `bY0 φ i`: the restriction points of the radial paths of path `i` of family `φ`, on
  `Ω_g` and on `C_g`. Path `i` follows its `X` radial path up to `bX0 φ i` and its `Y` radial path
  backwards from `bY0 φ i`, and its middle pulls back to a proper path of the inner society
  (`hcrop_P`).
* `rot_g`, `lo_g`, `hi_g`: the contacts of all radial paths with `C_g` lie in disjoint intervals of
  the turned cycle, in the order of `letterHandleAll`.
* `Z_g`, `sel φ`, `st φ`: the deletions of Lemma 10.6 (at most `A(p)`, not society vertices, inside
  the penultimate cycle), the `8n` selected paths of family `φ`, and the drawn isolated strip of
  family `φ` on them. The two strips are disjoint. -/
structure LetterHandleExtract {S : Society} {R : Rendition} (T : TracedMap S R)
    (hR : R.IsRendition S) (arcChoice : Fin R.cells.length → Bool)
    {s p n c : ℕ} (hn : 10 ≤ n) (hs : 0 < s) {C : Fin s → Cycle} (hN : T.IsNest hR C)
    (hc_room : c + wallBandStepD p * n < s)
    {mP g : ℕ} (P_paths : Fin 2 → Fin mP → Path) (radX₀ radY₀ : Fin 2 → Fin mP → Path)
    (radG : Fin g → Path) where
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
  bX0 : Fin 2 → Fin mP → ℕ
  bY0 : Fin 2 → Fin mP → ℕ
  hbX0 : ∀ φ i, bX0 φ i + 1 < (radX₀ φ i).verts.length
  hbY0 : ∀ φ i, bY0 φ i + 1 < (radY₀ φ i).verts.length
  hbX0_Ω : ∀ φ i, (radX₀ φ i).verts[bX0 φ i]'(Nat.lt_of_succ_lt (hbX0 φ i)) ∈ rc.Ω_g
  hbY0_Ω : ∀ φ i, (radY₀ φ i).verts[bY0 φ i]'(Nat.lt_of_succ_lt (hbY0 φ i)) ∈ rc.Ω_g
  hbX0_Cg : ∀ φ i, (radX₀ φ i).verts[bX0 φ i]'(Nat.lt_of_succ_lt (hbX0 φ i)) ∈
    (C ⟨c + Wall.lemma106L p + 1, bandStep_g_lt hn hc_room⟩).verts
  hbY0_Cg : ∀ φ i, (radY₀ φ i).verts[bY0 φ i]'(Nat.lt_of_succ_lt (hbY0 φ i)) ∈
    (C ⟨c + Wall.lemma106L p + 1, bandStep_g_lt hn hc_room⟩).verts
  hcrop_P : ∀ φ (i : Fin mP),
    bX0 φ i + bY0 φ i + 1 < (P_paths φ i).verts.length ∧
    (∀ m (hm : m ≤ bX0 φ i), ∃ hqm : m < (P_paths φ i).verts.length,
      (P_paths φ i).verts[m]'hqm = (radX₀ φ i).verts[m]'(by have := hbX0 φ i; omega)) ∧
    (∀ m (hm : m ≤ bY0 φ i), ∃ hqm : m < (P_paths φ i).verts.length,
      (P_paths φ i).verts[(P_paths φ i).verts.length - 1 - m]'(by omega) =
        (radY₀ φ i).verts[m]'(by have := hbY0 φ i; omega)) ∧
    (let Q_mid := (P_paths φ i).subpath (bX0 φ i) ((P_paths φ i).verts.length - 1 - bY0 φ i)
     let Q_sub := pullPath rc.vInv rc.eInv Q_mid
     Q_sub.IsPathIn rc.S_g.graph {v | v < rc.S_g.graph.n} {e | e < rc.S_g.graph.m} ∧
     (∀ v ∈ Q_sub.inner, v ∉ rc.S_g.sites) ∧
     rc.emb.vEmb Q_sub.first = (radX₀ φ i).verts[bX0 φ i]'(Nat.lt_of_succ_lt (hbX0 φ i)) ∧
     rc.emb.vEmb Q_sub.last = (radY₀ φ i).verts[bY0 φ i]'(Nat.lt_of_succ_lt (hbY0 φ i)) ∧
     rc.emb.pushPath Q_sub = Q_mid)
  rot_g : ℕ
  lo_g : Fin (4 * mP + g) → ℕ
  hi_g : Fin (4 * mP + g) → ℕ
  hhi_g : ∀ t₁ t₂ : Fin (4 * mP + g), t₁ < t₂ → hi_g t₁ < lo_g t₂
  hcont_g :
    let Cori_g := T.orientedVerts hR (hN.grounded ⟨c + Wall.lemma106L p + 1,
        bandStep_g_lt hn hc_room⟩)
      (hN.avoids_center ⟨c + Wall.lemma106L p + 1, bandStep_g_lt hn hc_room⟩)
    ∀ (t : Fin (4 * mP + g)) (v : ℕ),
      (v ∈ ((letterHandleAll radX₀ radY₀ radG)[t.1]'(by
          rw [letterHandleAll_length]; exact t.2)).verts ∧
        v ∈ (C ⟨c + Wall.lemma106L p + 1, bandStep_g_lt hn hc_room⟩).verts) ↔
      ∃ q, lo_g t ≤ q ∧ q ≤ hi_g t ∧ ∃ hq : q < (Cori_g.rotate rot_g).length,
        (Cori_g.rotate rot_g)[q]'hq = v
  hmP_pos : 0 < mP
  Z_g : Finset ℕ
  sel : Fin 2 → Fin (8 * n) → Fin mP
  hsel_mono : ∀ φ, StrictMono (sel φ)
  st : Fin 2 → DrawnIsolatedStrip rc.S_g Z_g (8 * n) (bandStep_8n_ge2 hn)
  hZg_card : Z_g.card ≤ Wall.lemma106A p
  hZg_props : ∀ z ∈ Z_g, z < rc.S_g.graph.n ∧ z ∉ rc.S_g.sites ∧
    z ∉ (rc.C_sub ⟨c + 1 + (p + 17), by simp [Wall.lemma106L]; omega⟩).verts ∧
    z ∉ (rc.T_g.outerSubgraph rc.arcChoice_g
      (rc.T_g.fullTrace rc.hR_g
        (rc.hN_g.grounded ⟨c + 1 + (p + 17), by simp [Wall.lemma106L]; omega⟩)
        (rc.hN_g.avoids_center ⟨c + 1 + (p + 17), by simp [Wall.lemma106L]; omega⟩))).verts
  hst_paths : ∀ φ (k : Fin (8 * n)),
    ((st φ).rails k).IsPathIn rc.S_g.graph {v | v < rc.S_g.graph.n} {e | e < rc.S_g.graph.m}
  hst_orig : ∀ φ (k : Fin (8 * n)),
    let Q_sub := pullPath rc.vInv rc.eInv ((P_paths φ (sel φ k)).subpath (bX0 φ (sel φ k))
      ((P_paths φ (sel φ k)).verts.length - 1 - bY0 φ (sel φ k)))
    ((st φ).rails k).verts = Q_sub.verts ∧ ((st φ).rails k).first = Q_sub.first ∧
      ((st φ).rails k).last = Q_sub.last
  hst_disj : ∀ φ (a b : Fin (8 * n)), a ≠ b →
    Disjoint {u | u ∈ ((st φ).rails a).verts} {u | u ∈ ((st φ).rails b).verts}
  hst_proper : ∀ φ (k : Fin (8 * n)), ∀ v ∈ ((st φ).rails k).inner, v ∉ rc.S_g.sites
  /-- The two strips are disjoint. -/
  hst_V : Disjoint (st 0).V_st (st 1).V_st
  hst_E : Disjoint (st 0).E_st (st 1).E_st

end

end MinorDecomp
