module

public import MinorDecomp.Nest.Lemma107LetterHandleCrop
public import MinorDecomp.Nest.StripRect
import MinorDecomp.Wram.FastArithHook

/-!
# The two rectangles of a handle and the inputs of its level cycles

Lemma 10.7 (`lem:band-step`) of M. Hajiaghayi and M. JafariRaviz, *Graph Minor
Decomposition in Almost-Linear Time* (version of November 27, 2026) keeps the rectangle of each
strip between paths `1` and `8n - 2`, and draws the level cycles from the radial paths and the
paths. For a handle there are two rectangles, one per family. Here we state what this step gives
(`LetterHandlePrep`): the fields of the crosscap's `LetterCrossPrep` for both families, and the
split of `Ω_g` into the four boundaries and the four gaps.
-/

namespace MinorDecomp

@[expose] public section

/-- **The two rectangles of a handle and the facts on its radial paths**.

* `rect φ`: the rectangle of the strip of family `φ` (`RetainedRectData`).
* `hrot`: turned by `shift`, `Ω_g` reads the boundary `X` of `A` from `x1` to `xR`, the gap `inG1`,
  the boundary `X` of `B`, the gap `inG2`, the boundary `Y` of `A` from `yR` to `y1`, the gap
  `inG3`, the boundary `Y` of `B`, and the gap `inG4`. Both families are planar, so each boundary is
  read on `Ω_g` in the direction of the cap of its rectangle. The gap radial paths meet `Ω_g` in
  `inG4` only.
* The deletions pushed to `S`, as for a crosscap.
* For every path of either family, the facts that the level cycles use: where its radial paths meet
  `Ω_g`, how they meet the path, where their edges lie, and that they miss the deletions. -/
structure LetterHandlePrep {S : Society} {R : Rendition} (T : TracedMap S R)
    (hR : R.IsRendition S) (arcChoice : Fin R.cells.length → Bool)
    {s p n c : ℕ} (hn : 10 ≤ n) (hs : 0 < s) {C : Fin s → Cycle} (hN : T.IsNest hR C)
    (hc_room : c + wallBandStepD p * n < s)
    {mP g : ℕ} (P_paths : Fin 2 → Fin mP → Path) (radX₀ radY₀ : Fin 2 → Fin mP → Path)
    (radG : Fin g → Path)
    (ext : LetterHandleExtract T hR arcChoice hn hs hN hc_room P_paths radX₀ radY₀ radG) where
  rect : (φ : Fin 2) → RetainedRectData ext.rc.S_g ext.Z_g (8 * n) (bandStep_8n_ge4 hn) (ext.st φ)
  /-- The gap between the boundary `X` of `A` and the boundary `X` of `B`. -/
  inG1 : List ℕ
  /-- The gap between the boundary `X` of `B` and the boundary `Y` of `A`. -/
  inG2 : List ℕ
  /-- The gap between the boundary `Y` of `A` and the boundary `Y` of `B`. -/
  inG3 : List ℕ
  /-- The gap between the boundary `Y` of `B` and the boundary `X` of `A`, where the gap radial
  paths come. -/
  inG4 : List ℕ
  shift : ℕ
  hrot : ext.rc.Ω_g.rotate shift =
    [ext.rc.emb.vEmb (rect 0).x1] ++ (rect 0).inX.map ext.rc.emb.vEmb ++
      [ext.rc.emb.vEmb (rect 0).xR] ++ inG1 ++
    [ext.rc.emb.vEmb (rect 1).x1] ++ (rect 1).inX.map ext.rc.emb.vEmb ++
      [ext.rc.emb.vEmb (rect 1).xR] ++ inG2 ++
    [ext.rc.emb.vEmb (rect 0).yR] ++ (rect 0).inY.map ext.rc.emb.vEmb ++
      [ext.rc.emb.vEmb (rect 0).y1] ++ inG3 ++
    [ext.rc.emb.vEmb (rect 1).yR] ++ (rect 1).inY.map ext.rc.emb.vEmb ++
      [ext.rc.emb.vEmb (rect 1).y1] ++ inG4
  hG_mem_inG4 : ∀ j : Fin g, ∀ v ∈ (radG j).verts, v ∈ ext.rc.Ω_g → v ∈ inG4
  hZ1_card : (ext.Z_g.image ext.rc.emb.vEmb).card ≤ Wall.lemma106A p
  hZ1_sub : ∀ z ∈ ext.Z_g.image ext.rc.emb.vEmb, z < S.graph.n ∧ z ∉ S.sites
  hZ1_miss_Og : ∀ z ∈ ext.Z_g.image ext.rc.emb.vEmb,
    z ∉ (T.outerSubgraph arcChoice ext.rc.Γ_g).verts
  hZ1_miss_rpen : ∀ z ∈ ext.Z_g.image ext.rc.emb.vEmb,
    z ∉ (C ⟨c + 1 + (p + 17), bandStep_rpen_lt hn hc_room⟩).verts ∧
    z ∉ (T.outerSubgraph arcChoice
      (T.fullTrace hR (hN.grounded ⟨c + 1 + (p + 17), bandStep_rpen_lt hn hc_room⟩)
        (hN.avoids_center ⟨c + 1 + (p + 17), bandStep_rpen_lt hn hc_room⟩))).verts
  hbx_Ω_inX : ∀ φ (k : Fin (8 * n)), 2 ≤ k.1 → k.1 ≤ 8 * n - 3 →
    ∀ v ∈ ((radX₀ φ (ext.sel φ k)).subpath 0 (ext.bX0 φ (ext.sel φ k))).verts, v ∈ ext.rc.Ω_g →
      v ∈ (rect φ).inX.map ext.rc.emb.vEmb
  hby_Ω_inY : ∀ φ (k : Fin (8 * n)), 2 ≤ k.1 → k.1 ≤ 8 * n - 3 →
    ∀ v ∈ ((radY₀ φ (ext.sel φ k)).subpath 0 (ext.bY0 φ (ext.sel φ k))).verts, v ∈ ext.rc.Ω_g →
      v ∈ (rect φ).inY.map ext.rc.emb.vEmb
  hfull_verts : ∀ φ (k : Fin (8 * n)) v,
    v ∈ ((((radX₀ φ (ext.sel φ k)).subpath 0 (ext.bX0 φ (ext.sel φ k))).append
      (ext.rc.emb.pushPath ((ext.st φ).rails k))).append
      ((radY₀ φ (ext.sel φ k)).subpath 0 (ext.bY0 φ (ext.sel φ k))).reverse).verts ↔
    v ∈ (P_paths φ (ext.sel φ k)).verts
  hbx_disj_self : ∀ φ (k : Fin (8 * n)),
    ∀ v ∈ ((radX₀ φ (ext.sel φ k)).subpath 0 (ext.bX0 φ (ext.sel φ k))).verts,
    v ∈ (ext.rc.emb.pushPath ((ext.st φ).rails k)).verts →
    v = (radX₀ φ (ext.sel φ k)).verts[ext.bX0 φ (ext.sel φ k)]'(Nat.lt_of_succ_lt
      (ext.hbX0 φ (ext.sel φ k)))
  hby_disj_self : ∀ φ (k : Fin (8 * n)),
    ∀ v ∈ ((radY₀ φ (ext.sel φ k)).subpath 0 (ext.bY0 φ (ext.sel φ k))).verts,
    v ∈ (ext.rc.emb.pushPath ((ext.st φ).rails k)).verts →
    v = (radY₀ φ (ext.sel φ k)).verts[ext.bY0 φ (ext.sel φ k)]'(Nat.lt_of_succ_lt
      (ext.hbY0 φ (ext.sel φ k)))
  hbx_E : ∀ φ (k : Fin (8 * n)), 2 ≤ k.1 → k.1 ≤ 8 * n - 3 →
    ∀ e ∈ ((radX₀ φ (ext.sel φ k)).subpath 0 (ext.bX0 φ (ext.sel φ k))).edges,
    e ∈ (T.outerSubgraph arcChoice ext.rc.Γ_g).edges ∨
      e ∈ ext.rc.emb.eEmb '' (rect φ).E_rect
  hby_E : ∀ φ (k : Fin (8 * n)), 2 ≤ k.1 → k.1 ≤ 8 * n - 3 →
    ∀ e ∈ ((radY₀ φ (ext.sel φ k)).subpath 0 (ext.bY0 φ (ext.sel φ k))).edges,
    e ∈ (T.outerSubgraph arcChoice ext.rc.Γ_g).edges ∨
      e ∈ ext.rc.emb.eEmb '' (rect φ).E_rect
  hrad_noZ_X : ∀ φ (k : Fin (8 * n)) (t : ℕ) (ht : t ≤ ext.bX0 φ (ext.sel φ k)),
    (radX₀ φ (ext.sel φ k)).verts[t]'(by have := ext.hbX0 φ (ext.sel φ k); omega) ∉
      ext.Z_g.image ext.rc.emb.vEmb
  hrad_noZ_Y : ∀ φ (k : Fin (8 * n)) (t : ℕ) (ht : t ≤ ext.bY0 φ (ext.sel φ k)),
    (radY₀ φ (ext.sel φ k)).verts[t]'(by have := ext.hbY0 φ (ext.sel φ k); omega) ∉
      ext.Z_g.image ext.rc.emb.vEmb
  hfull_miss_Z1 : ∀ φ (k : Fin (8 * n)), ∀ v ∈ (P_paths φ (ext.sel φ k)).verts,
    v ∉ ext.Z_g.image ext.rc.emb.vEmb
  hmid_verts_or : ∀ φ (m : Fin n),
    ∀ v ∈ (P_paths φ (ext.sel φ ⟨3 * n + 4 + m.1, by omega⟩)).verts,
      v ∈ (T.outerSubgraph arcChoice ext.rc.Γ_g).verts ∨ v ∈ ext.rc.emb.vEmb '' (rect φ).V_rect

end

end MinorDecomp
