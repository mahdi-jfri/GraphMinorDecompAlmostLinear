module

public import MinorDecomp.Nest.Lemma107PlanarCrop
import MinorDecomp.Wram.FastArithHook

/-!
# Restricting a band at a given cycle restriction

Lemma 10.7 (`lem:band-step`) of M. Hajiaghayi and M. JafariRaviz, *Graph Minor
Decomposition in Almost-Linear Time* (version of November 27, 2026) restricts the cylinder at the
cycle `C_g`, `g = c + L + 1`, and runs Lemma 10.6 on the restriction of each family. The program of
Lemma 10.7 makes this restriction itself. So here the restriction `rc` and the restriction points of
the radial paths are given, not chosen, and we derive what the letters need from them.

* `letterBandRings`: the cycles `C_{c+1}, …, C_{c+L}` of the restricted graph, the nest of Lemma
  10.6.
* `letterCropPath`, `letterCropTx`: a path of a family cut at the restriction points of its two
  radial paths and pulled back to the inner society, and the transaction of a family.
* `letterCropPoint`: the restriction point of a radial path, given as its last place on `Ω_g`, is
  the one of `cropOrthogonalRadialAtRing`. So it lies on `C_g`, before the end of the radial path.
* `letterCropPath_facts`: the facts on a restricted path (`cropLinkagePathAtRing` and
  `cropPath_isOrthogonalTransactionPath`) for given restriction points.
-/

namespace MinorDecomp

@[expose] public section

variable {S : Society} {R : Rendition} {T : TracedMap S R} {hR : R.IsRendition S}
  {arcChoice : Fin R.cells.length → Bool} {s : ℕ} {C : Fin s → Cycle} {hN : T.IsNest hR C}

/-- **The nest of Lemma 10.6 in the restriction of a band**: the cycles `C_{c+1}, …, C_{c+L}` of the
restriction at `C_g`, `g = c + L + 1`. -/
def letterBandRings {p n c : ℕ} (hn : 10 ≤ n) (hc_room : c + wallBandStepD p * n < s)
    (rc : RingCropData T hR arcChoice hN ⟨c + Wall.lemma106L p + 1, bandStep_g_lt hn hc_room⟩) :
    Fin (Wall.lemma106L p) → Cycle :=
  fun j => rc.C_sub ⟨c + 1 + j.1, by show c + 1 + j.1 < c + Wall.lemma106L p + 1; omega⟩

/-- The cycles `C_{c+1}, …, C_{c+L}` of the restriction form a nest of the restricted cylinder,
since all cycles of the restriction do. -/
theorem letterBandRings_isNest {p n c : ℕ} (hn : 10 ≤ n) (hc_room : c + wallBandStepD p * n < s)
    (rc : RingCropData T hR arcChoice hN ⟨c + Wall.lemma106L p + 1, bandStep_g_lt hn hc_room⟩) :
    rc.T_g.IsNest rc.hR_g (letterBandRings hn hc_room rc) :=
  ⟨fun _ => rc.hN_g.grounded _, fun _ => rc.hN_g.avoids_center _,
    fun i j hij => rc.hN_g.disjoint _ _ (fun h => hij (Fin.ext (by
      have := congrArg Fin.val h
      dsimp only at this
      omega))),
    fun _ => rc.hN_g.separates _,
    fun i j hij => rc.hN_g.nested _ _ (Fin.mk_lt_mk.mpr (by change i.1 < j.1 at hij; omega))⟩

/-- **A restricted path**: the path `P` from place `bX` to place `|P| - 1 - bY`, pulled back to the
inner society of the restriction `rc`. -/
def letterCropPath {g : Fin s} (rc : RingCropData T hR arcChoice hN g) (P : Path) (bX bY : ℕ) :
    Path :=
  pullPath rc.vInv rc.eInv (P.subpath bX (P.verts.length - 1 - bY))

/-- **The transaction of a family in the restricted graph**: its paths cut at the restriction points
of their radial paths, in order. -/
def letterCropTx {g : Fin s} (rc : RingCropData T hR arcChoice hN g) {mP : ℕ}
    (P_paths : Fin mP → Path) (bX0 bY0 : Fin mP → ℕ) : Transaction :=
  ⟨List.ofFn fun i => letterCropPath rc (P_paths i) (bX0 i) (bY0 i)⟩

/-- The transaction of a family has one path for each path of the family. -/
theorem letterCropTx_length {g : Fin s} (rc : RingCropData T hR arcChoice hN g) {mP : ℕ}
    (P_paths : Fin mP → Path) (bX0 bY0 : Fin mP → ℕ) :
    (letterCropTx rc P_paths bX0 bY0).paths.length = mP := by
  simp [letterCropTx]

/-- Path `i` of the transaction of a family is path `i` of the family, cut. -/
theorem letterCropTx_get {g : Fin s} (rc : RingCropData T hR arcChoice hN g) {mP : ℕ}
    (P_paths : Fin mP → Path) (bX0 bY0 : Fin mP → ℕ)
    (i : Fin (letterCropTx rc P_paths bX0 bY0).paths.length) :
    (letterCropTx rc P_paths bX0 bY0).paths[i] =
      letterCropPath rc (P_paths (Fin.cast (letterCropTx_length rc P_paths bX0 bY0) i))
        (bX0 (Fin.cast (letterCropTx_length rc P_paths bX0 bY0) i))
        (bY0 (Fin.cast (letterCropTx_length rc P_paths bX0 bY0) i)) := by
  rw [Fin.getElem_fin]
  simp only [letterCropTx, List.getElem_ofFn]
  rfl

/-- **The restriction point of a radial path.** Let `b` be the last place where an orthogonal radial
path `P` meets `Ω_g`, with `0 < g`. Then `b` is not the last place of `P`, the vertex at `b` lies on
`C_g`, and `P` meets no cycle `C_j`, `j < g`, up to `b`.

The restriction point of `cropOrthogonalRadialAtRing` is on `Ω_g` and is the last place of `P`
on `Ω_g`, so it is `b`. That theorem gives the last two facts. The last vertex of `P` is on
`C_0`, which is disjoint from `C_g` (`lemma_10_3_part1`). So `b` is not the last place. -/
theorem letterCropPoint (hCyl : R.IsCylindrical) (hs : 0 < s) (g : Fin s) (hg : 0 < g.1)
    (rc : RingCropData T hR arcChoice hN g) {P : Path}
    (hP : T.IsOrthogonal arcChoice hs
      (fun m => T.fullTrace hR (hN.grounded m) (hN.avoids_center m)) C P)
    {b : ℕ} (hb : b < P.verts.length) (hbΩ : P.verts[b]'hb ∈ rc.Ω_g)
    (hlast : ∀ k (hk : k < P.verts.length), b < k → P.verts[k]'hk ∉ rc.Ω_g) :
    b + 1 < P.verts.length ∧ P.verts[b]'hb ∈ (C g).verts ∧
      ∀ (j : Fin g.1), ∀ k (hk : k ≤ b),
        P.verts[k]'(by omega) ∉ (C ⟨j.1, lt_trans j.2 g.2⟩).verts := by
  obtain ⟨b', hb', hΩ', hCg', hsuf', _, hmiss', _⟩ :=
    cropOrthogonalRadialAtRing T hR hCyl arcChoice hs hN g hg rc hP
  have heq : b' = b := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact (hsuf' b hb hlt).2 hbΩ
    · exact hlast b' hb' hgt hΩ'
  subst heq
  refine ⟨?_, hCg', hmiss'⟩
  by_contra hge
  have hbeq : b' = P.verts.length - 1 := by omega
  have hl : P.verts[b']'hb = P.last := by
    unfold Path.last
    rw [List.getLastD_eq_getLast?, List.getLast?_eq_getElem?,
      List.getElem?_eq_getElem (by omega)]
    simp [hbeq]
  have hpart := T.lemma_10_3_part1 hR hCyl arcChoice hN (show (⟨0, hs⟩ : Fin s) < g from
    Fin.mk_lt_mk.mpr hg)
  exact Set.disjoint_left.mp hpart.1 (Or.inl hP.1.2.2.1) (Or.inr (hl ▸ hCg'))

/-- **The facts on a restricted path**. Take a path `P` of the linkage `L_crop`
that joins the radial paths `R_crop a` and `R_crop b`, and the last places `bX`, `bY` of these
radial paths on `Ω_g`. Then `P` is long enough to cut there, it starts with `R_crop a` up to `bX`
and ends with `R_crop b` up to `bY` read backwards, and the cut path `letterCropPath rc P bX bY` is
a path of the inner society with no inner society vertex, from the restriction point of `R_crop a`
to that of `R_crop b`. It is orthogonal to the cycles `C_{c+1}, …, C_{c+L}` of the restricted graph.

These are `cropLinkagePathAtRing` and `cropPath_isOrthogonalTransactionPath`, whose
hypotheses on the restriction points come from `letterCropPoint`. -/
theorem letterCropPath_facts (hCyl : R.IsCylindrical) (hs : 0 < s) {p n c : ℕ} (hn : 10 ≤ n)
    (hc_room : c + wallBandStepD p * n < s)
    (rc : RingCropData T hR arcChoice hN ⟨c + Wall.lemma106L p + 1, bandStep_g_lt hn hc_room⟩)
    {kR : ℕ} {L_crop : List Path} {R_crop : Fin kR → Path}
    (hL_path : ∀ q ∈ L_crop, q.IsPathIn S.graph {v | v < S.graph.n} {e | e < S.graph.m})
    (hL_disj : ∀ i j : Fin L_crop.length, i ≠ j →
      Disjoint {v | v ∈ L_crop[i].verts} {v | v ∈ L_crop[j].verts})
    (hR_orth : ∀ r : Fin kR, T.IsOrthogonal arcChoice hs
      (fun m => T.fullTrace hR (hN.grounded m) (hN.avoids_center m)) C (R_crop r))
    (hR_disj : ∀ r₁ r₂ : Fin kR, r₁ ≠ r₂ →
      Disjoint {v | v ∈ (R_crop r₁).verts} {v | v ∈ (R_crop r₂).verts})
    (hcot : IsCoterminal L_crop (List.ofFn R_crop)
      (T.outerSubgraph arcChoice
        (T.fullTrace hR (hN.grounded ⟨c, bandStep_c_lt hn hc_room⟩)
          (hN.avoids_center ⟨c, bandStep_c_lt hn hc_room⟩))))
    {P radX radY : Path} (hPL : P ∈ L_crop) {a b : Fin kR} (hab : a ≠ b)
    (hRa : R_crop a = radX) (hRb : R_crop b = radY)
    (hPf : P.first = radX.first) (hPl : P.last = radY.first)
    {bX bY : ℕ} (hbX : bX < radX.verts.length) (hbY : bY < radY.verts.length)
    (hbX_Ω : radX.verts[bX]'hbX ∈ rc.Ω_g) (hbY_Ω : radY.verts[bY]'hbY ∈ rc.Ω_g)
    (hbX_last : ∀ k (hk : k < radX.verts.length), bX < k → radX.verts[k]'hk ∉ rc.Ω_g)
    (hbY_last : ∀ k (hk : k < radY.verts.length), bY < k → radY.verts[k]'hk ∉ rc.Ω_g) :
    bX + bY + 1 < P.verts.length ∧
    (∀ m (hm : m ≤ bX), ∃ hqm : m < P.verts.length, P.verts[m]'hqm = radX.verts[m]'(by omega)) ∧
    (∀ m (hm : m ≤ bY), ∃ hqm : m < P.verts.length,
      P.verts[P.verts.length - 1 - m]'(by omega) = radY.verts[m]'(by omega)) ∧
    (letterCropPath rc P bX bY).IsPathIn rc.S_g.graph {v | v < rc.S_g.graph.n}
      {e | e < rc.S_g.graph.m} ∧
    (∀ v ∈ (letterCropPath rc P bX bY).inner, v ∉ rc.S_g.sites) ∧
    rc.emb.vEmb (letterCropPath rc P bX bY).first = radX.verts[bX]'hbX ∧
    rc.emb.vEmb (letterCropPath rc P bX bY).last = radY.verts[bY]'hbY ∧
    rc.emb.pushPath (letterCropPath rc P bX bY) = P.subpath bX (P.verts.length - 1 - bY) ∧
    Wall.IsOrthogonalTransactionPath rc.T_g rc.hR_g rc.arcChoice_g (by simp [Wall.lemma106L])
      (letterBandRings_isNest hn hc_room rc) (letterCropPath rc P bX bY) := by
  subst hRa hRb
  have hg : 0 < c + Wall.lemma106L p + 1 := by omega
  obtain ⟨-, hX_Cg, hX_miss⟩ := letterCropPoint hCyl hs _ hg rc (hR_orth a) hbX hbX_Ω hbX_last
  obtain ⟨-, hY_Cg, hY_miss⟩ := letterCropPoint hCyl hs _ hg rc (hR_orth b) hbY hbY_Ω hbY_last
  have hcr := cropLinkagePathAtRing T hR hCyl arcChoice hs hN _
    (show c < c + Wall.lemma106L p + 1 by omega) rc R_crop hR_orth hR_disj hL_path hL_disj hcot
    hab hPL hPf hPl hbX hbY hX_Cg hY_Cg hbX_Ω hbY_Ω hbX_last hbY_last
  have horth := cropPath_isOrthogonalTransactionPath T hR hCyl arcChoice hs hN
    (L := Wall.lemma106L p) (by simp [Wall.lemma106L]) _
    (show c + 1 + Wall.lemma106L p ≤ c + Wall.lemma106L p + 1 by omega) rc
    (letterBandRings hn hc_room rc) (fun _ => rfl) (letterBandRings_isNest hn hc_room rc)
    R_crop hR_orth hR_disj hL_path hcot hab hPL hPf hPl hbX hbY hX_Cg hY_Cg hbX_Ω hbY_Ω
    hbX_last hbY_last hX_miss hY_miss hcr.1 hcr.2.2.2.2.2.1 hcr.2.2.2.2.2.2.1
    hcr.2.2.2.2.2.2.2.2.2
  exact ⟨hcr.1, hcr.2.1, hcr.2.2.2.1, hcr.2.2.2.2.2.1, hcr.2.2.2.2.2.2.1,
    hcr.2.2.2.2.2.2.2.1, hcr.2.2.2.2.2.2.2.2.1, hcr.2.2.2.2.2.2.2.2.2, horth⟩

end

end MinorDecomp
