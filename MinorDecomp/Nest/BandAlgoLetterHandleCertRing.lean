/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MinorDecomp.Nest.BandAlgoLetterHandleCertAnnulus
public import MinorDecomp.Nest.BandAlgoLetterHandleDet
public import MinorDecomp.Nest.Lemma107LetterCrop
import all MinorDecomp.Nest.InnerCrop
import all MinorDecomp.Nest.InnerCropRing
import all MinorDecomp.Nest.Claim10A
import MinorDecomp.Nest.Orientation
import Mathlib.Data.List.FinRange
import Mathlib.Data.List.GetD
import MinorDecomp.Wram.FastArithHook

/-!
# The computed restriction at `C_g` is a restriction of the cylinder

The letter programs of Lemma 10.7 restrict the cylinder at the cycle `C_g` (`letterRingCropDet`):
they trace `C_g`, turn the trace so that the restriction points of the radial paths `0`, `r - 1` and
`r` come in this order along it, and then cut the map, the graph and the cells along it. Here we
show that the result is a restriction of the cylinder in the sense of nest (`RingCropData`): the
masks, the tables, the outer annulus and the inner society are those of a restriction `rc`
(`letterRingCropDet_cert`).

The proof follows the computation.

1. The traced cycle is the full trace `F_g` of `C_g` (`traceCycleDet_eq_fullTrace`), and its
   labels are those of `Ω_g`, read forwards when `F_g` is positively oriented and backwards
   otherwise.
2. So the mask of `Ω_g` and the restriction points are the same for both readings. The restriction
   points are the last places of the radial paths on `Ω_g` (`letterRing_lastIdx`).
3. The order test holds exactly when `F_g` is positively oriented. One way is the order of the
   restriction points on `Ω_g`, which is a hypothesis (`hord`): it depends on the letter. The other
   way is that reading a list backwards reverses the order of two of its elements after a third
   (`idxOf_rotate_reverse_gt`).
4. So the turned trace, aligned to the inner side, is the positive trace aligned to the inner
   side, and every later field is the one of the planar restriction (`cropAtRing_of_parts`), with
   the outer annulus of `buildOuterAnnulus_det`.

Nothing here depends on the letter except the hypothesis `hord`.
-/

namespace MinorDecomp.LetterKind

open MinorDecomp MinorDecomp.Nest MinorDecomp.Wall MinorDecomp.Wram

public section

/-! ## 1. The restriction points -/

/-- The restriction point of radial path `k`: its last vertex on the list `Ω`. -/
@[expose] def letterRingPt (idx : Lemma107Idx) (Ω : List ℕ) (k : ℕ) : ℕ :=
  (lhRay idx k).verts.getD (lastIdxInMask (markListMask idx.S.graph.n Ω) (lhRay idx k).verts) 0

/-- Radial path `k` of the cylinder, for `k < K`. -/
theorem lhRay_of_lt (idx : Lemma107Idx) {k : ℕ} (hk : k < idx.K) : lhRay idx k = idx.P ⟨k, hk⟩ :=
  dite_eq_left hk

/-- **The restriction point of an orthogonal path is its last vertex on `Ω_g`.** The index
`lastIdxInMask` of the mask of `Ω_g` is the place `b` of `cropOrthogonalRadialAtRing`: the
vertex at `b` lies on `Ω_g` and no later vertex does. -/
theorem letterRing_lastIdx {S : Society} {R : Rendition} (T : TracedMap S R)
    (hR : R.IsRendition S) (hCyl : R.IsCylindrical) (arcChoice : Fin R.cells.length → Bool)
    {s : ℕ} (hs : 0 < s) {C : Fin s → Cycle} (hN : T.IsNest hR C) (g : Fin s) (hg_pos : 0 < g.1)
    (rc : RingCropData T hR arcChoice hN g) {Q : Path}
    (hQ : T.IsOrthogonal arcChoice hs
      (fun m => T.fullTrace hR (hN.grounded m) (hN.avoids_center m)) C Q) :
    lastIdxInMask (markListMask S.graph.n rc.Ω_g) Q.verts < Q.verts.length ∧
      ∃ hb : lastIdxInMask (markListMask S.graph.n rc.Ω_g) Q.verts < Q.verts.length,
        Q.verts[lastIdxInMask (markListMask S.graph.n rc.Ω_g) Q.verts]'hb ∈ rc.Ω_g ∧
        ∀ k (hk : k < Q.verts.length), lastIdxInMask (markListMask S.graph.n rc.Ω_g) Q.verts < k →
          Q.verts[k]'hk ∉ rc.Ω_g := by
  obtain ⟨b_max, hb_lt, hb_Ω, _, hb_after, _⟩ :=
    cropOrthogonalRadialAtRing T hR hCyl arcChoice hs hN g hg_pos rc hQ
  have hv_lt : ∀ k (hk : k < Q.verts.length), Q.verts[k]'hk < S.graph.n := fun k hk =>
    hQ.1.1.2.2.2.1 _ (List.getElem_mem hk)
  have hmask_iff : ∀ k (hk : k < Q.verts.length),
      (markListMask S.graph.n rc.Ω_g).getD (Q.verts[k]'hk) 0 ≠ 0 ↔ Q.verts[k]'hk ∈ rc.Ω_g :=
    fun k hk => markListMask_getD_ne_zero S.graph.n rc.Ω_g (hv_lt k hk)
  have heq : lastIdxInMask (markListMask S.graph.n rc.Ω_g) Q.verts = b_max :=
    lastIdxInMask_eq_unique _ Q.verts hb_lt ((hmask_iff b_max hb_lt).mpr hb_Ω)
      (fun k hk hgt => Classical.byContradiction fun hnz =>
        (hb_after k hk hgt).2 ((hmask_iff k hk).mp hnz))
  rw [heq]
  exact ⟨hb_lt, hb_lt, hb_Ω, fun k hk hgt => (hb_after k hk hgt).2⟩

/-- Aligning a cycle to one side and then to another is aligning it to the second side. Each
flag `c` of the cycle and its partner `t2 c` lie on the two sides of the cycle, so both lists hold
the one of the two that lies on the side of the second face. -/
theorem alignCycleToSide_twice {M : Map} (hM : M.IsClosed) (hχ : M.eulerChar = 2)
    {C : List (Fin M.F)} (hC : M.IsCycle C) (f₁ f₂ : Fin M.F) :
    M.alignCycleToSide (M.alignCycleToSide C f₁) f₂ = M.alignCycleToSide C f₂ := by
  classical
  obtain ⟨_, hsep, hcov⟩ := M.cycle_two_sides hM hχ hC
  have hsfs := fun z => M.alignCycleToSide_sameFaceSide_iff C f₁ f₂ z
  rw [Map.alignCycleToSide.eq_1 M (M.alignCycleToSide C f₁) f₂]
  simp only [hsfs]
  rw [Map.alignCycleToSide.eq_1 M C f₁, List.map_map, Map.alignCycleToSide.eq_1 M C f₂]
  apply List.map_congr_left
  intro c hc
  dsimp only [Function.comp_apply]
  by_cases h1 : M.SameFaceSide C f₁ c
  · rw [ite_eq_left h1]
  · rw [ite_eq_right h1, hM.t2_t2]
    rcases hcov c hc f₂ with ha | hb
    · have hnot : ¬ M.SameFaceSide C f₂ (M.t2 c) := fun h =>
        hsep c hc (Relation.EqvGen.trans _ _ _ ha.symm h)
      rw [ite_eq_right hnot, ite_eq_left ha]
    · have hnot : ¬ M.SameFaceSide C f₂ c := fun h =>
        hsep c hc (Relation.EqvGen.trans _ _ _ h.symm hb)
      rw [ite_eq_left hb, ite_eq_right hnot]

/-! ## 2. The fields of the computed restriction -/

/-- **What the restriction at `C_g` is, once its first steps are known.** The computed restriction
is the structure below when the traced cycles of `C_g` and `C_{c+1}`, the side masks, the mask of
`Ω_g`, the restriction indices, the three restriction points, the turned trace and the labels `Ω_g`
are given by the equations. -/
private lemma letterRingCropDet_fields (idx : Lemma107Idx) (nRays : ℕ)
    (F_g F_r0 : List (Fin idx.T.map.F)) (sideIn sideOut omMask Ω_g b0 : List ℕ)
    (x0 xa xb : ℕ) (Γ_dir : List (Fin idx.T.map.F))
    (hraw : lcFlagsFin idx.T.map (traceCycleDet (lhRing idx (idx.c + Wall.lemma106L idx.p + 1))
        (lcIsNodeFn idx.T.map idx.S.graph.n) (lcEdgeCellFn idx.R.cells idx.S.graph.m)
        (fun k a b => if hk : k < idx.R.cells.length then
          if hc : k = idx.R.center then 0 else ((idx.T.cellData ⟨k, hk⟩ hc).chord a b).1
          else 0)) = F_g)
    (hrawR0 : lcFlagsFin idx.T.map (traceCycleDet (lhRing idx (idx.c + 1))
        (lcIsNodeFn idx.T.map idx.S.graph.n) (lcEdgeCellFn idx.R.cells idx.S.graph.m)
        (fun k a b => if hk : k < idx.R.cells.length then
          if hc : k = idx.R.center then 0 else ((idx.T.cellData ⟨k, hk⟩ hc).chord a b).1
          else 0)) = F_r0)
    (hsideIn : lcSideMaskDet idx.T.map.toMap F_g idx.T.centerFlag = sideIn)
    (hsideOut : lcSideMaskDet idx.T.map.toMap F_g idx.T.outerFlag = sideOut)
    (hom : markListMask idx.S.graph.n (F_g.map fun z => idx.T.map.labN z.1 - 1) = omMask)
    (hb0 : (List.range nRays).map (fun k => lastIdxInMask omMask (lhRay idx k).verts) = b0)
    (hx0 : (lhRay idx 0).verts.getD (b0.getD 0 0) 0 = x0)
    (hxa : (lhRay idx (idx.r - 1)).verts.getD (b0.getD (idx.r - 1) 0) 0 = xa)
    (hxb : (lhRay idx idx.r).verts.getD (b0.getD idx.r 0) 0 = xb)
    (hdir : (if ((F_g.map fun z => idx.T.map.labN z.1 - 1).rotate
          ((F_g.map fun z => idx.T.map.labN z.1 - 1).idxOf x0)).idxOf xa <
        ((F_g.map fun z => idx.T.map.labN z.1 - 1).rotate
          ((F_g.map fun z => idx.T.map.labN z.1 - 1).idxOf x0)).idxOf xb then F_g
        else idx.T.map.toMap.reverseCycle F_g) = Γ_dir)
    (hΩ : (alignCycleBySideDet idx.T.map.toMap Γ_dir sideIn).map
        (fun z => idx.T.map.labN z.1 - 1) = Ω_g) :
    let G := idx.S.graph
    let M := idx.T.map
    let shrunkFlags := List.ofFn fun i : Fin idx.R.cells.length =>
      (idx.T.shrunkFace idx.arcChoice i).1
    let labCodes := List.ofFn fun z : Fin M.F => labCode (M.lab z)
    let Γ_g_fin := alignCycleBySideDet M.toMap Γ_dir sideIn
    let vMask_g := innerSideVertMask G.n idx.R.cells shrunkFlags labCodes Ω_g sideIn
    let eMask_g := innerSideEdgeMask G.m idx.R.cells shrunkFlags sideIn
    let keptV := ascCompactList G.n vMask_g
    let keptE := ascCompactList G.m eMask_g
    let vInv := ascInvTable G.n keptV
    let eInv := ascInvTable G.m keptE
    let sideInR0 := lcSideMaskDet M.toMap F_r0 idx.T.centerFlag
    let Ω_r0 := (alignCycleBySideDet M.toMap F_r0 sideInR0).map fun z => M.labN z.1 - 1
    let mCI0Old := closedInnerVertMask G.n
      (innerSideVertMask G.n idx.R.cells shrunkFlags labCodes Ω_r0 sideInR0)
      (lhRing idx (idx.c + 1)).verts
    letterRingCropDet idx nRays = {
      g := idx.c + Wall.lemma106L idx.p + 1
      Γ_gFlags := Γ_g_fin.map Fin.val
      Ω_g := Ω_g, omMask := omMask
      sideIn_g := sideIn, sideOut_g := sideOut
      vMask_g := vMask_g, eMask_g := eMask_g, mCI0Old := mCI0Old
      M_out := cropOuterMapDet M Γ_g_fin sideOut
      outer_out := (keptFlagsBySide M.toMap sideOut).idxOf idx.T.outerFlag
      hole_out := (keptFlagsBySide M.toMap sideOut).idxOf
        (M.t2 ((alignCycleBySide M.toMap Γ_g_fin sideOut).getD 0 idx.T.outerFlag))
      outerCells := cropOuterCellsDet idx.R.cells shrunkFlags M.toMap sideOut
      M_in := cropInnerMapDet M Γ_g_fin sideIn
      S_g := compactSocietyDet G vMask_g eMask_g Ω_g
      keptV := keptV, keptE := keptE, vInv := vInv, eInv := eInv
      innerCells := cropInnerCellsDet idx.R.cells idx.R.center shrunkFlags M.toMap sideIn vInv eInv
      b0 := b0, mCI0 := pullVertMask keptV mCI0Old } := by
  subst hΩ hdir hxb hxa hx0 hb0 hom hsideOut hsideIn hrawR0 hraw
  rfl

/-! ## 3. The certificate -/

/-- **The computed restriction at `C_g` is a restriction of the cylinder.** A restriction `rc` of
nest at the cycle `C_g` (with the facts on the outer annulus that `cropAtRing_of_parts` gives), such
that every field of `letterRingCropDet idx nRays` is the matching object of `rc`: the labels `Ω_g`,
the outer annulus, the inner society with its tables, the masks of the inner part, the restriction
indices of the radial paths (the last places on `Ω_g`), and the mask of the inner part of the first
inner cycle. -/
structure LetterRingCropCert (idx : Lemma107Idx) (hn : 10 ≤ idx.n)
    (hc_room : idx.c + wallBandStepD idx.p * idx.n < idx.s) (nRays : ℕ) where
  rc : RingCropData idx.T idx.hR idx.arcChoice idx.hN
    ⟨idx.c + Wall.lemma106L idx.p + 1, bandStep_g_lt hn hc_room⟩
  hM_out_node : ∀ v ∈ (idx.T.outerSubgraph idx.arcChoice rc.Γ_g).verts,
    rc.M_out.IsNode v ↔ idx.R.map.IsNode v
  hrings : RingCropOuterRings idx.T idx.hR idx.arcChoice idx.hN
    ⟨idx.c + Wall.lemma106L idx.p + 1, bandStep_g_lt hn hc_room⟩ rc
  hg_eq : (letterRingCropDet idx nRays).g = idx.c + Wall.lemma106L idx.p + 1
  hΩ_eq : (letterRingCropDet idx nRays).Ω_g = rc.Ω_g
  homMask_eq : (letterRingCropDet idx nRays).omMask = markListMask idx.S.graph.n rc.Ω_g
  hb0_eq : ∀ k < nRays, (letterRingCropDet idx nRays).b0.getD k 0 =
    lastIdxInMask (markListMask idx.S.graph.n rc.Ω_g) (lhRay idx k).verts
  hM_out_eq : (letterRingCropDet idx nRays).M_out = rc.M_out
  houter_out_eq : (letterRingCropDet idx nRays).outer_out = rc.outer_out.1
  hhole_out_eq : (letterRingCropDet idx nRays).hole_out = rc.hole_out.1
  houterCells_eq : (letterRingCropDet idx nRays).outerCells = rc.outerCells
  hS_g_eq : (letterRingCropDet idx nRays).S_g = rc.S_g
  hkeptV_getD : ∀ u < rc.S_g.graph.n, (letterRingCropDet idx nRays).keptV.getD u 0 = rc.emb.vEmb u
  hkeptE_getD : ∀ i < rc.S_g.graph.m, (letterRingCropDet idx nRays).keptE.getD i 0 = rc.emb.eEmb i
  hvInv_getD : ∀ v < idx.S.graph.n, (letterRingCropDet idx nRays).vInv.getD v 0 = rc.vInv v
  heInv_getD : ∀ e < idx.S.graph.m, (letterRingCropDet idx nRays).eInv.getD e 0 = rc.eInv e
  hvMask_len : (letterRingCropDet idx nRays).vMask_g.length = idx.S.graph.n
  hvMask_iff : ∀ v < idx.S.graph.n, (letterRingCropDet idx nRays).vMask_g.getD v 0 ≠ 0 ↔
    v ∈ (idx.T.innerSubgraph idx.arcChoice rc.Γ_g).verts
  heMask_len : (letterRingCropDet idx nRays).eMask_g.length = idx.S.graph.m
  heMask_iff : ∀ e < idx.S.graph.m, (letterRingCropDet idx nRays).eMask_g.getD e 0 ≠ 0 ↔
    e ∈ (idx.T.innerSubgraph idx.arcChoice rc.Γ_g).edges
  hmCI0_len : (letterRingCropDet idx nRays).mCI0.length = rc.S_g.graph.n
  hmCI0_iff : ∀ u < rc.S_g.graph.n, (letterRingCropDet idx nRays).mCI0.getD u 0 ≠ 0 ↔
    u ∈ (rc.T_g.innerSubgraph rc.arcChoice_g (rc.T_g.fullTrace rc.hR_g
      ((letterBandRings_isNest hn hc_room rc).grounded ⟨0, by simp [Wall.lemma106L]⟩)
      ((letterBandRings_isNest hn hc_room rc).avoids_center ⟨0, by simp [Wall.lemma106L]⟩))).verts ∨
    u ∈ (letterBandRings hn hc_room rc ⟨0, by simp [Wall.lemma106L]⟩).verts

set_option maxHeartbeats 1600000 in
/-- **The computed restriction at `C_g` is a restriction of the cylinder**, for any letter with
`nRays` block radial paths, once the restriction points of the radial paths `0`, `r - 1` and `r`
come in this order along the positive trace of `C_g` (`hord`, which depends on the letter). See the
module docstring for the steps. -/
theorem letterRingCropDet_cert (idx : Lemma107Idx) (hn : 10 ≤ idx.n) (hCyl : idx.R.IsCylindrical)
    (hs : 0 < idx.s) (hc_room : idx.c + wallBandStepD idx.p * idx.n < idx.s)
    (hP : idx.T.IsRays idx.hR idx.arcChoice idx.hN hs idx.P)
    {nRays : ℕ} (hnR : nRays ≤ idx.K) (hr2 : 2 ≤ idx.r) (hrn : idx.r < nRays)
    (hord : ∀ rc : RingCropData idx.T idx.hR idx.arcChoice idx.hN
        ⟨idx.c + Wall.lemma106L idx.p + 1, bandStep_g_lt hn hc_room⟩,
      (rc.Ω_g.rotate (rc.Ω_g.idxOf (letterRingPt idx rc.Ω_g 0))).idxOf
          (letterRingPt idx rc.Ω_g (idx.r - 1)) <
        (rc.Ω_g.rotate (rc.Ω_g.idxOf (letterRingPt idx rc.Ω_g 0))).idxOf
          (letterRingPt idx rc.Ω_g idx.r)) :
    Nonempty (LetterRingCropCert idx hn hc_room nRays) := by
  classical
  let G := idx.S.graph; let T := idx.T; let M := T.map
  let g_fin : Fin idx.s := ⟨idx.c + Wall.lemma106L idx.p + 1, bandStep_g_lt hn hc_room⟩
  have hg_lt : idx.c + Wall.lemma106L idx.p + 1 < idx.s := g_fin.2
  have hr0_lt : idx.c + 1 < idx.s := lt_of_le_of_lt (by wr_omega) hg_lt
  let r0_fin : Fin idx.s := ⟨idx.c + 1, hr0_lt⟩
  let F_g := T.fullTrace idx.hR (idx.hN.grounded g_fin) (idx.hN.avoids_center g_fin)
  let Γ_g := T.posTrace F_g
  have hFg_cyc : M.IsCycle F_g :=
    T.fullTrace_isCycle idx.hR (idx.hN.grounded g_fin) (idx.hN.avoids_center g_fin)
  have hΓg_cyc : M.IsCycle Γ_g := (onDiskSide_or_onOuterSide_posTrace T idx.hR idx.hN g_fin).1
  obtain ⟨Ω_g, hΩ_labs, hΩ_cyc⟩ := T.posTrace_fullTrace_verts_cyclicSublist idx.hR
    (idx.hN.grounded g_fin) (idx.hN.avoids_center g_fin)
  have hΩ_nd : Ω_g.Nodup :=
    hΩ_cyc.nodup (T.orientedVerts_nodup idx.hR (idx.hN.grounded g_fin) (idx.hN.avoids_center g_fin))
  have hΩ_track : ∀ v, v ∈ Ω_g ↔ v ∈ T.trackNodes Γ_g := fun v => by
    constructor
    · intro hv
      obtain ⟨c, hc, hlc⟩ := List.mem_map.mp (hΩ_labs ▸ List.mem_map_of_mem hv)
      exact ⟨c, hc, hlc⟩
    · rintro ⟨c, hc, hlc⟩
      obtain ⟨u, hu, hu_eq⟩ := List.mem_map.mp (hΩ_labs ▸ List.mem_map.mpr ⟨c, hc, hlc⟩)
      exact (Option.some.inj hu_eq) ▸ hu
  -- The restriction `rc`, on the computed outer annulus and the compacted inner society.
  let sideIn := lcSideMaskDet M.toMap Γ_g T.centerFlag
  let sideOut := lcSideMaskDet M.toMap Γ_g T.outerFlag
  have hsideIn : ∀ z : Fin M.F, sideIn.getD z.1 0 = 1 ↔ M.toMap.SameFaceSide Γ_g T.centerFlag z :=
    lcSideMaskDet_getD_eq_one M.toMap Γ_g T.centerFlag
  have hsideIn_disk : ∀ z : Fin M.F, sideIn.getD z.1 0 = 1 ↔ T.onDiskSide Γ_g z := fun z =>
    (hsideIn z).trans ⟨fun h => h.symm, fun h => h.symm⟩
  obtain ⟨out_det, hout_det_M, hout_det_outer, hout_det_hole, hout_det_cells⟩ :=
    buildOuterAnnulus_det T idx.hR hCyl idx.arcChoice idx.hN g_fin Ω_g hΩ_labs
  let shrunkFlags := List.ofFn fun i : Fin idx.R.cells.length => (T.shrunkFace idx.arcChoice i).1
  let labCodes := List.ofFn fun z : Fin M.F => labCode (M.lab z)
  let vMask_g := innerSideVertMask G.n idx.R.cells shrunkFlags labCodes Ω_g sideIn
  let eMask_g := innerSideEdgeMask G.m idx.R.cells shrunkFlags sideIn
  have hvMask_iff : ∀ v < G.n, vMask_g.getD v 0 ≠ 0 ↔
      v ∈ (T.innerSubgraph idx.arcChoice Γ_g).verts := by
    intro v hv
    have h := (innerSideVertMask_iff T idx.arcChoice hΩ_track hsideIn_disk).2 v hv
    simpa [vMask_g, shrunkFlags, labCodes, G] using h
  have heMask_iff : ∀ e < G.m, eMask_g.getD e 0 ≠ 0 ↔
      e ∈ (T.innerSubgraph idx.arcChoice Γ_g).edges := by
    intro e he
    have h := (innerSideEdgeMask_iff T idx.arcChoice hsideIn_disk).2 e he
    simpa [eMask_g, shrunkFlags, G] using h
  have hIg_sub : (T.innerSubgraph idx.arcChoice Γ_g).IsSubgraphOf G :=
    (T.inner_outer_partition idx.hR hCyl idx.arcChoice hΓg_cyc
      (onDiskSide_or_onOuterSide_posTrace T idx.hR idx.hN g_fin).2.1).1
  have hΩ_in_Ig : ∀ v ∈ Ω_g, v ∈ (T.innerSubgraph idx.arcChoice Γ_g).verts := fun v hv =>
    Or.inl (Or.inl ((hΩ_track v).mp hv))
  let res_emb := (T.innerSubgraph idx.arcChoice Γ_g).toSocietyEmbed G hIg_sub Ω_g hΩ_nd hΩ_in_Ig
  have hcomp := compactSocietyDet_eq_toSocietyEmbed hIg_sub hΩ_nd hΩ_in_Ig hvMask_iff heMask_iff
  let φ_in_det := peelMapDetIso T.valid T.sphere hΓg_cyc T.centerFlag sideIn hsideIn
  have hD_S_eq : compactSocietyDet G vMask_g eMask_g Ω_g = res_emb.1 := hcomp.1
  let D_in : InnerSocData T idx.hR idx.arcChoice idx.hN g_fin Ω_g :=
    buildInnerSoc_of_parts T idx.hR hCyl idx.arcChoice idx.hN g_fin Ω_g hΩ_labs
      res_emb.1 res_emb.2.2.2.1 res_emb.2.1 res_emb.2.2.1.1 res_emb.2.2.1.2
      res_emb.2.2.2.2.1 res_emb.2.2.2.2.2.1 res_emb.2.2.2.2.2.2.1 res_emb.2.2.2.2.2.2.2
      hΓg_cyc φ_in_det.symm
  let IT := buildInnerTraced T idx.hR idx.arcChoice idx.hN g_fin D_in
  let rc := cropAtRing_of_parts T idx.hR hCyl idx.arcChoice idx.hN g_fin Ω_g
    hΩ_labs hΩ_cyc hΩ_nd hΩ_track out_det D_in IT
  have hrc_fields := cropAtRing_of_parts_fields T idx.hR hCyl idx.arcChoice idx.hN g_fin Ω_g
    hΩ_labs hΩ_cyc hΩ_nd hΩ_track out_det D_in IT
  -- The restriction points: the last places of the radial paths on `Ω_g`.
  let omMask := markListMask G.n Ω_g
  have hg_pos : 0 < g_fin.1 := by dsimp only [g_fin]; wr_omega
  have hray : ∀ k (hk : k < idx.K), lhRay idx k = idx.P ⟨k, hk⟩ := fun k hk => lhRay_of_lt idx hk
  have hpt_spec : ∀ k (hk : k < idx.K),
      ∃ hb : lastIdxInMask omMask (lhRay idx k).verts < (lhRay idx k).verts.length,
        letterRingPt idx Ω_g k = (lhRay idx k).verts[lastIdxInMask omMask (lhRay idx k).verts]'hb ∧
        (lhRay idx k).verts[lastIdxInMask omMask (lhRay idx k).verts]'hb ∈ Ω_g := by
    intro k hk
    have hQ : T.IsOrthogonal idx.arcChoice hs
        (fun m => T.fullTrace idx.hR (idx.hN.grounded m) (idx.hN.avoids_center m)) idx.C
        (lhRay idx k) := by rw [hray k hk]; exact hP.1 _
    obtain ⟨-, hb, hbΩ, -⟩ :=
      letterRing_lastIdx T idx.hR hCyl idx.arcChoice hs idx.hN g_fin hg_pos rc hQ
    exact ⟨hb, List.getD_eq_getElem _ _ hb, hbΩ⟩
  have hrK : idx.r < idx.K := lt_of_lt_of_le hrn hnR
  have hpt_mem : ∀ k, k < idx.K → letterRingPt idx Ω_g k ∈ Ω_g ∧
      letterRingPt idx Ω_g k ∈ (lhRay idx k).verts := fun k hk => by
    obtain ⟨hb, heq, hmem⟩ := hpt_spec k hk
    exact ⟨heq ▸ hmem, heq ▸ List.getElem_mem hb⟩
  let x0 := letterRingPt idx Ω_g 0
  let xa := letterRingPt idx Ω_g (idx.r - 1)
  let xb := letterRingPt idx Ω_g idx.r
  have hx0Ω := (hpt_mem 0 (by wr_omega)).1
  have hxaΩ := (hpt_mem (idx.r - 1) (by wr_omega)).1
  have hxbΩ := (hpt_mem idx.r hrK).1
  have hxa_ne : xa ≠ x0 := by
    intro heq
    have h1 := (hpt_mem (idx.r - 1) (by wr_omega)).2
    have h0 := (hpt_mem 0 (by wr_omega)).2
    rw [hray _ (by wr_omega)] at h1
    rw [hray _ (by wr_omega)] at h0
    have hne : (⟨idx.r - 1, by wr_omega⟩ : Fin idx.K) ≠ ⟨0, by wr_omega⟩ := fun h => by
      have := congrArg Fin.val h; dsimp at this; wr_omega
    exact Set.disjoint_left.mp (hP.2.1 _ _ hne) h1 (by change xa ∈ _; rw [heq]; exact h0)
  -- 1. The traced cycle and its labels.
  let chordT (k a b : ℕ) : ℕ :=
    if hk : k < idx.R.cells.length then
      if hc' : k = idx.R.center then 0 else ((T.cellData ⟨k, hk⟩ hc').chord a b).1
    else 0
  have hrawFin : lcFlagsFin M (traceCycleDet (lhRing idx (idx.c + Wall.lemma106L idx.p + 1))
      (lcIsNodeFn M G.n) (lcEdgeCellFn idx.R.cells G.m) chordT) = F_g := by
    rw [lhRing, dite_eq_left hg_lt]
    exact traceCycleDet_eq_fullTrace T idx.hR (idx.hN.grounded g_fin) (idx.hN.avoids_center g_fin)
  have hsideIn_raw : lcSideMaskDet M.toMap F_g T.centerFlag = sideIn := by
    apply List.ext_getElem (by simp [lcSideMaskDet, sideIn])
    intro i h1 h2
    have hi : i < M.F := by simpa [lcSideMaskDet] using h1
    simp only [lcSideMaskDet, sideIn, List.getElem_ofFn]
    have hiff : M.toMap.SameFaceSide F_g T.centerFlag ⟨i, hi⟩ ↔
        M.toMap.SameFaceSide Γ_g T.centerFlag ⟨i, hi⟩ :=
      ⟨fun h => ((T.posTrace_sameFaceSide_iff F_g ⟨i, hi⟩ T.centerFlag).mpr h.symm).symm,
       fun h => ((T.posTrace_sameFaceSide_iff F_g ⟨i, hi⟩ T.centerFlag).mp h.symm).symm⟩
    simp [hiff]
  have hsideOut_raw : lcSideMaskDet M.toMap F_g T.outerFlag = sideOut := by
    apply List.ext_getElem (by simp [lcSideMaskDet, sideOut])
    intro i h1 h2
    have hi : i < M.F := by simpa [lcSideMaskDet] using h1
    simp only [lcSideMaskDet, sideOut, List.getElem_ofFn]
    have hiff : M.toMap.SameFaceSide F_g T.outerFlag ⟨i, hi⟩ ↔
        M.toMap.SameFaceSide Γ_g T.outerFlag ⟨i, hi⟩ :=
      ⟨fun h => ((T.posTrace_sameFaceSide_iff F_g ⟨i, hi⟩ T.outerFlag).mpr h.symm).symm,
       fun h => ((T.posTrace_sameFaceSide_iff F_g ⟨i, hi⟩ T.outerFlag).mp h.symm).symm⟩
    simp [hiff]
  let Ω_raw := F_g.map fun z => M.labN z.1 - 1
  have hFg_lab_some : ∀ z ∈ F_g, ∃ v, M.lab z = some v := fun z hz => by
    have hon : M.OnCycle Γ_g z :=
      (T.posTrace_onCycle_iff F_g z).mpr ⟨z, hz, M.toMap.sameEdge_refl z⟩
    obtain ⟨c, hc, hse⟩ := hon
    have hc_lab : ∃ v, M.lab c = some v := by
      have hm := List.mem_map_of_mem (f := M.lab) hc
      rw [hΩ_labs] at hm
      obtain ⟨v, _, hv⟩ := List.mem_map.mp hm
      exact ⟨v, hv.symm⟩
    obtain ⟨v, hv⟩ := hc_lab
    rcases (M.toMap.sameEdge_iff T.valid.1).mp hse with rfl | rfl | rfl | rfl
    · exact ⟨v, hv⟩
    · obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hc
      have hnext := hΓg_cyc.2.2.2 ⟨k, hk⟩
      have hm2 := List.mem_map_of_mem (f := M.lab)
        (List.getElem_mem (Nat.mod_lt (k + 1) hΓg_cyc.1))
      rw [hΩ_labs] at hm2
      obtain ⟨w, _, hw⟩ := List.mem_map.mp hm2
      exact ⟨w, (T.valid.lab_eq_of_sameVertex hnext).trans hw.symm⟩
    · exact ⟨v, ((T.valid.2.1 c).2).trans hv⟩
    · obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hc
      have hnext := hΓg_cyc.2.2.2 ⟨k, hk⟩
      have hm2 := List.mem_map_of_mem (f := M.lab)
        (List.getElem_mem (Nat.mod_lt (k + 1) hΓg_cyc.1))
      rw [hΩ_labs] at hm2
      obtain ⟨w, _, hw⟩ := List.mem_map.mp hm2
      exact ⟨w, by
        rw [T.valid.1.t0_t2, (T.valid.2.1 _).2]
        exact (T.valid.lab_eq_of_sameVertex hnext).trans hw.symm⟩
  have hΩ_raw_labs : F_g.map M.lab = Ω_raw.map some := by
    dsimp only [Ω_raw]; rw [List.map_map]
    apply List.map_congr_left; intro z hz
    obtain ⟨v, hv⟩ := hFg_lab_some z hz
    have hN := (labN_eq_succ_iff M (z := z)).mpr hv
    simp [Function.comp_apply, hv, hN]
  have hΩ_raw_eq : (T.IsPositivelyOriented F_g → Ω_raw = Ω_g) ∧
      (¬ T.IsPositivelyOriented F_g → Ω_g = (Ω_raw.rotate 1).reverse) := by
    constructor
    · intro hpos
      have h1 : Γ_g.map M.lab = F_g.map M.lab := by
        simp only [Γ_g, TracedMap.posTrace, ite_eq_left hpos]
        exact alignOrient_map_lab T.valid T.orient F_g
      have h2 : Ω_raw.map some = Ω_g.map some := hΩ_raw_labs.symm.trans (h1.symm.trans hΩ_labs)
      exact List.map_injective_iff.mpr (Option.some_injective _) h2
    · intro hneg
      have h1 : Γ_g.map M.lab = (M.toMap.reverseCycle F_g).map M.lab := by
        simp only [Γ_g, TracedMap.posTrace, ite_eq_right hneg]
        exact reverseCycle_alignOrient_map_lab T.valid T.orient F_g
      have h2 : Ω_g.map some = (Ω_raw.rotate 1).reverse.map some :=
        hΩ_labs.symm.trans (h1.trans (reverseCycle_labs T.valid hFg_cyc hΩ_raw_labs))
      exact List.map_injective_iff.mpr (Option.some_injective _) h2
  have hΩ_raw_mem : ∀ v, v ∈ Ω_raw ↔ v ∈ Ω_g := fun v => by
    by_cases hpos : T.IsPositivelyOriented F_g
    · rw [hΩ_raw_eq.1 hpos]
    · rw [hΩ_raw_eq.2 hpos, List.mem_reverse, List.mem_rotate]
  have homMask_eq : markListMask G.n Ω_raw = omMask := by
    unfold omMask markListMask
    apply List.map_congr_left; intro i _
    simp [hΩ_raw_mem i]
  -- 3. The order test holds exactly when `F_g` is positively oriented.
  have hdir_iff : (Ω_raw.rotate (Ω_raw.idxOf x0)).idxOf xa <
      (Ω_raw.rotate (Ω_raw.idxOf x0)).idxOf xb ↔ T.IsPositivelyOriented F_g := by
    by_cases hpos : T.IsPositivelyOriented F_g
    · simp only [hpos, iff_true]
      rw [hΩ_raw_eq.1 hpos]
      exact hord rc
    · simp only [hpos, iff_false]
      have hOg : Ω_g = (Ω_raw.rotate 1).reverse := hΩ_raw_eq.2 hpos
      have hrev : Ω_g.reverse = Ω_raw.rotate 1 := by rw [hOg, List.reverse_reverse]
      have hnd_raw : Ω_raw.Nodup := by
        have := List.nodup_reverse.mpr hΩ_nd; rw [hrev] at this; exact List.nodup_rotate.mp this
      have hx0_mem : x0 ∈ Ω_raw := (hΩ_raw_mem _).mpr hx0Ω
      have hLpos : 0 < Ω_raw.length := List.length_pos_of_mem hx0_mem
      have hix := List.idxOf_lt_length_iff.mpr hx0_mem
      have hrot_eq : Ω_raw.rotate (Ω_raw.idxOf x0) =
          Ω_g.reverse.rotate (Ω_g.reverse.idxOf x0) := by
        have hj_lt : (Ω_raw.rotate 1).idxOf x0 < (Ω_raw.rotate 1).length :=
          List.idxOf_lt_length_iff.mpr (List.mem_rotate.mpr hx0_mem)
        have hget1 := List.getElem_idxOf hj_lt
        rw [List.getElem_rotate] at hget1
        have hmod : ((Ω_raw.rotate 1).idxOf x0 + 1) % Ω_raw.length = Ω_raw.idxOf x0 :=
          (hnd_raw.getElem_inj_iff).mp (hget1.trans (List.getElem_idxOf hix).symm)
        rw [hrev, List.rotate_rotate]
        conv_rhs => rw [← List.rotate_mod, Nat.add_comm, hmod]
      rw [hrot_eq]
      have h2 : (Ω_g.rotate (Ω_g.idxOf x0)).idxOf xb < Ω_g.length := by
        have := List.idxOf_lt_length_iff.mpr
          ((List.mem_rotate (n := Ω_g.idxOf x0)).mpr hxbΩ)
        rwa [List.length_rotate] at this
      exact idxOf_rotate_reverse_gt hΩ_nd hx0Ω hxaΩ hxbΩ (hord rc) h2 hxa_ne
  -- 4. The turned trace, aligned to a side, is the positive trace aligned to that side.
  let Γ_dir := if T.IsPositivelyOriented F_g then F_g else M.toMap.reverseCycle F_g
  have hΓ_dir_align : ∀ (f_side : Fin M.F) (side : List ℕ),
      (∀ z : Fin M.F, side.getD z.1 0 = 1 ↔ M.toMap.SameFaceSide Γ_g f_side z) →
      alignCycleBySide M.toMap (alignCycleBySideDet M.toMap Γ_dir sideIn) side =
        M.toMap.alignCycleToSide Γ_g f_side := by
    intro f_side side hs_side
    obtain ⟨_, hsep_F, hcov_F⟩ := M.toMap.cycle_two_sides T.valid.1 T.sphere hFg_cyc
    have hsep_F' : ∀ g ∈ F_g, ¬ M.SameFaceSide F_g g (M.t2 g) := hsep_F
    have hcov_F' : ∀ f' : Fin M.F, ∀ g ∈ F_g,
        M.SameFaceSide F_g g f' ∨ M.SameFaceSide F_g (M.t2 g) f' :=
      fun f' g hg => (hcov_F g hg f').imp (fun h => h.symm) (fun h => h.symm)
    have halign_Γdir : M.toMap.alignCycleToSide Γ_dir T.centerFlag =
        M.toMap.alignCycleToSide Γ_g T.centerFlag := by
      dsimp only [Γ_dir, Γ_g, TracedMap.posTrace]
      by_cases hpos : T.IsPositivelyOriented F_g
      · simp only [hpos, ↓reduceIte]
        exact (alignCycleBySide_alignOrient T.valid.1 T.orient F_g T.centerFlag hsep_F'
          (hcov_F' T.centerFlag)).symm
      · simp only [hpos, ↓reduceIte]
        exact (alignCycleBySide_reverseAlignOrient T.valid.1 T.orient F_g T.centerFlag hsep_F'
          (hcov_F' T.centerFlag)).symm
    have hdet_eq : alignCycleBySideDet M.toMap Γ_dir sideIn =
        M.toMap.alignCycleToSide Γ_g T.centerFlag := by
      rw [← halign_Γdir]
      unfold alignCycleBySideDet Map.alignCycleToSide
      apply List.map_congr_left; intro c _
      have hs_dir : sideIn.getD c.1 0 = 1 ↔ M.toMap.SameFaceSide Γ_dir T.centerFlag c := by
        rw [hsideIn c]
        dsimp only [Γ_dir, Γ_g, TracedMap.posTrace]
        by_cases hpos : T.IsPositivelyOriented F_g
        · simp only [hpos, ↓reduceIte]
          exact alignOrient_sameFaceSide_iff T.orient F_g T.centerFlag c
        · simp only [hpos, ↓reduceIte]
          exact (reverseCycle_sameFaceSide_iff T.valid.1 _ _ _).trans
            ((alignOrient_sameFaceSide_iff T.orient F_g _ _).trans
              (reverseCycle_sameFaceSide_iff T.valid.1 F_g _ _).symm)
      by_cases hc : M.toMap.SameFaceSide Γ_dir T.centerFlag c
      · rw [ite_eq_left (hs_dir.mpr hc), ite_eq_left hc]
      · rw [ite_eq_right (fun h => hc (hs_dir.mp h)), ite_eq_right hc]
    rw [hdet_eq]
    have hside_eq : ∀ z : Fin M.F, side.getD z.1 0 = 1 ↔
        M.toMap.SameFaceSide (M.toMap.alignCycleToSide Γ_g T.centerFlag) f_side z := by
      intro z
      rw [hs_side z]
      exact (M.toMap.alignCycleToSide_sameFaceSide_iff Γ_g T.centerFlag f_side z).symm
    rw [alignCycleBySide_eq _ f_side side hside_eq]
    exact alignCycleToSide_twice T.valid.1 T.sphere hΓg_cyc T.centerFlag f_side
  have hΩ_det_eq : (alignCycleBySideDet M.toMap Γ_dir sideIn).map (fun z => M.labN z.1 - 1) =
      Ω_g := by
    have hlab_eq : (alignCycleBySideDet M.toMap Γ_dir sideIn).map M.lab = Ω_g.map some := by
      have hl1 : (alignCycleBySideDet M.toMap Γ_dir sideIn).map M.lab = Γ_dir.map M.lab := by
        unfold alignCycleBySideDet; rw [List.map_map]
        apply List.map_congr_left; intro z _; dsimp only [Function.comp_apply]
        split_ifs
        · rfl
        · exact (T.valid.2.1 z).2
      rw [hl1]
      have hl2 : Γ_dir.map M.lab = Γ_g.map M.lab := by
        dsimp only [Γ_dir, Γ_g, TracedMap.posTrace]
        by_cases hpos : T.IsPositivelyOriented F_g
        · simp only [hpos, ↓reduceIte]; exact (alignOrient_map_lab T.valid T.orient F_g).symm
        · simp only [hpos, ↓reduceIte]
          exact (reverseCycle_alignOrient_map_lab T.valid T.orient F_g).symm
      exact hl2.trans hΩ_labs
    have hsome : ((alignCycleBySideDet M.toMap Γ_dir sideIn).map
        (fun z => M.labN z.1 - 1)).map some = Ω_g.map some := by
      rw [← hlab_eq, List.map_map]
      apply List.map_congr_left; intro z hz
      have hm := List.mem_map_of_mem (f := M.lab) hz
      rw [hlab_eq] at hm
      obtain ⟨v, _, hv⟩ := List.mem_map.mp hm
      have hN := (labN_eq_succ_iff M (z := z)).mpr hv.symm
      simp [Function.comp_apply, hv.symm, hN]
    exact List.map_injective_iff.mpr (Option.some_injective _) hsome
  -- The fields of the computed restriction.
  let F_r0 := T.fullTrace idx.hR (idx.hN.grounded r0_fin) (idx.hN.avoids_center r0_fin)
  have hrawR0 : lcFlagsFin M (traceCycleDet (lhRing idx (idx.c + 1))
      (lcIsNodeFn M G.n) (lcEdgeCellFn idx.R.cells G.m) chordT) = F_r0 := by
    rw [lhRing, dite_eq_left hr0_lt]
    exact traceCycleDet_eq_fullTrace T idx.hR (idx.hN.grounded r0_fin)
      (idx.hN.avoids_center r0_fin)
  let b0L := (List.range nRays).map fun k => lastIdxInMask omMask (lhRay idx k).verts
  have hb0_get : ∀ k < nRays, b0L.getD k 0 = lastIdxInMask omMask (lhRay idx k).verts :=
    fun k hk => by
      rw [List.getD_eq_getElem _ _ (by simp [b0L, hk])]; simp [b0L]
  have hx0_det : (lhRay idx 0).verts.getD (b0L.getD 0 0) 0 = x0 := by
    rw [hb0_get 0 (by wr_omega)]; rfl
  have hxa_det : (lhRay idx (idx.r - 1)).verts.getD (b0L.getD (idx.r - 1) 0) 0 = xa := by
    rw [hb0_get _ (by wr_omega)]; rfl
  have hxb_det : (lhRay idx idx.r).verts.getD (b0L.getD idx.r 0) 0 = xb := by
    rw [hb0_get _ hrn]; rfl
  have hdir_det : (if (Ω_raw.rotate (Ω_raw.idxOf x0)).idxOf xa <
      (Ω_raw.rotate (Ω_raw.idxOf x0)).idxOf xb then F_g else M.toMap.reverseCycle F_g) =
      Γ_dir := by
    dsimp only [Γ_dir]
    by_cases hpos : T.IsPositivelyOriented F_g
    · rw [ite_eq_left (hdir_iff.mpr hpos), ite_eq_left hpos]
    · rw [ite_eq_right (fun h => hpos (hdir_iff.mp h)), ite_eq_right hpos]
  have hcr_eq := letterRingCropDet_fields idx nRays F_g F_r0 sideIn sideOut omMask Ω_g b0L
    x0 xa xb Γ_dir hrawFin hrawR0 hsideIn_raw hsideOut_raw homMask_eq rfl hx0_det hxa_det
    hxb_det hdir_det hΩ_det_eq
  have hsideOut : ∀ z : Fin M.F, sideOut.getD z.1 0 = 1 ↔
      M.toMap.SameFaceSide Γ_g T.outerFlag z :=
    lcSideMaskDet_getD_eq_one M.toMap Γ_g T.outerFlag
  -- The mask of the inner part of the first inner cycle.
  have hmCI0_spec : (letterRingCropDet idx nRays).mCI0.length = rc.S_g.graph.n ∧
      ∀ u < rc.S_g.graph.n, (letterRingCropDet idx nRays).mCI0.getD u 0 ≠ 0 ↔
        u ∈ (rc.T_g.innerSubgraph rc.arcChoice_g (rc.T_g.fullTrace rc.hR_g
          ((letterBandRings_isNest hn hc_room rc).grounded ⟨0, by simp [Wall.lemma106L]⟩)
          ((letterBandRings_isNest hn hc_room rc).avoids_center
            ⟨0, by simp [Wall.lemma106L]⟩))).verts ∨
        u ∈ (letterBandRings hn hc_room rc ⟨0, by simp [Wall.lemma106L]⟩).verts := by
    let sideInR0 := lcSideMaskDet M.toMap F_r0 T.centerFlag
    have hsideR0_disk : ∀ z : Fin M.F, sideInR0.getD z.1 0 = 1 ↔ T.onDiskSide F_r0 z := fun z =>
      (lcSideMaskDet_getD_eq_one M.toMap F_r0 T.centerFlag z).trans
        ⟨fun h => h.symm, fun h => h.symm⟩
    let Ω_r0 := (alignCycleBySideDet M.toMap F_r0 sideInR0).map fun z => M.labN z.1 - 1
    have hΩr0_track : ∀ v, v ∈ Ω_r0 ↔ v ∈ T.trackNodes F_r0 := by
      have hFr0_lab : ∀ z ∈ F_r0, ∃ v, M.lab z = some v := fun z hz => by
        obtain ⟨Ω0, hΩ0_labs, _⟩ := T.posTrace_fullTrace_verts_cyclicSublist idx.hR
          (idx.hN.grounded r0_fin) (idx.hN.avoids_center r0_fin)
        have hpos_on := (T.posTrace_onCycle_iff F_r0 z).mpr ⟨z, hz, M.toMap.sameEdge_refl z⟩
        obtain ⟨c, hc, hse⟩ := hpos_on
        have hΓ0_cyc : M.IsCycle (T.posTrace F_r0) :=
          (onDiskSide_or_onOuterSide_posTrace T idx.hR idx.hN r0_fin).1
        have hmem_lab : ∀ d ∈ T.posTrace F_r0, ∃ v, M.lab d = some v := fun d hd => by
          have hm := List.mem_map_of_mem (f := M.lab) hd; rw [hΩ0_labs] at hm
          obtain ⟨v, _, hv⟩ := List.mem_map.mp hm; exact ⟨v, hv.symm⟩
        obtain ⟨v, hv⟩ := hmem_lab c hc
        rcases (M.toMap.sameEdge_iff T.valid.1).mp hse with rfl | rfl | rfl | rfl
        · exact ⟨v, hv⟩
        · obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hc
          obtain ⟨w, hw⟩ := hmem_lab _ (List.getElem_mem (Nat.mod_lt (k + 1) hΓ0_cyc.1))
          exact ⟨w, (T.valid.lab_eq_of_sameVertex (hΓ0_cyc.2.2.2 ⟨k, hk⟩)).trans hw⟩
        · exact ⟨v, ((T.valid.2.1 c).2).trans hv⟩
        · obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hc
          obtain ⟨w, hw⟩ := hmem_lab _ (List.getElem_mem (Nat.mod_lt (k + 1) hΓ0_cyc.1))
          exact ⟨w, by
            rw [T.valid.1.t0_t2, (T.valid.2.1 _).2]
            exact (T.valid.lab_eq_of_sameVertex (hΓ0_cyc.2.2.2 ⟨k, hk⟩)).trans hw⟩
      intro v
      simp only [Ω_r0, alignCycleBySideDet, List.mem_map, TracedMap.trackNodes, Set.mem_ofPred_eq]
      constructor
      · rintro ⟨w, ⟨z, hz, rfl⟩, hvw⟩
        obtain ⟨u, hu⟩ := hFr0_lab z hz
        have hlabw : M.lab (if sideInR0.getD z.1 0 = 1 then z else M.t2 z) = some u := by
          split_ifs
          · exact hu
          · exact ((T.valid.2.1 z).2).trans hu
        have hN := (labN_eq_succ_iff M (z := if sideInR0.getD z.1 0 = 1 then z else M.t2 z)).mpr
          hlabw
        rw [hN] at hvw; simp only [Nat.add_sub_cancel] at hvw
        exact ⟨z, hz, hvw ▸ hu⟩
      · rintro ⟨z, hz, hlab⟩
        refine ⟨if sideInR0.getD z.1 0 = 1 then z else M.t2 z, ⟨z, hz, rfl⟩, ?_⟩
        have hlabw : M.lab (if sideInR0.getD z.1 0 = 1 then z else M.t2 z) = some v := by
          split_ifs
          · exact hlab
          · exact ((T.valid.2.1 z).2).trans hlab
        have hN := (labN_eq_succ_iff M (z := if sideInR0.getD z.1 0 = 1 then z else M.t2 z)).mpr
          hlabw
        rw [hN]; simp
    have hinV_r0 : ∀ v < G.n,
        (innerSideVertMask G.n idx.R.cells shrunkFlags labCodes Ω_r0 sideInR0).getD v 0 ≠ 0 ↔
        v ∈ (T.innerSubgraph idx.arcChoice F_r0).verts := fun v hv => by
      simpa [shrunkFlags, labCodes, G] using
        (innerSideVertMask_iff T idx.arcChoice hΩr0_track hsideR0_disk).2 v hv
    have hkeptV_len : (ascCompactList G.n vMask_g).length = rc.S_g.graph.n := by
      rw [show rc.S_g = compactSocietyDet G vMask_g eMask_g Ω_g from hD_S_eq.symm]
      rfl
    let r0_sub : Fin g_fin.1 := ⟨idx.c + 1, by
      dsimp only [g_fin]
      have hLpos : 0 < Wall.lemma106L idx.p := by simp [Wall.lemma106L]
      wr_omega⟩
    have hpm := pullVertMask_closedInner_iff T idx.hR hCyl idx.arcChoice idx.hN g_fin rc r0_sub
      hkeptV_len hcomp.2.1 hinV_r0
    rw [hcr_eq]
    dsimp only; rw [lhRing, dite_eq_left hr0_lt]
    exact ⟨hpm.1, fun u hu => (hpm.2 u hu).trans Iff.rfl⟩
  exact ⟨{
    rc := rc
    hM_out_node := hrc_fields.2.2.2.2.2.2.1
    hrings := hrc_fields.2.2.2.2.2.2.2
    hg_eq := by rw [hcr_eq]
    hΩ_eq := by rw [hcr_eq]; rfl
    homMask_eq := by rw [hcr_eq]; rfl
    hb0_eq := fun k hk => by rw [hcr_eq]; exact hb0_get k hk
    hM_out_eq := by
      rw [hcr_eq]
      change cropOuterMapDet M (alignCycleBySideDet M.toMap Γ_dir sideIn) sideOut = out_det.M_out
      rw [hout_det_M, cropOuterMapDet, hΓ_dir_align T.outerFlag sideOut hsideOut]
    houter_out_eq := by rw [hcr_eq]; exact hout_det_outer.symm
    hhole_out_eq := by
      rw [hcr_eq]
      dsimp only; rw [hΓ_dir_align T.outerFlag sideOut hsideOut]; exact hout_det_hole.symm
    houterCells_eq := by rw [hcr_eq]; exact hout_det_cells.symm
    hS_g_eq := by rw [hcr_eq]; exact hD_S_eq
    hkeptV_getD := fun u hu => by rw [hcr_eq]; exact hcomp.2.1 u hu
    hkeptE_getD := fun i hi => by rw [hcr_eq]; exact hcomp.2.2.1 i hi
    hvInv_getD := fun v hv => by rw [hcr_eq]; exact hcomp.2.2.2.1 v hv
    heInv_getD := fun e he => by rw [hcr_eq]; exact hcomp.2.2.2.2 e he
    hvMask_len := by rw [hcr_eq]; exact markListMask_length G.n _
    hvMask_iff := fun v hv => by rw [hcr_eq]; exact hvMask_iff v hv
    heMask_len := by rw [hcr_eq]; exact markListMask_length G.m _
    heMask_iff := fun e he => by rw [hcr_eq]; exact heMask_iff e he
    hmCI0_len := hmCI0_spec.1
    hmCI0_iff := hmCI0_spec.2 }⟩

end

end MinorDecomp.LetterKind
