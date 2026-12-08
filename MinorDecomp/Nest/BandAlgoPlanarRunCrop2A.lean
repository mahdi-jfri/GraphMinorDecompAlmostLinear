/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MinorDecomp.Nest.BandAlgoPlanarRunCrop1
public import MinorDecomp.Nest.BandAlgoPlanarRunCropRays
public import MinorDecomp.Wall.Lemma131PeelAlgo
import MinorDecomp.Wall.L131CylEmitMath
import WordRAM.Sep.Tactic
import WordRAM.Syntax
import MinorDecomp.Wram.FastArithHook

/-!
# Stage (a) Part 2A: Inner-Side Scans and Orientation Setup (`BandAlgoPlanarRunCrop2A`)

Defines the orientation sub-stage descriptor and table assertions (`LpCropOrientPtrs`,
`lpCropOrientDesc`, `lpCropOrientTabs`), pure bridges from `lpCropRayBounds` / `peelMapScan` /
`lcOrientAlign` to `planarCropDet`, and the first sub-procedure `lpCropPeelSide` (running
`peelMapScan` on `F_g` and `F_{r0}` toward `centerFlag` and extracting `Ω_raw` and `Ω_r0` via
`lcFlagLabels`).
-/

namespace MinorDecomp

open WordRAM WordRAM.Sep WordRAM.Std MinorDecomp.Nest MinorDecomp.Wall MinorDecomp.Wram

/-! ## 1. Descriptor, Tables, Space, and Cost (`lpCropOrient`) -/

@[expose] public section

/-- Pointers produced by `lpCropOrient` and consumed by the mask/crop/tail sub-stages. -/
structure LpCropOrientPtrs where
  pOD : ℕ
  pOnCg : ℕ
  pSideG : ℕ
  pOnCr0 : ℕ
  pSideR0 : ℕ
  pOmR0 : ℕ
  pGamG : ℕ
  pOmG : ℕ
  pBRay : ℕ
  pBX0 : ℕ
  pBY0 : ℕ
  pBGdA : ℕ
  pBGdB : ℕ

/-- 17-word descriptor written at `pt.pOD` by `lpCropOrient`:
- slots `0..11`: pointers `pOnCg, pSideG, pOnCr0, pSideR0, pOmR0, pGamG, pOmG, pBRay, pBX0, pBY0,
  pBGdA, pBGdB`;
- slots `12..15`: corner vertices `x0, xLast, yFirst, yLast`;
- slot `16`: `I.Gd.length` (`= I.gpairs.length`). -/
noncomputable def lpCropOrientDesc (I : Lemma107PlanarInput) (pt : LpCropOrientPtrs) : List ℕ :=
  let cr := planarCropDet I
  [ pt.pOnCg, pt.pSideG, pt.pOnCr0, pt.pSideR0, pt.pOmR0, pt.pGamG, pt.pOmG,
    pt.pBRay, pt.pBX0, pt.pBY0, pt.pBGdA, pt.pBGdB,
    cr.x0, cr.xLast, cr.yFirst, cr.yLast, I.Gd.length ]

/-- Live memory tables owned after `lpCropOrient`. -/
noncomputable def lpCropOrientTabs (I : Lemma107PlanarInput) (pt : LpCropOrientPtrs)
    (hg : I.c + Wall.lemma106L I.p + 1 < I.s) (hr0 : I.c + 1 < I.s) : Assn :=
  let cr := planarCropDet I
  let Fg := I.T.fullTrace I.hR (I.hN.grounded ⟨I.c + Wall.lemma106L I.p + 1, hg⟩)
    (I.hN.avoids_center ⟨I.c + Wall.lemma106L I.p + 1, hg⟩)
  let Fr0 := I.T.fullTrace I.hR (I.hN.grounded ⟨I.c + 1, hr0⟩)
    (I.hN.avoids_center ⟨I.c + 1, hr0⟩)
  let sideInR0 := lcSideMaskDet I.T.map.toMap Fr0 I.T.centerFlag
  let Ωr0 := (I.T.map.toMap.alignCycleToSide Fr0 I.T.centerFlag).map fun z => I.T.map.labN z.1 - 1
  let bGdA := (List.range I.Gd.length).map fun j => cr.bRay.getD (I.gpairs.getD j (0, 0)).1 0
  let bGdB := (List.range I.Gd.length).map fun j => cr.bRay.getD (I.gpairs.getD j (0, 0)).2 0
  Assn.list pt.pOD (lpCropOrientDesc I pt) *
  Assn.list pt.pOnCg (cycleMarkArray I.T.map.toMap Fg) *
  Assn.list pt.pSideG cr.sideIn_g *
  Assn.list pt.pOnCr0 (cycleMarkArray I.T.map.toMap Fr0) *
  Assn.list pt.pSideR0 sideInR0 *
  Assn.list pt.pOmR0 Ωr0 *
  Assn.list pt.pGamG cr.Γ_gFlags *
  Assn.list pt.pOmG cr.Ω_g *
  Assn.list pt.pBRay cr.bRay *
  Assn.list pt.pBX0 cr.bX0 *
  Assn.list pt.pBY0 cr.bY0 *
  Assn.list pt.pBGdA bGdA *
  Assn.list pt.pBGdB bGdB

/-- Word-size bounds for all `LpCropOrientPtrs` tables. -/
def LpCropOrientPtrs.Fits (pt : LpCropOrientPtrs) (I : Lemma107PlanarInput)
    (hg : I.c + Wall.lemma106L I.p + 1 < I.s) (hr0 : I.c + 1 < I.s) (w : ℕ) : Prop :=
  let F := I.T.map.F
  let lenFg := (I.T.fullTrace I.hR (I.hN.grounded ⟨I.c + Wall.lemma106L I.p + 1, hg⟩)
    (I.hN.avoids_center ⟨I.c + Wall.lemma106L I.p + 1, hg⟩)).length
  let lenFr0 := (I.T.fullTrace I.hR (I.hN.grounded ⟨I.c + 1, hr0⟩)
    (I.hN.avoids_center ⟨I.c + 1, hr0⟩)).length
  pt.pOD + 17 < 2 ^ w ∧
  pt.pOnCg + F < 2 ^ w ∧ pt.pSideG + F < 2 ^ w ∧
  pt.pOnCr0 + F < 2 ^ w ∧ pt.pSideR0 + F < 2 ^ w ∧
  pt.pOmR0 + lenFr0 < 2 ^ w ∧ pt.pGamG + lenFg < 2 ^ w ∧ pt.pOmG + lenFg < 2 ^ w ∧
  pt.pBRay + I.K < 2 ^ w ∧ pt.pBX0 + I.r < 2 ^ w ∧ pt.pBY0 + I.r < 2 ^ w ∧
  pt.pBGdA + I.Gd.length < 2 ^ w ∧ pt.pBGdB + I.Gd.length < 2 ^ w

/-- Linear heap space of `lpCropOrient`: `20 * E + 40`. -/
def lpCropOrientSpace (E : ℕ) : ℕ := 20 * E + 40

/-- Linear time cost of `lpCropOrient`: `3000 * E + 2500`. -/
def lpCropOrientCost (E : ℕ) : ℕ := 3000 * E + 2500

end

/-! ## 2. Pure Bridges to `planarCropDet` -/

public section

lemma lpCO_free_to_tank (p n : ℕ) :
    Assn.free p n = Assn.tank p (n + 0) * $ (-(n : ℤ)) := by
  simp [Assn.tank, mul_assoc, ← Assn.credits_add]

lemma lpCO_tank_zero (p : ℕ) : Assn.tank p 0 = 1 := by
  simp [Assn.tank, Assn.free]

lemma lpCO_enc_part_get (ps : List (List ℕ)) {i k : ℕ} (hi : i ≤ ps.length)
    (hk : k = i + 1) (h : k < (encParts ps).length) :
    (encParts ps)[k]'h = partStart ps i := by
  subst hk; exact lpCS_ps_get ps hi h

lemma lpCO_encParts_focus3 (p : ℕ) (ls : List (List ℕ)) {i j k : ℕ}
    (hij : i < j) (hjk : j < k) (hk : k < ls.length) :
    Assn.list p (encParts ls) =
      Assn.list p ((encParts ls).take (partStart ls i)) *
      Assn.list (p + partStart ls i) (ls.getD i []) *
      Assn.list (p + partStart ls i + (ls.getD i []).length)
        (((encParts ls).drop (partStart ls i + (ls.getD i []).length)).take
          (partStart ls j - (partStart ls i + (ls.getD i []).length))) *
      Assn.list (p + partStart ls j) (ls.getD j []) *
      Assn.list (p + partStart ls j + (ls.getD j []).length)
        (((encParts ls).drop (partStart ls j + (ls.getD j []).length)).take
          (partStart ls k - (partStart ls j + (ls.getD j []).length))) *
      Assn.list (p + partStart ls k) (ls.getD k []) *
      Assn.list (p + partStart ls k + (ls.getD k []).length)
        ((encParts ls).drop (partStart ls k + (ls.getD k []).length)) := by
  have h2 := lp_encParts_focus2 p ls hij (lt_trans hjk hk)
  have hjle : partStart ls j + (ls.getD j []).length ≤ partStart ls k := by
    rw [← partStart_succ ls (lt_trans hjk hk)]
    exact partStart_mono ls (Nat.succ_le_of_lt hjk)
  have hkle : partStart ls k + (ls.getD k []).length ≤ (encParts ls).length :=
    partStart_add_le ls hk
  have hpartk : ((encParts ls).drop (partStart ls k)).take (ls.getD k []).length = ls.getD k [] :=
    encParts_drop_take ls hk
  wr_set offJ := partStart ls j + (ls.getD j []).length
  wr_set offK := partStart ls k + (ls.getD k []).length
  wr_set tailJ := (encParts ls).drop offJ
  have hsplit1 : tailJ = tailJ.take (partStart ls k - offJ) ++ tailJ.drop (partStart ls k - offJ) :=
    (List.take_append_drop _ _).symm
  have hdrop1 : tailJ.drop (partStart ls k - offJ) = (encParts ls).drop (partStart ls k) := by
    simp only [tailJ, List.drop_drop]; congr 1; wr_omega
  have hsplit2 : (encParts ls).drop (partStart ls k) =
      ls.getD k [] ++ (encParts ls).drop offK := by
    conv_lhs => rw [← List.take_append_drop (ls.getD k []).length ((encParts ls).drop (partStart ls k))]
    rw [hpartk, List.drop_drop]
  have hlen1 : (tailJ.take (partStart ls k - offJ)).length = partStart ls k - offJ := by
    rw [List.length_take]; simp only [tailJ, List.length_drop]; wr_omega
  rw [h2]
  conv_lhs =>
    arg 2
    rw [show (encParts ls).drop offJ = tailJ from rfl, hsplit1, hdrop1, hsplit2,
      Assn.list_append, Assn.list_append, hlen1]
  have ha1 : p + partStart ls j + (ls.getD j []).length + (partStart ls k - offJ) =
      p + partStart ls k := by dsimp [offJ]; wr_omega
  rw [ha1]
  ac_rfl

lemma lpCO_parts_get (I : Lemma107PlanarInput) :
    I.parts.getD 0 [] = encParts (cylParts I.T I.hR I.arcChoice I.hN I.P) ∧
    I.parts.getD 2 [] = (Transaction.mk I.Gd).encode ∧
    I.parts.getD 3 [] = I.gpairs.flatMap (fun x => [x.1, x.2]) ∧
    I.parts.getD 4 [] = List.ofFn (fun j : Fin (BandKind.planar.blocks * I.r) => (I.blk j).1) := by
  simp [Lemma107PlanarInput.parts, encodeCylinder]

private lemma lpCO_lcFlagsFin_map_val (M : NodeMap) (C : List (Fin M.F)) :
    lcFlagsFin M (C.map Fin.val) = C := by
  induction C with
  | nil => rfl
  | cons z zs ih => simp [lcFlagsFin]

lemma lpCO_rawG_eq (I : Lemma107PlanarInput) (hpre : I.Pre lemma107PlanarD)
    (hg : I.c + Wall.lemma106L I.p + 1 < I.s) :
    let cr := planarCropDet I
    let Fg := I.T.fullTrace I.hR (I.hN.grounded ⟨I.c + Wall.lemma106L I.p + 1, hg⟩)
      (I.hN.avoids_center ⟨I.c + Wall.lemma106L I.p + 1, hg⟩)
    let Ωraw := Fg.map fun z => I.T.map.labN z.1 - 1
    lcFlagsFin I.T.map (traceCycleDet (lpRing I (I.c + Wall.lemma106L I.p + 1))
      (lcIsNodeFn I.T.map I.S.graph.n) (lcEdgeCellFn I.R.cells I.S.graph.m)
      (fun k a b => if hk : k < I.R.cells.length then
        if hc : k = I.R.center then 0 else ((I.T.cellData ⟨k, hk⟩ hc).chord a b).1 else 0)) = Fg ∧
    cr.sideIn_g = lcSideMaskDet I.T.map.toMap Fg I.T.centerFlag ∧
    cr.omMask = markListMask I.S.graph.n Ωraw ∧
    cr.Γ_gFlags = (alignCycleBySideDet I.T.map.toMap
      (lcOrientDir I.T.map Fg Ωraw cr.x0 cr.xLast cr.yFirst) cr.sideIn_g).map Fin.val ∧
    cr.Ω_g = (alignCycleBySideDet I.T.map.toMap
      (lcOrientDir I.T.map Fg Ωraw cr.x0 cr.xLast cr.yFirst) cr.sideIn_g).map
      (fun z => I.T.map.labN z.1 - 1) := by
  have htr := lpCropTrace_ring_eq I hpre ⟨I.c + Wall.lemma106L I.p + 1, hg⟩
  have hring : lpRing I (I.c + Wall.lemma106L I.p + 1) = I.C ⟨I.c + Wall.lemma106L I.p + 1, hg⟩ := by
    simp [lpRing, hg]
  have hraw : lcFlagsFin I.T.map (traceCycleDet (lpRing I (I.c + Wall.lemma106L I.p + 1))
      (lcIsNodeFn I.T.map I.S.graph.n) (lcEdgeCellFn I.R.cells I.S.graph.m)
      (fun k a b => if hk : k < I.R.cells.length then
        if hc : k = I.R.center then 0 else ((I.T.cellData ⟨k, hk⟩ hc).chord a b).1 else 0)) =
      I.T.fullTrace I.hR (I.hN.grounded ⟨I.c + Wall.lemma106L I.p + 1, hg⟩)
        (I.hN.avoids_center ⟨I.c + Wall.lemma106L I.p + 1, hg⟩) := by
    rw [hring, htr.2.2.2.2]
    exact lpCO_lcFlagsFin_map_val I.T.map _
  refine ⟨hraw, ?_, ?_, ?_, ?_⟩
  · simp only [planarCropDet, hraw]
  · simp only [planarCropDet, hraw]
  · simp only [planarCropDet, lcOrientDir, hraw]
  · simp only [planarCropDet, lcOrientDir, hraw]

lemma lpCO_ray_facts (I : Lemma107PlanarInput) (hpre : I.Pre lemma107PlanarD)
    (rf : PlanarCropRunFacts I) :
    let cylPs := cylParts I.T I.hR I.arcChoice I.hN I.P
    let cr := planarCropDet I
    let blk : List ℕ := List.ofFn fun j : Fin (BandKind.planar.blocks * I.r) => (I.blk j).1
    let base := 9 + 2 * I.s
    2 ≤ I.r ∧
    blk.length = 2 * I.r ∧
    (∀ j < 2 * I.r, blk.getD j 0 < I.K) ∧
    (∀ k < I.K, ∀ v ∈ cylPs.getD (base + k) [], v < cr.omMask.length) ∧
    (∀ j ∈ [0, I.r - 1, I.r, 2 * I.r - 1],
      lastIdxInMask cr.omMask (cylPs.getD (base + blk.getD j 0) []) <
        (cylPs.getD (base + blk.getD j 0) []).length) ∧
    ((List.range I.K).map fun k => lastIdxInMask cr.omMask (cylPs.getD (base + k) [])) = cr.bRay ∧
    ((List.range I.r).map fun j => cr.bRay.getD (blk.getD j 0) 0) = cr.bX0 ∧
    ((List.range I.r).map fun j => cr.bRay.getD (blk.getD (2 * I.r - 1 - j) 0) 0) = cr.bY0 ∧
    (∀ j ∈ [0, I.r - 1, I.r, 2 * I.r - 1],
      (cylPs.getD (base + blk.getD j 0) []).getD (cr.bRay.getD (blk.getD j 0) 0) 0 =
        (lpRay I (lpBlk I j)).verts.getD (cr.bRay.getD (lpBlk I j) 0) 0) ∧
    ((List.range I.K).map fun k => (cylPs.getD (base + k) []).length).sum ≤ I.enc.length := by
  intro cylPs cr blk base
  have hb := planarInputBounds I
  have hr2 : 2 ≤ I.r := by
    have hn10 := hpre.2.1
    obtain ⟨_, _, _, _, hr_ge, _⟩ := hpre.2.2.2.2.2
    have hD : 1 ≤ lemma107PlanarD I.p := by
      have := lemma107Planar_r_pos (p := I.p) (n := 10) (r := lemma107PlanarD I.p * 10) (by wr_omega) le_rfl
      wr_omega
    wr_nlinarith
  have hblkL : blk.length = 2 * I.r := by simp [blk, BandKind.blocks]
  have hblk_get : ∀ j (hj : j < 2 * I.r), blk.getD j 0 = lpBlk I j := fun j hj => by
    have hj' : j < BandKind.planar.blocks * I.r := by simp [BandKind.blocks]; wr_omega
    simp [blk, lpBlk, hj']
  have hblk_lt : ∀ j < 2 * I.r, blk.getD j 0 < I.K := fun j hj => by
    rw [hblk_get j hj]
    have hj' : j < BandKind.planar.blocks * I.r := by simp [BandKind.blocks]; wr_omega
    simp only [lpBlk, hj', ↓reduceDIte]
    exact (I.blk ⟨j, hj'⟩).2
  have hray_eq : ∀ k (hk : k < I.K), cylPs.getD (base + k) [] = (lpRay I k).verts := fun k hk => by
    have h := cylParts_getD_rayVerts I.T I.hR I.arcChoice I.hN I.P ⟨k, hk⟩
    simpa [cylPs, base, lpRay, hk] using h
  have homL : cr.omMask.length = I.S.graph.n := by
    simp [cr, planarCropDet, markListMask]
  have hvlt : ∀ k < I.K, ∀ v ∈ cylPs.getD (base + k) [], v < cr.omMask.length := by
    intro k hk v hv
    rw [homL]
    rw [hray_eq k hk] at hv
    simp only [lpRay, hk, ↓reduceDIte] at hv
    obtain ⟨_, _, _, _, _, _, _, hRays, _⟩ := hpre
    exact (hRays.1 ⟨k, hk⟩).1.1.2.2.2.1 v hv
  have hbRay_eq : ((List.range I.K).map fun k => lastIdxInMask cr.omMask (cylPs.getD (base + k) [])) = cr.bRay := by
    apply List.ext_getElem (by simp [cr, planarCropDet])
    intro k h1 h2
    have hk : k < I.K := by simpa using h1
    simp only [List.getElem_map, List.getElem_range, hray_eq k hk, cr, planarCropDet]
  have hlast_lt : ∀ j ∈ [0, I.r - 1, I.r, 2 * I.r - 1],
      lastIdxInMask cr.omMask (cylPs.getD (base + blk.getD j 0) []) <
        (cylPs.getD (base + blk.getD j 0) []).length := by
    intro j hj
    have hjlt : j < 2 * I.r := by simp at hj; wr_omega
    have hk : blk.getD j 0 < I.K := hblk_lt j hjlt
    rw [hray_eq _ hk]
    have hget := rf.cc.hbRay_getD ⟨blk.getD j 0, hk⟩
    have hlt := (rf.cc.hbRay ⟨blk.getD j 0, hk⟩).1
    have hb_eq : cr.bRay.getD (blk.getD j 0) 0 = lastIdxInMask cr.omMask (lpRay I (blk.getD j 0)).verts := by
      rw [← hbRay_eq, List.getD_eq_getElem _ _ (by simp only [List.length_map, List.length_range]; exact hk),
        List.getElem_map, List.getElem_range, hray_eq _ hk]
    simp only [lpRay, hk, ↓reduceDIte] at hb_eq ⊢
    rw [← hb_eq, hget]; exact hlt
  have hbX0 : ((List.range I.r).map fun j => cr.bRay.getD (blk.getD j 0) 0) = cr.bX0 := by
    apply List.ext_getElem (by simp [cr, planarCropDet])
    intro j h1 _; have hj : j < I.r := by simpa using h1
    simp only [List.getElem_map, List.getElem_range, hblk_get j (by wr_omega), cr, planarCropDet]
  have hbY0 : ((List.range I.r).map fun j => cr.bRay.getD (blk.getD (2 * I.r - 1 - j) 0) 0) = cr.bY0 := by
    apply List.ext_getElem (by simp [cr, planarCropDet])
    intro j h1 _; have hj : j < I.r := by simpa using h1
    simp only [List.getElem_map, List.getElem_range, hblk_get (2 * I.r - 1 - j) (by wr_omega), cr, planarCropDet]
  have hpts : ∀ j ∈ [0, I.r - 1, I.r, 2 * I.r - 1],
      (cylPs.getD (base + blk.getD j 0) []).getD (cr.bRay.getD (blk.getD j 0) 0) 0 =
        (lpRay I (lpBlk I j)).verts.getD (cr.bRay.getD (lpBlk I j) 0) 0 := by
    intro j hj
    have hjlt : j < 2 * I.r := by simp at hj; wr_omega
    have hk : blk.getD j 0 < I.K := hblk_lt j hjlt
    rw [hray_eq _ hk, hblk_get j hjlt]
  have hsum : ((List.range I.K).map fun k => (cylPs.getD (base + k) []).length).sum ≤ I.enc.length := by
    have heq : ((List.range I.K).map fun k => (cylPs.getD (base + k) []).length) =
        ((List.ofFn fun k : Fin I.K => (I.P k).verts).map List.length) := by
      apply List.ext_getElem (by simp)
      intro k h1 _; have hk : k < I.K := by simpa using h1
      simp only [List.getElem_map, List.getElem_range, List.getElem_ofFn]
      rw [hray_eq k hk]; simp [lpRay, hk]
    rw [heq]; exact hb.hrays_v_sum
  exact ⟨hr2, hblkL, hblk_lt, hvlt, hlast_lt, hbRay_eq, hbX0, hbY0, hpts, hsum⟩

end

/-! ## 3. Sub-Procedure 1: Inner-Side Scans and Raw Labels (`lpCropPeelSide`) -/

@[expose] public section

/-- Index for `lpCropPeelSideSpec` carrying the setup pointers. -/
structure LpCropPeelSideInput where
  I : Lemma107PlanarInput
  hg : I.c + Wall.lemma106L I.p + 1 < I.s
  hr0 : I.c + 1 < I.s
  ptS : LpCropSetupPtrs

/-- Runs `peelMapScan` on `F_g` and `F_{r0}` toward `centerFlag` and extracts `Ω_raw` and `Ω_r0`.
Writes `[pOnCg, pSideG, pOnCr0, pSideR0, pOmR0]` at `pOD .. pOD + 4` and `pOmRaw` at `pOD + 17`. -/
wram_def lpCropPeelSide (peelScanP flagLabP : ℕ) (pSD, pOD, cur) {
  pT0 := mem[pSD]
  pT1 := mem[pSD + 1]
  pT2 := mem[pSD + 2]
  pLbN := mem[pSD + 4]
  pRawG := mem[pSD + 12]
  pRawR0 := mem[pSD + 13]
  F := mem[pSD + 19]
  cF := mem[pSD + 21]
  lenFg := mem[pSD + 22]
  lenFr0 := mem[pSD + 23]
  pOnCg := cur; cur := cur + F
  pSideG := cur; cur := cur + 2 * F
  pCycAG := cur; cur := cur + lenFg
  t := peelScanP(pT0, pT1, pT2, F, pRawG, lenFg, cF, pOnCg, pSideG, pCycAG)
  pOnCr0 := cur; cur := cur + F
  pSideR0 := cur; cur := cur + 2 * F
  pCycAR0 := cur; cur := cur + lenFr0
  t := peelScanP(pT0, pT1, pT2, F, pRawR0, lenFr0, cF, pOnCr0, pSideR0, pCycAR0)
  pOmRaw := cur; cur := cur + lenFg
  t := flagLabP(pLbN, pRawG, lenFg, pOmRaw)
  pOmR0 := cur; cur := cur + lenFr0
  t := flagLabP(pLbN, pCycAR0, lenFr0, pOmR0)
  mem[pOD] := pOnCg
  mem[pOD + 1] := pSideG
  mem[pOD + 2] := pOnCr0
  mem[pOD + 3] := pSideR0
  mem[pOD + 4] := pOmR0
  mem[pOD + 17] := pOmRaw
  return cur
}

noncomputable def lpCropPeelSideSpace (x : LpCropPeelSideInput) : ℕ :=
  let I := x.I
  let lenFg := (I.T.fullTrace I.hR (I.hN.grounded ⟨I.c + Wall.lemma106L I.p + 1, x.hg⟩)
    (I.hN.avoids_center ⟨I.c + Wall.lemma106L I.p + 1, x.hg⟩)).length
  let lenFr0 := (I.T.fullTrace I.hR (I.hN.grounded ⟨I.c + 1, x.hr0⟩)
    (I.hN.avoids_center ⟨I.c + 1, x.hr0⟩)).length
  6 * I.T.map.F + 2 * lenFg + 2 * lenFr0

def lpCropPeelSideCost (F : ℕ) : ℕ := 1200 * F + 1000

/-- Spec of `lpCropPeelSide`. -/
def lpCropPeelSideSpec (w : ℕ) : Spec LpCropPeelSideInput where
  pre := fun x args =>
    let I := x.I
    ⨆ (pOD : ℕ) (cur : ℕ),
      ⌜args = [x.ptS.pSD, pOD, cur] ∧ I.Pre lemma107PlanarD ∧
        x.ptS.Fits I x.hg x.hr0 w ∧
        pOD + 18 < 2 ^ w ∧ cur + lpCropPeelSideSpace x < 2 ^ w ∧ 1 < 2 ^ w⌝ *
      lpCropSetupTabs I x.ptS x.hg x.hr0 *
      Assn.free pOD 5 * Assn.free (pOD + 17) 1 *
      Assn.free cur (lpCropPeelSideSpace x)
  post := fun x args ret =>
    ⨆ (pOD : ℕ) (cur : ℕ) (QP : Assn),
      let I := x.I
      let F := I.T.map.F
      let Fg := I.T.fullTrace I.hR (I.hN.grounded ⟨I.c + Wall.lemma106L I.p + 1, x.hg⟩)
        (I.hN.avoids_center ⟨I.c + Wall.lemma106L I.p + 1, x.hg⟩)
      let Fr0 := I.T.fullTrace I.hR (I.hN.grounded ⟨I.c + 1, x.hr0⟩)
        (I.hN.avoids_center ⟨I.c + 1, x.hr0⟩)
      let pOnCg := cur
      let pSideG := cur + F
      let pOnCr0 := cur + 3 * F + Fg.length
      let pSideR0 := cur + 4 * F + Fg.length
      let pOmRaw := cur + 6 * F + Fg.length + Fr0.length
      let pOmR0 := cur + 6 * F + 2 * Fg.length + Fr0.length
      let Ωraw := Fg.map fun z => I.T.map.labN z.1 - 1
      let Ωr0 := (I.T.map.toMap.alignCycleToSide Fr0 I.T.centerFlag).map fun z => I.T.map.labN z.1 - 1
      ⌜args = [x.ptS.pSD, pOD, cur] ∧ ret = cur + lpCropPeelSideSpace x ∧
        (Assn.list pOnCg (cycleMarkArray I.T.map.toMap Fg) *
         Assn.list pSideG (planarCropDet I).sideIn_g *
         Assn.list pOnCr0 (cycleMarkArray I.T.map.toMap Fr0) *
         Assn.list pSideR0 (lcSideMaskDet I.T.map.toMap Fr0 I.T.centerFlag) *
         Assn.list pOmRaw Ωraw *
         Assn.list pOmR0 Ωr0 * QP ≤ Assn.block cur (lpCropPeelSideSpace x))⌝ *
      lpCropSetupTabs I x.ptS x.hg x.hr0 *
      Assn.list pOD [pOnCg, pSideG, pOnCr0, pSideR0, pOmR0] *
      Assn.list (pOD + 17) [pOmRaw] *
      Assn.list pOnCg (cycleMarkArray I.T.map.toMap Fg) *
      Assn.list pSideG (planarCropDet I).sideIn_g *
      Assn.list pOnCr0 (cycleMarkArray I.T.map.toMap Fr0) *
      Assn.list pSideR0 (lcSideMaskDet I.T.map.toMap Fr0 I.T.centerFlag) *
      Assn.list pOmRaw Ωraw *
      Assn.list pOmR0 Ωr0 * QP

end

private lemma lpCO_rearrP (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 : Assn) :
    a0 * a1 * a4 * a5 * a8 * a9 * (a2 * a3 * a6 * a7) =
    a0 * a1 * a2 * a3 * a4 * a5 * a6 * a7 * a8 * a9 := by ac_rfl

private lemma lpCO_peel_free_split (cur F lG lR : ℕ) :
    Assn.free cur (6 * F + 2 * lG + 2 * lR) =
      Assn.free cur F * Assn.free (cur + F) (F + F) * Assn.free (cur + 3 * F) lG *
      Assn.free (cur + 3 * F + lG) F * Assn.free (cur + 4 * F + lG) (F + F) *
      Assn.free (cur + 6 * F + lG) lR *
      Assn.free (cur + 6 * F + lG + lR) lG * Assn.free (cur + 6 * F + 2 * lG + lR) lR := by
  symm; repeat rw [lpCS_fstep (by wr_omega)]
  congr 1; wr_omega

set_option maxHeartbeats 1200000 in
public theorem lpCropPeelSide_meets {w : ℕ} {prog : Program} {fn peelScanP flagLabP : ℕ}
    (hp : prog.procs[fn]? = some (lpCropPeelSide peelScanP flagLabP))
    (hPeel : Meets w prog peelScanP ((peelMapScanSpec w).withCost fun s _ =>
      peelMapScanCost s.M.F s.C.length))
    (hLab : Meets w prog flagLabP ((lcFlagLabelsSpec w).withCost fun x _ =>
      lcFlagLabelsCost x.2.2.length)) :
    Meets w prog fn ((lpCropPeelSideSpec w).withCost fun x _ => lpCropPeelSideCost x.I.T.map.F) := by
  sep_enter ⟨I, hg, hr0, ptS⟩ with hpre hfitsS hpODFit hcurFit hw1
  dsimp only [lpCropPeelSideCost]
  obtain ⟨rf⟩ := planarCropRunFacts_of_pre I hpre
  wr_set F := I.T.map.F
  wr_set Fg := I.T.fullTrace I.hR (I.hN.grounded ⟨I.c + Wall.lemma106L I.p + 1, hg⟩)
    (I.hN.avoids_center ⟨I.c + Wall.lemma106L I.p + 1, hg⟩)
  wr_set Fr0 := I.T.fullTrace I.hR (I.hN.grounded ⟨I.c + 1, hr0⟩)
    (I.hN.avoids_center ⟨I.c + 1, hr0⟩)
  wr_set lG := Fg.length
  wr_set lR := Fr0.length
  have hlG_le : lG ≤ F := rf.hrawG_len
  have hlR_le : lR ≤ F := rf.hrawR0_len
  have hsp : lpCropPeelSideSpace ⟨I, hg, hr0, ptS⟩ = 6 * F + 2 * lG + 2 * lR := rfl
  have hlG_def : lG = (I.T.fullTrace I.hR (I.hN.grounded ⟨I.c + Wall.lemma106L I.p + 1, hg⟩)
      (I.hN.avoids_center ⟨I.c + Wall.lemma106L I.p + 1, hg⟩)).length := rfl
  have hlR_def : lR = (I.T.fullTrace I.hR (I.hN.grounded ⟨I.c + 1, hr0⟩)
      (I.hN.avoids_center ⟨I.c + 1, hr0⟩)).length := rfl
  have hcurW : cur + 6 * F + 2 * lG + 2 * lR < 2 ^ w := by rw [hsp] at hcurFit; wr_omega
  have hM_val : I.T.map.IsValid := rf.hM_valid
  have hsideIn_eq := (lpCO_rawG_eq I hpre hg).2.1
  have hF_fits : ptS.pSD + 24 < 2 ^ w ∧ ptS.pT0 + F < 2 ^ w ∧ ptS.pT1 + F < 2 ^ w ∧
      ptS.pT2 + F < 2 ^ w ∧ ptS.pLbN + F < 2 ^ w ∧
      ptS.pRawG + lG < 2 ^ w ∧ ptS.pRawR0 + lR < 2 ^ w := by
    rcases hfitsS with ⟨h0, h1, h2, h3, _, h5, _, _, _, _, _, _, _, h13, h14⟩
    exact ⟨h0, h1, h2, h3, h5, h13, h14⟩
  -- Unpack `lpCropSetupTabs` and split free arenas
  dsimp only [lpCropSetupTabs, lpCropSetupDesc]
  sep_apply (show Assn.free pOD 5 = Assn.list pOD [0, 0, 0, 0, 0] from rfl)
  sep_apply (show Assn.free (pOD + 17) 1 = Assn.list (pOD + 17) [0] from rfl)
  sep_apply (show Assn.free cur (lpCropPeelSideSpace ⟨I, hg, hr0, ptS⟩) =
      Assn.free cur F * Assn.free (cur + F) (F + F) * Assn.free (cur + 3 * F) lG *
      Assn.free (cur + 3 * F + lG) F * Assn.free (cur + 4 * F + lG) (F + F) *
      Assn.free (cur + 6 * F + lG) lR *
      Assn.free (cur + 6 * F + lG + lR) lG * Assn.free (cur + 6 * F + 2 * lG + lR) lR from
    lpCO_peel_free_split cur F lG lR)
  -- Read 10 setup fields
  sep_step; simp only [List.getElem_cons_zero] at hpT0; subst hpT0
  sep_step; simp only [List.getElem_cons_succ, List.getElem_cons_zero] at hpT1; subst hpT1
  sep_step; simp only [List.getElem_cons_succ, List.getElem_cons_zero] at hpT2; subst hpT2
  sep_step; simp only [List.getElem_cons_succ, List.getElem_cons_zero] at hpLbN; subst hpLbN
  sep_step; simp only [List.getElem_cons_succ, List.getElem_cons_zero] at hpRawG; subst hpRawG
  sep_step; simp only [List.getElem_cons_succ, List.getElem_cons_zero] at hpRawR0; subst hpRawR0
  sep_step; simp only [List.getElem_cons_succ, List.getElem_cons_zero] at hF_1; subst hF_1
  sep_step; simp only [List.getElem_cons_succ, List.getElem_cons_zero] at hcF; subst hcF
  sep_step; simp only [List.getElem_cons_succ, List.getElem_cons_zero] at hlenFg; subst hlenFg
  sep_step; simp only [List.getElem_cons_succ, List.getElem_cons_zero] at hlenFr0; subst hlenFr0
  -- Call 1: `peelMapScan` on `Fg`
  sep_step; sep_step
  have hc1 : cur_1 = cur + F := by wr_omega
  subst hc1; clear hcur_1
  sep_step; sep_step
  have hc2 : cur_1 = cur + 3 * F := by wr_omega
  subst hc2; clear hcur_1
  sep_step; sep_step
  have hc3 : cur_1 = cur + 3 * F + lG := by wr_omega
  subst hc3; clear hcur_1
  sep_apply (lpCO_free_to_tank (cur + F) (F + F))
  sep_step from (⟨I.T.map, Fg, I.T.centerFlag, 0⟩ : PeelMapInput)
  sep_apply (lpCO_tank_zero (cur + F + (F + F)))
  have hsideG_eq : side = (planarCropDet I).sideIn_g :=
    (lcSideMaskDet_of_scan (by assumption) (by assumption) (by assumption)).trans hsideIn_eq.symm
  subst hsideG_eq
  -- Call 2: `peelMapScan` on `Fr0`
  sep_step
  have hpOr0 : pOnCr0 = cur + 3 * F + lG := by wr_omega
  subst hpOr0; clear hpOnCr0
  sep_step
  have hc4 : cur_1 = cur + 4 * F + lG := by wr_omega
  subst hc4; clear hcur_1
  sep_step
  have hpSr0 : pSideR0 = cur + 4 * F + lG := by wr_omega
  subst hpSr0; clear hpSideR0
  sep_step
  have hc5 : cur_1 = cur + 6 * F + lG := by wr_omega
  subst hc5; clear hcur_1
  sep_step
  have hpCr0 : pCycAR0 = cur + 6 * F + lG := by wr_omega
  subst hpCr0; clear hpCycAR0
  sep_step
  have hc6 : cur_1 = cur + 6 * F + lG + lR := by wr_omega
  subst hc6; clear hcur_1
  sep_apply (lpCO_free_to_tank (cur + 4 * F + lG) (F + F))
  sep_step from (⟨I.T.map, Fr0, I.T.centerFlag, 0⟩ : PeelMapInput)
  sep_apply (lpCO_tank_zero (cur + 4 * F + lG + (F + F)))
  have hsideR0_eq : side = lcSideMaskDet I.T.map.toMap Fr0 I.T.centerFlag :=
    lcSideMaskDet_of_scan (by assumption) (by assumption) (by assumption)
  subst hsideR0_eq
  -- Call 3: `lcFlagLabels` on `Fg`
  sep_step
  have hpOR : pOmRaw = cur + 6 * F + lG + lR := by wr_omega
  subst hpOR; clear hpOmRaw
  sep_step
  have hc7 : cur_1 = cur + 6 * F + 2 * lG + lR := by dsimp [lG, lR] at *; wr_omega
  subst hc7; clear hcur_1
  sep_step from (⟨I.T.map, F, Fg⟩ : Σ M : NodeMap, ℕ × List (Fin M.F))
  -- Call 4: `lcFlagLabels` on `Fr0` (aligned)
  sep_step
  have hpOR0 : pOmR0 = cur + 6 * F + 2 * lG + lR := by wr_omega
  subst hpOR0; clear hpOmR0
  sep_step
  have hc8 : cur_1 = cur + 6 * F + 2 * lG + 2 * lR := by dsimp [lG, lR] at *; wr_omega
  subst hc8; clear hcur_1
  have hFr0A_len : (I.T.map.toMap.alignCycleToSide Fr0 I.T.centerFlag).length = lR := by
    simp [Map.alignCycleToSide, lR]
  have hFr0A_len' : Fr0.length = (I.T.map.toMap.alignCycleToSide Fr0 I.T.centerFlag).length :=
    hFr0A_len.symm
  sep_step from (⟨I.T.map, F, I.T.map.toMap.alignCycleToSide Fr0 I.T.centerFlag⟩ :
    Σ M : NodeMap, ℕ × List (Fin M.F))
  -- Write descriptor words
  sep_step; dsimp only [List.set_cons_succ, List.set_cons_zero]
  sep_step; dsimp only [List.set_cons_succ, List.set_cons_zero]
  sep_step; dsimp only [List.set_cons_succ, List.set_cons_zero]
  sep_step; dsimp only [List.set_cons_succ, List.set_cons_zero]
  sep_step; dsimp only [List.set_cons_succ, List.set_cons_zero]
  sep_step; dsimp only [List.set_cons_succ, List.set_cons_zero]
  -- Return
  refine SE.ret (v := cur + 6 * F + 2 * lG + 2 * lR) (EvalsTo.reg _) rfl rfl ?_
  dsimp only [Expr.size, Spec.withCost, lpCropPeelSideSpec]
  wr_set FgA := I.T.map.toMap.alignCycleToSide Fg I.T.centerFlag
  wr_set Fr0A := I.T.map.toMap.alignCycleToSide Fr0 I.T.centerFlag
  have hFgA_len : FgA.length = lG := by
    simp [FgA, Map.alignCycleToSide, lG]
  let QP : Assn :=
    Assn.block (cur + F + F) F * Assn.list (cur + 3 * F) (FgA.map Fin.val) *
    Assn.block (cur + 4 * F + lG + F) F * Assn.list (cur + 6 * F + lG) (Fr0A.map Fin.val)
  have hQP_blk :
      Assn.list cur (cycleMarkArray I.T.map.toMap Fg) *
      Assn.list (cur + F) (planarCropDet I).sideIn_g *
      Assn.list (cur + 3 * F + lG) (cycleMarkArray I.T.map.toMap Fr0) *
      Assn.list (cur + 4 * F + lG) (lcSideMaskDet I.T.map.toMap Fr0 I.T.centerFlag) *
      Assn.list (cur + 6 * F + lG + lR) (Fg.map fun z => I.T.map.labN z.1 - 1) *
      Assn.list (cur + 6 * F + 2 * lG + lR) (Fr0A.map fun z => I.T.map.labN z.1 - 1) * QP ≤
        Assn.block cur (lpCropPeelSideSpace ⟨I, hg, hr0, ptS⟩) := by
    have h0 : Assn.list cur (cycleMarkArray I.T.map.toMap Fg) ≤ Assn.block cur F :=
      Assn.list_le_block (cycleMarkArray_spec hM_val.1 Fg).1
    have h1 : Assn.list (cur + F) (planarCropDet I).sideIn_g ≤ Assn.block (cur + F) F :=
      Assn.list_le_block (by rw [hsideIn_eq]; simp [lcSideMaskDet, F])
    have h2 : Assn.block (cur + F + F) F ≤ Assn.block (cur + F + F) F := le_rfl
    have h3 : Assn.list (cur + 3 * F) (FgA.map Fin.val) ≤ Assn.block (cur + 3 * F) lG :=
      Assn.list_le_block (by simp [hFgA_len])
    have h4 : Assn.list (cur + 3 * F + lG) (cycleMarkArray I.T.map.toMap Fr0) ≤
        Assn.block (cur + 3 * F + lG) F := Assn.list_le_block (cycleMarkArray_spec hM_val.1 Fr0).1
    have h5 : Assn.list (cur + 4 * F + lG) (lcSideMaskDet I.T.map.toMap Fr0 I.T.centerFlag) ≤
        Assn.block (cur + 4 * F + lG) F := Assn.list_le_block (by simp [lcSideMaskDet, F])
    have h6 : Assn.block (cur + 4 * F + lG + F) F ≤ Assn.block (cur + 4 * F + lG + F) F := le_rfl
    have h7 : Assn.list (cur + 6 * F + lG) (Fr0A.map Fin.val) ≤ Assn.block (cur + 6 * F + lG) lR :=
      Assn.list_le_block (by simp [hFr0A_len])
    have h8 : Assn.list (cur + 6 * F + lG + lR) (Fg.map fun z => I.T.map.labN z.1 - 1) ≤
        Assn.block (cur + 6 * F + lG + lR) lG := Assn.list_le_block (by simp [lG])
    have h9 : Assn.list (cur + 6 * F + 2 * lG + lR) (Fr0A.map fun z => I.T.map.labN z.1 - 1) ≤
        Assn.block (cur + 6 * F + 2 * lG + lR) lR := Assn.list_le_block (by simp [hFr0A_len])
    dsimp only [QP]
    rw [lpCO_rearrP, show lpCropPeelSideSpace ⟨I, hg, hr0, ptS⟩ =
      F + F + F + lG + F + F + F + lR + lG + lR by wr_omega]
    exact lpCS_bstep' (lpCS_bstep' (lpCS_bstep' (lpCS_bstep' (lpCS_bstep' (lpCS_bstep'
      (lpCS_bstep' (lpCS_bstep' (lpCS_bstep' h0 h1 (by wr_omega)) h2 (by wr_omega)) h3 (by wr_omega))
      h4 (by wr_omega)) h5 (by wr_omega)) h6 (by wr_omega)) h7 (by wr_omega)) h8 (by wr_omega)) h9 (by wr_omega)
  refine le_trans ?_ (Assn.mul_le_mul_of_le
    (Assn.le_iSup_of pOD (Assn.le_iSup_of cur (Assn.le_iSup_of QP le_rfl))) le_rfl)
  dsimp only [lpCropSetupTabs, lpCropSetupDesc, QP] at hQP_blk ⊢
  sep_entail
  unfold peelMapScanCost markCycleFlagsCost traceSideScanCost alignCycleBySideCost lcFlagLabelsCost
  wr_omega

end MinorDecomp
