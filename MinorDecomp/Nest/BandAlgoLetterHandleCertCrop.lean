/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MinorDecomp.Nest.BandAlgoLetterHandleCertRing
public import MinorDecomp.Nest.Lemma107LetterHandleSetupEx
public import MinorDecomp.Nest.Lemma107LetterHandleRun
import all MinorDecomp.Nest.InnerCropRing
import Mathlib.Data.List.FinRange
import Mathlib.Data.List.GetD
import MinorDecomp.Wram.FastArithHook

/-!
# The computed restriction of a handle band is the restriction of Lemma 10.7

Lemma 10.7 (`lem:band-step`) of M. Hajiaghayi and M. JafariRaviz, *Graph Minor
Decomposition in Almost-Linear Time*, in the handle case, restricts the cylinder at the cycle `C_g`
and cuts the paths of the two families at the restriction points of their radial paths. The program
computes this restriction as `letterHandleCropDet idx`. Here we show that it is the restriction of
the math (`LetterHandleCrop`, from `letterHandleCrop_of_rc`): the cycle restriction is the planar
restriction `rc` (`letterRingCropDet_cert`), the restriction indices are the last places of the
radial paths on `Ω_g`, the boundaries are the planar boundaries `letterPlanarX`, `letterPlanarY` of
each family, and the cut paths form the transactions `letterCropTx` (`letterHandleCropDet_cert`).

1. We first read the input of Lemma 10.7 for a handle (`LetterHandlePre`): the linkage pairs of
   `[handle]` are the radial path pairs of the handle (`surfaceWordPairs_handle_eq`).
2. For every restriction `rc` at `C_g`, the restriction points are the last places of the radial
   paths on `Ω_g`, so the math's restriction exists at `rc` with these restriction points
   (`letterHandleCrop_at`).
3. The radial paths meet the cycle in the order of `letterHandleAll`, which starts with the `X`
   radial paths of `A` and then those of `B`. So the restriction points of the radial paths `0`,
   `r - 1` and `r` (the radial paths `X^A_0`, `X^A_{r-1}` and `X^B_0`) come in this order along
   `Ω_g` (`letterHandle_ord`). This is the order test of the cycle restriction.
4. Every field of `letterHandleCropDet idx` then matches.
-/

namespace MinorDecomp

open MinorDecomp.Nest MinorDecomp.Wall MinorDecomp.Wram MinorDecomp.LetterKind

public section

/-! ## 1. The input of Lemma 10.7 for a handle -/

/-- The linkage pairs of the word `[handle]` are the radial path pairs of a handle whose block
position `i` is radial path `i`. -/
theorem surfaceWordPairs_handle_eq {K r : ℕ} (hK : (BandKind.letter .handle).blocks * r ≤ K) :
    surfaceWordPairs [.handle] r =
      bandRayPairs (.letter .handle) r (fun i => ⟨i.1, lt_of_lt_of_le i.2 hK⟩) := by
  have hmem : ∀ q ∈ surfaceWordPairs [.handle] r, q.1 < 4 * r ∧ q.2 < 4 * r := by
    intro q hq
    simp only [surfaceWordPairs, surfaceWordPairsAux, List.append_nil, List.mem_append,
      List.mem_map, List.mem_range] at hq
    rcases hq with (⟨j, hj, rfl⟩ | ⟨j, hj, rfl⟩) <;> constructor <;> dsimp only <;> wr_omega
  unfold bandRayPairs BandKind.pairs
  symm
  conv_rhs => rw [← List.map_id (surfaceWordPairs [.handle] r)]
  apply List.map_congr_left
  intro q hq
  have h := hmem q hq
  have h1 : q.1 < (BandKind.letter .handle).blocks * r := by rw [letterHandle_blocks]; exact h.1
  have h2 : q.2 < (BandKind.letter .handle).blocks * r := by rw [letterHandle_blocks]; exact h.2
  simp [blkIdx, h1, h2]

/-- The block positions of a handle as radial paths of the cylinder: position `i` is radial path
`i`. -/
abbrev lhBlk (idx : Lemma107Idx) (hK : (BandKind.letter .handle).blocks * idx.r ≤ idx.K) :
    Fin ((BandKind.letter .handle).blocks * idx.r) → Fin idx.K :=
  fun i => ⟨i.1, lt_of_lt_of_le i.2 hK⟩

/-- **The input of Lemma 10.7 for a handle**, read off `Lemma107Pre`: the facts the restriction
uses, with the linkage stated on the radial path pairs of the handle. -/
structure LetterHandlePre (idx : Lemma107Idx) : Prop where
  hn : 10 ≤ idx.n
  hS : idx.S.IsValid
  hCyl : idx.R.IsCylindrical
  hs : 0 < idx.s
  hc_room : idx.c + wallBandStepD idx.p * idx.n < idx.s
  hP : idx.T.IsRays idx.hR idx.arcChoice idx.hN hs idx.P
  hK : (BandKind.letter .handle).blocks * idx.r ≤ idx.K
  hr : wallBandStepD idx.p * idx.n ≤ idx.r
  hlink : IsRayLinkage idx.S idx.P (bandRayPairs (.letter .handle) idx.r (lhBlk idx hK)) idx.L
    (idx.T.ringOuter idx.hR idx.arcChoice idx.hN ⟨idx.c, bandStep_c_lt hn hc_room⟩)
  hgap : StrictMono idx.gap
  hin : ∀ k (i : Fin ((BandKind.letter .handle).blocks * idx.r)), i.1 < (idx.gap k).1

/-- `Lemma107Pre` for a handle gives `LetterHandlePre`. -/
theorem letterHandlePre_of (idx : Lemma107Idx) (hℓ : idx.ℓ = .handle)
    (hpre : Lemma107Pre wallBandStepD idx) : LetterHandlePre idx := by
  obtain ⟨-, hn, hS, -, hCyl, hs, hc, hP, hc_room, hr, hK0, hlink0, hgap, hgap_ge⟩ := hpre
  have hbc : SurfaceWord.blockCount [SurfaceLetter.handle] = (BandKind.letter .handle).blocks :=
    rfl
  have hK : (BandKind.letter .handle).blocks * idx.r ≤ idx.K := by
    rw [hℓ, hbc] at hK0; exact hK0
  refine ⟨hn, hS, hCyl, hs, hc_room, hP, hK, hr, ?_, hgap, ?_⟩
  · rw [hℓ, surfaceWordPairs_handle_eq hK] at hlink0
    exact hlink0
  · intro k i
    have h1 := hgap_ge k
    rw [hℓ, hbc] at h1
    exact lt_of_lt_of_le i.2 h1

/-! ## 2. The radial paths, the paths and the restriction points of a handle -/

/-- Path `j` of family `φ`: path `φ r + j` of the linkage. -/
abbrev lhPaths (idx : Lemma107Idx) : Fin 2 → Fin idx.r → Path :=
  fun φ j => idx.L.getD (φ.1 * idx.r + j.1) ⟨[], []⟩

/-- The `X` radial path `j` of family `φ`. -/
abbrev lhRadX (idx : Lemma107Idx) (hK : (BandKind.letter .handle).blocks * idx.r ≤ idx.K) :
    Fin 2 → Fin idx.r → Path :=
  fun φ j => idx.P (letterHBlkX (lhBlk idx hK) φ j)

/-- The `Y` radial path `j` of family `φ`. -/
abbrev lhRadY (idx : Lemma107Idx) (hK : (BandKind.letter .handle).blocks * idx.r ≤ idx.K) :
    Fin 2 → Fin idx.r → Path :=
  fun φ j => idx.P (letterHBlkY (lhBlk idx hK) φ j)

/-- The gap radial paths. -/
abbrev lhRadG (idx : Lemma107Idx) : Fin idx.n → Path := fun k => idx.P (idx.gap k)

/-- The restriction index of a path: its last place on the list `Ω`. -/
abbrev lhB0 (idx : Lemma107Idx) (Ω : List ℕ) (Q : Path) : ℕ :=
  lastIdxInMask (markListMask idx.S.graph.n Ω) Q.verts

/-- The `X` radial path `j` of family `φ` is radial path `φ r + j`. -/
theorem lhRadX_eq (idx : Lemma107Idx) (hK : (BandKind.letter .handle).blocks * idx.r ≤ idx.K)
    (φ : Fin 2) (j : Fin idx.r) : lhRadX idx hK φ j = lhRay idx (lhRayX idx.r φ j.1) := by
  rw [lhRay_of_lt idx (show lhRayX idx.r φ j.1 < idx.K from (letterHBlkX (lhBlk idx hK) φ j).2)]
  rfl

/-- The `Y` radial path `j` of family `φ` is radial path `(3 + φ) r - 1 - j`. -/
theorem lhRadY_eq (idx : Lemma107Idx) (hK : (BandKind.letter .handle).blocks * idx.r ≤ idx.K)
    (φ : Fin 2) (j : Fin idx.r) : lhRadY idx hK φ j = lhRay idx (lhRayY idx.r φ j.1) := by
  rw [lhRay_of_lt idx (show lhRayY idx.r φ j.1 < idx.K from (letterHBlkY (lhBlk idx hK) φ j).2)]
  rfl

/-- **The math's restriction exists at every restriction `rc` at `C_g`**, with the restriction
points the last places of the radial paths on `Ω_g`. These are the restriction points of
`cropOrthogonalRadialAtRing` (`letterRing_lastIdx`), so `letterHandleCrop_of_rc` applies, with the
facts on the linkage from `Lemma107LetterHandleIn`. -/
theorem letterHandleCrop_at {idx : Lemma107Idx} (H : LetterHandlePre idx)
    (rc : RingCropData idx.T idx.hR idx.arcChoice idx.hN
      ⟨idx.c + Wall.lemma106L idx.p + 1, bandStep_g_lt H.hn H.hc_room⟩) :
    Nonempty (LetterHandleCrop idx.T idx.hR idx.arcChoice H.hn H.hs idx.hN H.hc_room
      (lhPaths idx) (lhRadX idx H.hK) (lhRadY idx H.hK) (lhRadG idx) rc
      (fun φ j => lhB0 idx rc.Ω_g (lhRadX idx H.hK φ j))
      (fun φ j => lhB0 idx rc.Ω_g (lhRadY idx H.hK φ j))) := by
  have hblk : StrictMono (lhBlk idx H.hK) := fun a b hab => hab
  have hL : idx.L.length = ((BandKind.letter .handle).pairs idx.r).length := by
    rw [H.hlink.2.1.1, bandRayPairs, List.length_map]
  have hR_disj : ∀ a b : Fin (letterHandleSel (lhBlk idx H.hK)).length, a ≠ b →
      Disjoint {v | v ∈ (idx.P (letterHandleSel (lhBlk idx H.hK))[a]).verts}
        {v | v ∈ (idx.P (letterHandleSel (lhBlk idx H.hK))[b]).verts} := by
    intro a b hab
    refine H.hP.2.1 _ _ fun h => hab (Fin.ext ?_)
    exact (List.Nodup.getElem_inj_iff (letterHandleSel_nodup _ hblk)).mp h
  have hg_pos : 0 < idx.c + Wall.lemma106L idx.p + 1 := by wr_omega
  have hX := fun φ j => letterRing_lastIdx idx.T idx.hR H.hCyl idx.arcChoice H.hs idx.hN _ hg_pos
    rc (H.hP.1 (letterHBlkX (lhBlk idx H.hK) φ j))
  have hY := fun φ j => letterRing_lastIdx idx.T idx.hR H.hCyl idx.arcChoice H.hs idx.hN _ hg_pos
    rc (H.hP.1 (letterHBlkY (lhBlk idx H.hK) φ j))
  exact letterHandleCrop_of_rc idx.T H.hS idx.hR H.hCyl idx.arcChoice H.hn H.hs idx.hN H.hc_room
    H.hr (lhPaths idx) (lhRadX idx H.hK) (lhRadY idx H.hK) (lhRadG idx)
    (fun _ _ => H.hP.1 _) (fun _ _ => H.hP.1 _) (fun _ => H.hP.1 _)
    (letterHandle_all_disj H.hP hblk H.hgap H.hin) (letterHandle_all_cyc H.hP hblk H.hgap H.hin)
    idx.L (fun t : Fin (letterHandleSel (lhBlk idx H.hK)).length =>
      idx.P (letterHandleSel (lhBlk idx H.hK))[t])
    (letterHandle_L_path hL H.hlink) (letterHandle_L_disj' hL H.hlink) (fun _ => H.hP.1 _) hR_disj
    (letterHandle_cot H.hlink) (fun φ => letterHandle_P_in_crop hL H.hlink hblk φ)
    (letterHandle_P_disj H.hlink) rc _ _
    (fun φ j => (hX φ j).1) (fun φ j => (hY φ j).1)
    (fun φ j => (hX φ j).2.2.1) (fun φ j => (hY φ j).2.2.1)
    (fun φ j => (hX φ j).2.2.2) (fun φ j => (hY φ j).2.2.2)

/-! ## 3. The order of the restriction points -/

/-- **The restriction points of the radial paths `0`, `r - 1` and `r` come in this order along
`Ω_g`**, for every restriction `rc` at `C_g`. These radial paths are the radial paths `X^A_0`,
`X^A_{r-1}` and `X^B_0`, at the places `0`, `r - 1` and `r` of `letterHandleAll`. Their contacts
with the cycle lie in disjoint intervals of the turned cycle in this order (`hcont_g` of the math's
restriction at `rc`), so their restriction points come in this order along `Ω_g` (`letter_LΩ_lt`).
-/
theorem letterHandle_ord {idx : Lemma107Idx} (H : LetterHandlePre idx)
    (rc : RingCropData idx.T idx.hR idx.arcChoice idx.hN
      ⟨idx.c + Wall.lemma106L idx.p + 1, bandStep_g_lt H.hn H.hc_room⟩) :
    (rc.Ω_g.rotate (rc.Ω_g.idxOf (letterRingPt idx rc.Ω_g 0))).idxOf
        (letterRingPt idx rc.Ω_g (idx.r - 1)) <
      (rc.Ω_g.rotate (rc.Ω_g.idxOf (letterRingPt idx rc.Ω_g 0))).idxOf
        (letterRingPt idx rc.Ω_g idx.r) := by
  obtain ⟨lcr⟩ := letterHandleCrop_at H rc
  have hr2 := lcr.hmP2
  have hpt : ∀ φ (j : Fin idx.r),
      letterRingPt idx rc.Ω_g (φ.1 * idx.r + j.1) =
        (lhRadX idx H.hK φ j).verts[lhB0 idx rc.Ω_g (lhRadX idx H.hK φ j)]'(Nat.lt_of_succ_lt
          (lcr.hbX0 φ j)) := by
    intro φ j
    have h := lhRadX_eq idx H.hK φ j
    unfold letterRingPt
    rw [← show lhRayX idx.r φ j.1 = φ.1 * idx.r + j.1 from rfl, ← h,
      List.getD_eq_getElem _ _ (Nat.lt_of_succ_lt (lcr.hbX0 φ j))]
  have h0 := hpt 0 ⟨0, by wr_omega⟩
  have h1 := hpt 0 ⟨idx.r - 1, by wr_omega⟩
  have h2 := hpt 1 ⟨0, by wr_omega⟩
  simp only [Fin.val_zero, Fin.val_one, zero_mul, one_mul, zero_add, add_zero] at h0 h1 h2
  rw [h0, h1, h2]
  have hall_len : (letterHandleAll (lhRadX idx H.hK) (lhRadY idx H.hK) (lhRadG idx)).length =
      4 * idx.r + idx.n := letterHandleAll_length _ _ _
  refine letter_LΩ_lt rc (fun t : Fin (4 * idx.r + idx.n) =>
      (letterHandleAll (lhRadX idx H.hK) (lhRadY idx H.hK) (lhRadG idx))[t.1]'(by
        rw [hall_len]; exact t.2))
    lcr.hhi_g lcr.hcont_g (t₀ := ⟨0, by wr_omega⟩) (t₁ := ⟨idx.r - 1, by wr_omega⟩)
    (t₂ := ⟨idx.r, by wr_omega⟩) (Fin.mk_lt_mk.mpr (by wr_omega)) (Fin.mk_lt_mk.mpr (by wr_omega))
    ?_ (lcr.hbX0_Ω 0 ⟨0, by wr_omega⟩) ?_ (lcr.hbX0_Ω 0 ⟨idx.r - 1, by wr_omega⟩) ?_
    (lcr.hbX0_Ω 1 ⟨0, by wr_omega⟩)
  · rw [letterHandleAll_getX0 (radY₀ := lhRadY idx H.hK) (radG := lhRadG idx) ⟨0, by wr_omega⟩]
    exact List.getElem_mem _
  · rw [letterHandleAll_getX0 (radY₀ := lhRadY idx H.hK) (radG := lhRadG idx)
      ⟨idx.r - 1, by wr_omega⟩]
    exact List.getElem_mem _
  · have h := letterHandleAll_getX1 (radX₀ := lhRadX idx H.hK) (radY₀ := lhRadY idx H.hK)
      (radG := lhRadG idx) ⟨0, by wr_omega⟩
    simp only [add_zero] at h
    rw [h]
    exact List.getElem_mem _

/-! ## 4. The certificate of the restriction -/

/-- The labels `Ω_g` of a restriction at `C_g` are vertices of the graph: they are track nodes of
`Γ_g`, which lie in the inner graph, a subgraph of the graph (`inner_outer_partition`). -/
theorem letterRing_Ω_lt {S : Society} {R : Rendition} (T : TracedMap S R)
    (hR : R.IsRendition S) (hCyl : R.IsCylindrical) (arcChoice : Fin R.cells.length → Bool)
    {s : ℕ} {C : Fin s → Cycle} (hN : T.IsNest hR C) (g : Fin s)
    (rc : RingCropData T hR arcChoice hN g) {v : ℕ} (hv : v ∈ rc.Ω_g) : v < S.graph.n := by
  have hI := (T.inner_outer_partition hR hCyl arcChoice
    (onDiskSide_or_onOuterSide_posTrace T hR hN g).1
    (onDiskSide_or_onOuterSide_posTrace T hR hN g).2.1).1
  rw [← rc.hΓ_eq] at hI
  exact hI.1 v (Or.inl (Or.inl ((rc.hΩ_track v).mp hv)))

/-- The cycle restriction of a handle band is the cycle restriction with `4r` block radial paths. -/
private theorem letterHandleCropDet_ring (idx : Lemma107Idx) :
    (letterHandleCropDet idx).ring = letterRingCropDet idx (4 * idx.r) := by
  unfold letterHandleCropDet
  dsimp only

/-- The restriction index of the `X` radial path `j` of family `φ` is that of its radial path. -/
private theorem letterHandleCropDet_bX0 (idx : Lemma107Idx) (φ : Fin 2) (j : ℕ) :
    (letterHandleCropDet idx).bX0 φ j =
      (letterRingCropDet idx (4 * idx.r)).b0.getD (lhRayX idx.r φ j) 0 := by
  unfold letterHandleCropDet
  dsimp only

/-- The restriction index of the `Y` radial path `j` of family `φ` is that of its radial path. -/
private theorem letterHandleCropDet_bY0 (idx : Lemma107Idx) (φ : Fin 2) (j : ℕ) :
    (letterHandleCropDet idx).bY0 φ j =
      (letterRingCropDet idx (4 * idx.r)).b0.getD (lhRayY idx.r φ j) 0 := by
  unfold letterHandleCropDet
  dsimp only

/-- The boundaries of family `φ` in `S_g` are its boundaries in `G`, read through `vInv`. -/
private theorem letterHandleCropDet_X_sub (idx : Lemma107Idx) (φ : Fin 2) :
    (letterHandleCropDet idx).X_sub φ = ((letterHandleCropDet idx).X_g φ).map
      (fun v => (letterRingCropDet idx (4 * idx.r)).vInv.getD v 0) := by
  unfold letterHandleCropDet
  dsimp only

/-- The boundaries of family `φ` in `S_g` are its boundaries in `G`, read through `vInv`. -/
private theorem letterHandleCropDet_Y_sub (idx : Lemma107Idx) (φ : Fin 2) :
    (letterHandleCropDet idx).Y_sub φ = ((letterHandleCropDet idx).Y_g φ).map
      (fun v => (letterRingCropDet idx (4 * idx.r)).vInv.getD v 0) := by
  unfold letterHandleCropDet
  dsimp only

/-- The boundaries of family `φ`, as the program computes them. -/
private theorem letterHandleCropDet_banks (idx : Lemma107Idx) (φ : Fin 2) :
    ((letterHandleCropDet idx).X_g φ, (letterHandleCropDet idx).Y_g φ) =
      cropBanksDet (letterRingCropDet idx (4 * idx.r)).Ω_g
        ((lhRay idx (lhRayX idx.r φ 0)).verts.getD ((letterHandleCropDet idx).bX0 φ 0) 0)
        ((lhRay idx (lhRayX idx.r φ (idx.r - 1))).verts.getD
          ((letterHandleCropDet idx).bX0 φ (idx.r - 1)) 0)
        ((lhRay idx (lhRayY idx.r φ (idx.r - 1))).verts.getD
          ((letterHandleCropDet idx).bY0 φ (idx.r - 1)) 0)
        ((lhRay idx (lhRayY idx.r φ 0)).verts.getD ((letterHandleCropDet idx).bY0 φ 0) 0) := by
  unfold letterHandleCropDet
  dsimp only

/-- The cut paths of family `φ`, as the program computes them. -/
private theorem letterHandleCropDet_P_crop (idx : Lemma107Idx) (φ : Fin 2) :
    (letterHandleCropDet idx).P_crop φ = ⟨(List.range idx.r).map fun j =>
      cropLinkagePathDet ((letterHandleCropDet idx).bX0 φ j) ((letterHandleCropDet idx).bY0 φ j)
        (letterRingCropDet idx (4 * idx.r)).vInv (letterRingCropDet idx (4 * idx.r)).eInv
        (idx.L.getD (lhRayX idx.r φ j) ⟨[], []⟩)⟩ := by
  unfold letterHandleCropDet
  dsimp only

/-- The `X` radial paths of a handle are among its first `4r` radial paths. -/
private theorem lhRayX_lt {r : ℕ} (φ : Fin 2) {j : ℕ} (hj : j < r) : lhRayX r φ j < 4 * r := by
  have : φ.1 * r ≤ 1 * r := Nat.mul_le_mul_right _ (by wr_omega)
  simp only [lhRayX]
  wr_omega

/-- The `Y` radial paths of a handle are among its first `4r` radial paths. -/
private theorem lhRayY_lt {r : ℕ} (φ : Fin 2) {j : ℕ} (hj : j < r) : lhRayY r φ j < 4 * r := by
  have : (3 + φ.1) * r ≤ 4 * r := Nat.mul_le_mul_right _ (by wr_omega)
  simp only [lhRayY]
  wr_omega

/-- The math's restriction of a handle band at a restriction `rc` at `C_g`, with the restriction
points the last places of the radial paths on `Ω_g`. -/
abbrev LetterHandleCropAt {idx : Lemma107Idx} (H : LetterHandlePre idx)
    (rc : RingCropData idx.T idx.hR idx.arcChoice idx.hN
      ⟨idx.c + Wall.lemma106L idx.p + 1, bandStep_g_lt H.hn H.hc_room⟩) : Type :=
  LetterHandleCrop idx.T idx.hR idx.arcChoice H.hn H.hs idx.hN H.hc_room
    (lhPaths idx) (lhRadX idx H.hK) (lhRadY idx H.hK) (lhRadG idx) rc
    (fun φ j => lhB0 idx rc.Ω_g (lhRadX idx H.hK φ j))
    (fun φ j => lhB0 idx rc.Ω_g (lhRadY idx H.hK φ j))

/-- The restriction index of the `X` radial path `j` of family `φ` is its last place on `Ω_g`: it is
the restriction index of its radial path in the certified cycle restriction. -/
private theorem lhCrop_bX {idx : Lemma107Idx} (H : LetterHandlePre idx)
    (ring : LetterRingCropCert idx H.hn H.hc_room (4 * idx.r)) (φ : Fin 2) {j : ℕ}
    (hj : j < idx.r) :
    (letterHandleCropDet idx).bX0 φ j = lhB0 idx ring.rc.Ω_g (lhRadX idx H.hK φ ⟨j, hj⟩) := by
  rw [(lhRadX_eq idx H.hK φ ⟨j, hj⟩ : lhRadX idx H.hK φ ⟨j, hj⟩ = lhRay idx (lhRayX idx.r φ j)),
    letterHandleCropDet_bX0]
  exact ring.hb0_eq _ (lhRayX_lt φ hj)

/-- The restriction index of the `Y` radial path `j` of family `φ` is its last place on `Ω_g`: it is
the restriction index of its radial path in the certified cycle restriction. -/
private theorem lhCrop_bY {idx : Lemma107Idx} (H : LetterHandlePre idx)
    (ring : LetterRingCropCert idx H.hn H.hc_room (4 * idx.r)) (φ : Fin 2) {j : ℕ}
    (hj : j < idx.r) :
    (letterHandleCropDet idx).bY0 φ j = lhB0 idx ring.rc.Ω_g (lhRadY idx H.hK φ ⟨j, hj⟩) := by
  rw [(lhRadY_eq idx H.hK φ ⟨j, hj⟩ : lhRadY idx H.hK φ ⟨j, hj⟩ = lhRay idx (lhRayY idx.r φ j)),
    letterHandleCropDet_bY0]
  exact ring.hb0_eq _ (lhRayY_lt φ hj)

/-- The restriction point the program reads off the `X` radial path `j` of family `φ` is the math's
restriction point. -/
private theorem lhCrop_ptX {idx : Lemma107Idx} (H : LetterHandlePre idx)
    (ring : LetterRingCropCert idx H.hn H.hc_room (4 * idx.r)) (lcr : LetterHandleCropAt H ring.rc)
    (φ : Fin 2) {j : ℕ} (hj : j < idx.r) :
    (lhRay idx (lhRayX idx.r φ j)).verts.getD ((letterHandleCropDet idx).bX0 φ j) 0 =
      (lhRadX idx H.hK φ ⟨j, hj⟩).verts[lhB0 idx ring.rc.Ω_g (lhRadX idx H.hK φ ⟨j, hj⟩)]'(
        Nat.lt_of_succ_lt (lcr.hbX0 φ ⟨j, hj⟩)) := by
  rw [lhCrop_bX H ring φ hj, ← (lhRadX_eq idx H.hK φ ⟨j, hj⟩ :
    lhRadX idx H.hK φ ⟨j, hj⟩ = lhRay idx (lhRayX idx.r φ j)),
    List.getD_eq_getElem _ _ (Nat.lt_of_succ_lt (lcr.hbX0 φ ⟨j, hj⟩))]

/-- The restriction point the program reads off the `Y` radial path `j` of family `φ` is the math's
restriction point. -/
private theorem lhCrop_ptY {idx : Lemma107Idx} (H : LetterHandlePre idx)
    (ring : LetterRingCropCert idx H.hn H.hc_room (4 * idx.r)) (lcr : LetterHandleCropAt H ring.rc)
    (φ : Fin 2) {j : ℕ} (hj : j < idx.r) :
    (lhRay idx (lhRayY idx.r φ j)).verts.getD ((letterHandleCropDet idx).bY0 φ j) 0 =
      (lhRadY idx H.hK φ ⟨j, hj⟩).verts[lhB0 idx ring.rc.Ω_g (lhRadY idx H.hK φ ⟨j, hj⟩)]'(
        Nat.lt_of_succ_lt (lcr.hbY0 φ ⟨j, hj⟩)) := by
  rw [lhCrop_bY H ring φ hj, ← (lhRadY_eq idx H.hK φ ⟨j, hj⟩ :
    lhRadY idx H.hK φ ⟨j, hj⟩ = lhRay idx (lhRayY idx.r φ j)),
    List.getD_eq_getElem _ _ (Nat.lt_of_succ_lt (lcr.hbY0 φ ⟨j, hj⟩))]

/-- `cropBanksDet` at the restriction points of a planar family is the pair of its planar
boundaries. -/
private theorem cropBanksDet_letterPlanar {S : Society} {R : Rendition} {T : TracedMap S R}
    {hR : R.IsRendition S} {arcChoice : Fin R.cells.length → Bool} {s : ℕ} {C : Fin s → Cycle}
    {hN : T.IsNest hR C} {g : Fin s} (rc : RingCropData T hR arcChoice hN g) {mP : ℕ}
    (hmP : 2 ≤ mP) (radX₀ radY₀ : Fin mP → Path) (bX0 bY0 : Fin mP → ℕ)
    (hbX0 : ∀ i, bX0 i + 1 < (radX₀ i).verts.length)
    (hbY0 : ∀ i, bY0 i + 1 < (radY₀ i).verts.length) :
    cropBanksDet rc.Ω_g
        ((radX₀ ⟨0, by wr_omega⟩).verts[bX0 ⟨0, by wr_omega⟩]'(Nat.lt_of_succ_lt (hbX0 ⟨0, by wr_omega⟩)))
        ((radX₀ ⟨mP - 1, by wr_omega⟩).verts[bX0 ⟨mP - 1, by wr_omega⟩]'(Nat.lt_of_succ_lt
          (hbX0 ⟨mP - 1, by wr_omega⟩)))
        ((radY₀ ⟨mP - 1, by wr_omega⟩).verts[bY0 ⟨mP - 1, by wr_omega⟩]'(Nat.lt_of_succ_lt
          (hbY0 ⟨mP - 1, by wr_omega⟩)))
        ((radY₀ ⟨0, by wr_omega⟩).verts[bY0 ⟨0, by wr_omega⟩]'(Nat.lt_of_succ_lt (hbY0 ⟨0, by wr_omega⟩))) =
      (letterPlanarX rc hmP radX₀ bX0 hbX0, letterPlanarY rc hmP radX₀ radY₀ bX0 bY0 hbX0 hbY0) := by
  unfold cropBanksDet letterPlanarX letterPlanarY
  rfl

/-- **The boundaries the program computes for family `φ` are the planar boundaries of the math**:
the program applies `cropBanksDet` to its restriction points, which are those of the math
(`lhCrop_ptX`, `lhCrop_ptY`), on the cycle `Ω_g` of the math's restriction. -/
private theorem lhCrop_banks {idx : Lemma107Idx} (H : LetterHandlePre idx)
    (ring : LetterRingCropCert idx H.hn H.hc_room (4 * idx.r)) (lcr : LetterHandleCropAt H ring.rc)
    (φ : Fin 2) :
    ((letterHandleCropDet idx).X_g φ, (letterHandleCropDet idx).Y_g φ) =
      (letterPlanarX ring.rc lcr.hmP2 (lhRadX idx H.hK φ)
        (fun j => lhB0 idx ring.rc.Ω_g (lhRadX idx H.hK φ j)) (lcr.hbX0 φ),
       letterPlanarY ring.rc lcr.hmP2 (lhRadX idx H.hK φ) (lhRadY idx H.hK φ)
        (fun j => lhB0 idx ring.rc.Ω_g (lhRadX idx H.hK φ j))
        (fun j => lhB0 idx ring.rc.Ω_g (lhRadY idx H.hK φ j)) (lcr.hbX0 φ) (lcr.hbY0 φ)) := by
  have hr2 := lcr.hmP2
  rw [letterHandleCropDet_banks, lhCrop_ptX H ring lcr φ (j := 0) (by wr_omega),
    lhCrop_ptX H ring lcr φ (j := idx.r - 1) (by wr_omega),
    lhCrop_ptY H ring lcr φ (j := idx.r - 1) (by wr_omega),
    lhCrop_ptY H ring lcr φ (j := 0) (by wr_omega), ring.hΩ_eq]
  exact cropBanksDet_letterPlanar ring.rc lcr.hmP2 (lhRadX idx H.hK φ) (lhRadY idx H.hK φ)
    (fun j => lhB0 idx ring.rc.Ω_g (lhRadX idx H.hK φ j))
    (fun j => lhB0 idx ring.rc.Ω_g (lhRadY idx H.hK φ j)) (lcr.hbX0 φ) (lcr.hbY0 φ)

/-- The boundaries of a planar family lie on `Ω_g`: they are slices of a turn of `Ω_g`. -/
private theorem letterPlanarX_sub {S : Society} {R : Rendition} {T : TracedMap S R}
    {hR : R.IsRendition S} {arcChoice : Fin R.cells.length → Bool} {s : ℕ} {C : Fin s → Cycle}
    {hN : T.IsNest hR C} {g : Fin s} (rc : RingCropData T hR arcChoice hN g) {mP : ℕ}
    (hmP : 2 ≤ mP) (radX₀ : Fin mP → Path) (bX0 : Fin mP → ℕ)
    (hbX0 : ∀ i, bX0 i + 1 < (radX₀ i).verts.length) :
    ∀ v ∈ letterPlanarX rc hmP radX₀ bX0 hbX0, v ∈ rc.Ω_g :=
  fun _ hv => List.mem_rotate.mp (List.mem_of_mem_take hv)

/-- The boundaries of a planar family lie on `Ω_g`: they are slices of a turn of `Ω_g`. -/
private theorem letterPlanarY_sub {S : Society} {R : Rendition} {T : TracedMap S R}
    {hR : R.IsRendition S} {arcChoice : Fin R.cells.length → Bool} {s : ℕ} {C : Fin s → Cycle}
    {hN : T.IsNest hR C} {g : Fin s} (rc : RingCropData T hR arcChoice hN g) {mP : ℕ}
    (hmP : 2 ≤ mP) (radX₀ radY₀ : Fin mP → Path) (bX0 bY0 : Fin mP → ℕ)
    (hbX0 : ∀ i, bX0 i + 1 < (radX₀ i).verts.length)
    (hbY0 : ∀ i, bY0 i + 1 < (radY₀ i).verts.length) :
    ∀ v ∈ letterPlanarY rc hmP radX₀ radY₀ bX0 bY0 hbX0 hbY0, v ∈ rc.Ω_g :=
  fun _ hv => List.mem_rotate.mp (List.mem_of_mem_drop (List.mem_of_mem_take hv))

/-- Reading a list of labels of `Ω_g` through the table `vInv` of the program is reading it
through the map `vInv` of the math's restriction: the labels are vertices of the graph
(`letterRing_Ω_lt`), where the two agree. -/
private theorem lhCrop_map_vInv {idx : Lemma107Idx} (H : LetterHandlePre idx)
    (ring : LetterRingCropCert idx H.hn H.hc_room (4 * idx.r)) (l : List ℕ)
    (hl : ∀ v ∈ l, v ∈ ring.rc.Ω_g) :
    l.map (fun v => (letterRingCropDet idx (4 * idx.r)).vInv.getD v 0) = l.map ring.rc.vInv := by
  apply List.map_congr_left
  intro v hv
  exact ring.hvInv_getD v (letterRing_Ω_lt idx.T idx.hR H.hCyl idx.arcChoice idx.hN _ ring.rc
    (hl v hv))

/-- **The cut paths the program computes for family `φ` are the math's transaction of the
family**: path `j` is cut at the restriction indices of its radial paths, which are those of the
math (`lhCrop_bX`, `lhCrop_bY`), and pulled back through the tables `vInv`, `eInv`, which agree with
the maps of the math's restriction on the graph (`cropLinkagePathDet_eq`). -/
private theorem lhCrop_P {idx : Lemma107Idx} (H : LetterHandlePre idx)
    (ring : LetterRingCropCert idx H.hn H.hc_room (4 * idx.r)) (lcr : LetterHandleCropAt H ring.rc)
    (φ : Fin 2) :
    (letterHandleCropDet idx).P_crop φ =
      letterCropTx ring.rc (lhPaths idx φ) (fun j => lhB0 idx ring.rc.Ω_g (lhRadX idx H.hK φ j))
        (fun j => lhB0 idx ring.rc.Ω_g (lhRadY idx H.hK φ j)) := by
  rw [letterHandleCropDet_P_crop]
  unfold letterCropTx letterCropPath
  apply congrArg Transaction.mk
  apply List.ext_getElem (by simp)
  intro j h1 _
  have hj : j < idx.r := by simpa using h1
  simp only [List.getElem_map, List.getElem_range, List.getElem_ofFn]
  rw [lhCrop_bX H ring φ hj, lhCrop_bY H ring φ hj]
  have hQ : (idx.L.getD (lhRayX idx.r φ j) ⟨[], []⟩).IsPathIn idx.S.graph
      {v | v < idx.S.graph.n} {e | e < idx.S.graph.m} :=
    (letterHandle_L_spec H.hlink φ ⟨j, hj⟩).1
  have hcp : lhB0 idx ring.rc.Ω_g (lhRadX idx H.hK φ ⟨j, hj⟩) +
      lhB0 idx ring.rc.Ω_g (lhRadY idx H.hK φ ⟨j, hj⟩) + 1 <
        (idx.L.getD (lhRayX idx.r φ j) ⟨[], []⟩).verts.length :=
    (lcr.hcrop_P φ ⟨j, hj⟩).1
  exact cropLinkagePathDet_eq ring.rc.emb ring.hvInv_getD ring.heInv_getD hQ (by wr_omega)
    (by wr_omega)

/-- **The computed restriction of a handle band is the restriction of Lemma 10.7.** The cycle
restriction is certified (`ring`), the math's restriction `lcr` lives on its restriction `rc` with
the restriction points the last places of the radial paths on `Ω_g`, and the restriction indices,
the boundaries of each family (in `G` and in `S_g`) and the cut paths of each family are those of
the math. -/
structure LetterHandleCropCert {idx : Lemma107Idx} (H : LetterHandlePre idx) where
  ring : LetterRingCropCert idx H.hn H.hc_room (4 * idx.r)
  lcr : LetterHandleCropAt H ring.rc
  hring : (letterHandleCropDet idx).ring = letterRingCropDet idx (4 * idx.r)
  hbX0_eq : ∀ φ (j : Fin idx.r),
    (letterHandleCropDet idx).bX0 φ j.1 = lhB0 idx ring.rc.Ω_g (lhRadX idx H.hK φ j)
  hbY0_eq : ∀ φ (j : Fin idx.r),
    (letterHandleCropDet idx).bY0 φ j.1 = lhB0 idx ring.rc.Ω_g (lhRadY idx H.hK φ j)
  hX_g_eq : ∀ φ, (letterHandleCropDet idx).X_g φ =
    letterPlanarX ring.rc lcr.hmP2 (lhRadX idx H.hK φ)
      (fun j => lhB0 idx ring.rc.Ω_g (lhRadX idx H.hK φ j)) (lcr.hbX0 φ)
  hY_g_eq : ∀ φ, (letterHandleCropDet idx).Y_g φ =
    letterPlanarY ring.rc lcr.hmP2 (lhRadX idx H.hK φ) (lhRadY idx H.hK φ)
      (fun j => lhB0 idx ring.rc.Ω_g (lhRadX idx H.hK φ j))
      (fun j => lhB0 idx ring.rc.Ω_g (lhRadY idx H.hK φ j)) (lcr.hbX0 φ) (lcr.hbY0 φ)
  hX_sub_eq : ∀ φ, (letterHandleCropDet idx).X_sub φ =
    (letterPlanarX ring.rc lcr.hmP2 (lhRadX idx H.hK φ)
      (fun j => lhB0 idx ring.rc.Ω_g (lhRadX idx H.hK φ j)) (lcr.hbX0 φ)).map ring.rc.vInv
  hY_sub_eq : ∀ φ, (letterHandleCropDet idx).Y_sub φ =
    (letterPlanarY ring.rc lcr.hmP2 (lhRadX idx H.hK φ) (lhRadY idx H.hK φ)
      (fun j => lhB0 idx ring.rc.Ω_g (lhRadX idx H.hK φ j))
      (fun j => lhB0 idx ring.rc.Ω_g (lhRadY idx H.hK φ j)) (lcr.hbX0 φ) (lcr.hbY0 φ)).map
      ring.rc.vInv
  hP_crop_eq : ∀ φ, (letterHandleCropDet idx).P_crop φ =
    letterCropTx ring.rc (lhPaths idx φ) (fun j => lhB0 idx ring.rc.Ω_g (lhRadX idx H.hK φ j))
      (fun j => lhB0 idx ring.rc.Ω_g (lhRadY idx H.hK φ j))

/-- **The computed restriction of a handle band is the restriction of Lemma 10.7**. The cycle
restriction is certified by `letterRingCropDet_cert` with the order `letterHandle_ord`, and the
math's restriction at its `rc` comes from `letterHandleCrop_at`. The restriction indices of the
program are those of the cycle restriction at the radial paths of the radial paths (`lhCrop_bX`,
`lhCrop_bY`), so its boundaries (`lhCrop_banks`) and its cut paths (`lhCrop_P`) are those of the
math. -/
theorem letterHandleCropDet_cert {idx : Lemma107Idx} (H : LetterHandlePre idx) :
    Nonempty (LetterHandleCropCert H) := by
  have hr2 : 2 ≤ idx.r := by
    have h1 := bandStepD_ge_8a Wall.lemma106A Wall.lemma106L idx.p
    have h2 : 8 * 1 * 10 ≤ wallBandStepD idx.p * idx.n :=
      le_trans (Nat.mul_le_mul (Nat.mul_le_mul_left 8 (wall_lemma106A_pos idx.p)) H.hn)
        (Nat.mul_le_mul_right idx.n h1)
    have := H.hr
    wr_omega
  have h4K : 4 * idx.r ≤ idx.K := by rw [← letterHandle_blocks]; exact H.hK
  obtain ⟨ring⟩ := letterRingCropDet_cert idx H.hn H.hCyl H.hs H.hc_room H.hP h4K hr2
    (by wr_omega) (letterHandle_ord H)
  obtain ⟨lcr⟩ := letterHandleCrop_at H ring.rc
  have hX : ∀ φ, (letterHandleCropDet idx).X_g φ =
      letterPlanarX ring.rc lcr.hmP2 (lhRadX idx H.hK φ)
        (fun j => lhB0 idx ring.rc.Ω_g (lhRadX idx H.hK φ j)) (lcr.hbX0 φ) :=
    fun φ => (Prod.mk.inj (lhCrop_banks H ring lcr φ)).1
  have hY : ∀ φ, (letterHandleCropDet idx).Y_g φ =
      letterPlanarY ring.rc lcr.hmP2 (lhRadX idx H.hK φ) (lhRadY idx H.hK φ)
        (fun j => lhB0 idx ring.rc.Ω_g (lhRadX idx H.hK φ j))
        (fun j => lhB0 idx ring.rc.Ω_g (lhRadY idx H.hK φ j)) (lcr.hbX0 φ) (lcr.hbY0 φ) :=
    fun φ => (Prod.mk.inj (lhCrop_banks H ring lcr φ)).2
  refine ⟨{
    ring := ring
    lcr := lcr
    hring := letterHandleCropDet_ring idx
    hbX0_eq := fun φ j => lhCrop_bX H ring φ j.2
    hbY0_eq := fun φ j => lhCrop_bY H ring φ j.2
    hX_g_eq := hX
    hY_g_eq := hY
    hX_sub_eq := fun φ => ?_
    hY_sub_eq := fun φ => ?_
    hP_crop_eq := lhCrop_P H ring lcr }⟩
  · rw [letterHandleCropDet_X_sub, hX φ]
    exact lhCrop_map_vInv H ring _ (letterPlanarX_sub ring.rc _ _ _ _)
  · rw [letterHandleCropDet_Y_sub, hY φ]
    exact lhCrop_map_vInv H ring _ (letterPlanarY_sub ring.rc _ _ _ _ _ _ _)

end

end MinorDecomp
