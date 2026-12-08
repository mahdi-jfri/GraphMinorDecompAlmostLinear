/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MinorDecomp.Nest.BandAlgoPlanarRunCropMath
import all MinorDecomp.Nest.InnerCrop
import all MinorDecomp.Nest.InnerCropRing
import all MinorDecomp.Nest.Lemma107PlanarData
import all MinorDecomp.Nest.BandAlgoPlanarCertStrip
import Mathlib.Data.List.GetD
import MinorDecomp.Wram.FastArithHook

/-!
# Stage (a) Path, Boundary, and Strip Precondition Facts (`BandAlgoPlanarRunCropFacts`)

Constructs `PlanarCropRunFacts I` from `I.Pre lemma107PlanarD` (`planarCropRunFacts_of_pre`),
proving the boundary ordering, kept-edge/`Ω_g` validity, `CropPathOk` and `lcCropTxDet` alignment
for both `I.L` and `I.Gd`, encoding length bounds, `r0Verts` alignment, and `StripCutsSinglePre` for
Call 11 (`stripCutsSingleSpec`).
-/

namespace MinorDecomp

open WordRAM WordRAM.Sep MinorDecomp.Nest MinorDecomp.Wall MinorDecomp.Wram

/-! ## 1. Small Pure Helpers -/

private lemma path_verts_getElem_congr' {P Q : Path} (h : P = Q) {i : ℕ}
    (hp : i < P.verts.length) (hq : i < Q.verts.length) :
    P.verts[i]'hp = Q.verts[i]'hq := by
  subst h; rfl

private lemma path_first_mem' {P : Path} (h : P.verts ≠ []) : P.first ∈ P.verts := by
  have hpos : 0 < P.verts.length := List.length_pos_iff.mpr h
  unfold Path.first
  rw [List.headD_eq_head?, List.head?_eq_getElem?, List.getElem?_eq_getElem hpos]
  exact List.getElem_mem hpos

private lemma cropLinkagePathDet_congr {bA bB : ℕ} {vInv₁ vInv₂ eInv₁ eInv₂ : List ℕ}
    {Q : Path}
    (hv : ∀ v ∈ (Q.subpath bA (Q.verts.length - 1 - bB)).verts,
      vInv₁.getD v 0 = vInv₂.getD v 0)
    (he : ∀ e ∈ (Q.subpath bA (Q.verts.length - 1 - bB)).edges,
      eInv₁.getD e 0 = eInv₂.getD e 0) :
    cropLinkagePathDet bA bB vInv₁ eInv₁ Q = cropLinkagePathDet bA bB vInv₂ eInv₂ Q := by
  unfold cropLinkagePathDet pullPath
  congr 1
  · exact List.map_congr_left hv
  · exact List.map_congr_left he

private lemma cropLinkagePathDet_encode_le (bA bB : ℕ) (vInv eInv : List ℕ) (Q : Path)
    (hQ : Q.edges.length + 1 = Q.verts.length) :
    (cropLinkagePathDet bA bB vInv eInv Q).encode.length ≤ Q.encode.length := by
  simp only [cropLinkagePathDet, pullPath, Path.subpath, Path.encode, encList, List.length_append,
    List.length_cons, List.length_map, List.length_range]
  wr_omega

private lemma cropTx_encode_le (Ps : List Path) (k : ℕ) (bA bB : ℕ → ℕ) (vInv eInv : List ℕ)
    (hk : k ≤ Ps.length)
    (hPs : ∀ j (hj : j < k), (Ps[j]'(by wr_omega)).edges.length + 1 = (Ps[j]'(by wr_omega)).verts.length) :
    (Transaction.mk ((List.range k).map fun j =>
      cropLinkagePathDet (bA j) (bB j) vInv eInv (Ps.getD j ⟨[], []⟩))).encode.length ≤
    (Transaction.mk Ps).encode.length := by
  simp only [Transaction.encode, List.length_cons, Nat.add_le_add_iff_right]
  have hsplit : Ps = Ps.take k ++ Ps.drop k := (List.take_append_drop k Ps).symm
  have hflat_le : ((Ps.take k).flatMap Path.encode).length ≤ (Ps.flatMap Path.encode).length := by
    conv_rhs => rw [hsplit, List.flatMap_append, List.length_append]
    wr_omega
  refine le_trans ?_ hflat_le
  clear hsplit hflat_le
  induction k with
  | zero => simp
  | succ k ih =>
    rw [List.range_succ, List.map_append, List.map_cons, List.map_nil, List.flatMap_append,
      List.flatMap_cons, List.flatMap_nil, List.append_nil, List.length_append,
      List.take_succ_eq_append_getElem (by wr_omega), List.flatMap_append, List.flatMap_cons,
      List.flatMap_nil, List.append_nil, List.length_append, List.getD_eq_getElem _ _ (by wr_omega)]
    have h1 := ih (by wr_omega) (fun j hj => hPs j (by wr_omega))
    have h2 := cropLinkagePathDet_encode_le (bA k) (bB k) vInv eInv (Ps[k]'(by wr_omega)) (hPs k (by wr_omega))
    wr_omega

private lemma pullPath_pushPath_eq {S : Society} {R : Rendition} {T : TracedMap S R}
    {hR : R.IsRendition S} {arcChoice : Fin R.cells.length → Bool}
    {s : ℕ} {C : Fin s → Cycle} {hN : T.IsNest hR C} {g : Fin s}
    (rc : RingCropData T hR arcChoice hN g) {Q : Path}
    (hQ : Q.IsPathIn rc.S_g.graph {v | v < rc.S_g.graph.n} {e | e < rc.S_g.graph.m}) :
    pullPath rc.vInv rc.eInv (Path.mk (Q.verts.map rc.emb.vEmb) (Q.edges.map rc.emb.eEmb)) = Q := by
  cases Q with
  | mk vs es =>
    simp only [pullPath, List.map_map]
    congr 1
    · conv_rhs => rw [← List.map_id vs]
      exact List.map_congr_left fun u hu => rc.hv_left u (hQ.2.2.2.1 u hu)
    · conv_rhs => rw [← List.map_id es]
      refine List.map_congr_left fun e he => ?_
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp he
      exact rc.he_left _ (hQ.2.2.2.2 ⟨i, hi⟩).1

/-! ## 2. Boundary, Mask, and Restricted-Transaction Sub-Lemmas -/

private lemma lpCropBanks_and_masks (I : Lemma107PlanarInput) (hpre : I.Pre lemma107PlanarD)
    (cc : PlanarCropCert I)
    (inp : PlanarStepInputs I.T I.hR I.arcChoice cc.hn cc.hs I.hN I.P
      ⟨I.c, hpre.2.2.2.2.2.2.1⟩ cc.hc_room I.r I.blk I.L I.Gd I.gpairs)
    (pre : PlanarCropPreStrip I.T I.hR I.arcChoice cc.hn cc.hs I.hN cc.hc_room
      inp.P_paths inp.radX₀ inp.radY₀ inp.radG1 inp.radG2 inp.R_crop I.Gd cc.rc) :
    let cr := planarCropDet I
    (∀ i : Fin I.r, cc.bRay (I.blk ⟨i.1, by simp [BandKind.blocks]; wr_omega⟩) = pre.bX0 i) ∧
    (∀ i : Fin I.r, cc.bRay (I.blk ⟨2 * I.r - 1 - i.1, by simp [BandKind.blocks]; wr_omega⟩) = pre.bY0 i) ∧
    (∀ (j : Fin inp.kR) (a : Fin I.K), inp.R_crop j = I.P a → cc.bRay a = pre.bR j) ∧
    planarCropBankX (lemma107Planar_r_pos cc.hn cc.hr) I.P I.blk cc.rc.Ω_g cc.bRay = pre.X_g ∧
    planarCropBankY (lemma107Planar_r_pos cc.hn cc.hr) I.P I.blk cc.rc.Ω_g cc.bRay = pre.Y_g ∧
    (let L := cr.Ω_g.rotate (cr.Ω_g.idxOf cr.x0);
      L.idxOf cr.xLast < L.idxOf cr.yFirst ∧
      L.idxOf cr.yFirst < L.idxOf cr.yLast ∧
      L.idxOf cr.yLast < L.length) ∧
    (∀ e ∈ ascCompactList I.S.graph.m cr.eMask_g, ∃ h : e < I.S.graph.m,
      (I.S.graph.edge ⟨e, h⟩).1 < I.S.graph.n ∧ (I.S.graph.edge ⟨e, h⟩).2 < I.S.graph.n ∧
      cr.vMask_g.getD (I.S.graph.edge ⟨e, h⟩).1 0 ≠ 0 ∧
      cr.vMask_g.getD (I.S.graph.edge ⟨e, h⟩).2 0 ≠ 0) ∧
    (∀ v ∈ cr.Ω_g, v < I.S.graph.n ∧ cr.vMask_g.getD v 0 ≠ 0) := by
  intro cr
  have hCyl := hpre.2.2.2.2.1
  have hr_pos : 0 < I.r := lemma107Planar_r_pos cc.hn cc.hr
  have hg_lt : I.c + Wall.lemma106L I.p + 1 < I.s := bandStep_g_lt cc.hn cc.hc_room
  have hbX0_eq : ∀ i : Fin I.r,
      cc.bRay (I.blk ⟨i.1, by simp [BandKind.blocks]; wr_omega⟩) = pre.bX0 i := fun i => by
    obtain ⟨hb, hmem, hsuf⟩ := cc.hbRay (I.blk ⟨i.1, by simp [BandKind.blocks]; wr_omega⟩)
    have hrad := inp.hradX₀_eq i
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hlt' := Nat.lt_of_succ_lt (pre.hbX0 i)
      exact hsuf (pre.bX0 i) (hrad ▸ hlt') hlt
        (path_verts_getElem_congr' hrad hlt' (hrad ▸ hlt') ▸ pre.hbX0_Ω i)
    · exact pre.hbX0_suf i _ (hrad.symm ▸ hb) hgt
        (path_verts_getElem_congr' hrad.symm hb (hrad.symm ▸ hb) ▸ hmem)
  have hbY0_eq : ∀ i : Fin I.r,
      cc.bRay (I.blk ⟨2 * I.r - 1 - i.1, by simp [BandKind.blocks]; wr_omega⟩) = pre.bY0 i := fun i => by
    obtain ⟨hb, hmem, hsuf⟩ := cc.hbRay (I.blk ⟨2 * I.r - 1 - i.1, by simp [BandKind.blocks]; wr_omega⟩)
    have hrad := inp.hradY₀_eq i
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hlt' := Nat.lt_of_succ_lt (pre.hbY0 i)
      exact hsuf (pre.bY0 i) (hrad ▸ hlt') hlt
        (path_verts_getElem_congr' hrad hlt' (hrad ▸ hlt') ▸ pre.hbY0_Ω i)
    · exact pre.hbY0_suf i _ (hrad.symm ▸ hb) hgt
        (path_verts_getElem_congr' hrad.symm hb (hrad.symm ▸ hb) ▸ hmem)
  have hbR_eq : ∀ (j : Fin inp.kR) (a : Fin I.K), inp.R_crop j = I.P a → cc.bRay a = pre.bR j := by
    intro j a hja; obtain ⟨hb, hmem, hsuf⟩ := cc.hbRay a
    exact pre.bR_eq_of_last j (hja.symm ▸ hb)
      (path_verts_getElem_congr' hja (hja.symm ▸ hb) hb ▸ hmem)
      (fun k hk hlt => path_verts_getElem_congr' hja hk (hja ▸ hk) ▸ hsuf k (hja ▸ hk) hlt)
  have hpt_radX : ∀ (i : Fin I.r),
      (I.P (I.blk ⟨i.1, by simp [BandKind.blocks]; wr_omega⟩)).verts.getD
        (cc.bRay (I.blk ⟨i.1, by simp [BandKind.blocks]; wr_omega⟩)) 0 =
      (inp.radX₀ i).verts[pre.bX0 i]'(Nat.lt_of_succ_lt (pre.hbX0 i)) := fun i => by
    have hlt := (cc.hbRay (I.blk ⟨i.1, by simp [BandKind.blocks]; wr_omega⟩)).1
    rw [List.getD_eq_getElem _ _ hlt]
    have hrad := inp.hradX₀_eq i
    have hb1 := hbX0_eq i
    have hlt' := Nat.lt_of_succ_lt (pre.hbX0 i)
    have hcongr := path_verts_getElem_congr' hrad hlt' (by rw [← hrad]; exact hlt')
    simp only [hb1]; exact hcongr.symm
  have hpt_radY : ∀ (i : Fin I.r),
      (I.P (I.blk ⟨2 * I.r - 1 - i.1, by simp [BandKind.blocks]; wr_omega⟩)).verts.getD
        (cc.bRay (I.blk ⟨2 * I.r - 1 - i.1, by simp [BandKind.blocks]; wr_omega⟩)) 0 =
      (inp.radY₀ i).verts[pre.bY0 i]'(Nat.lt_of_succ_lt (pre.hbY0 i)) := fun i => by
    have hlt := (cc.hbRay (I.blk ⟨2 * I.r - 1 - i.1, by simp [BandKind.blocks]; wr_omega⟩)).1
    rw [List.getD_eq_getElem _ _ hlt]
    have hrad := inp.hradY₀_eq i
    have hb1 := hbY0_eq i
    have hlt' := Nat.lt_of_succ_lt (pre.hbY0 i)
    have hcongr := path_verts_getElem_congr' hrad hlt' (by rw [← hrad]; exact hlt')
    simp only [hb1]; exact hcongr.symm
  have hcr_blk : ∀ (k : ℕ) (hk : k < BandKind.planar.blocks * I.r),
      (lpRay I (lpBlk I k)).verts.getD (cr.bRay.getD (lpBlk I k) 0) 0 =
      (I.P (I.blk ⟨k, hk⟩)).verts.getD (cc.bRay (I.blk ⟨k, hk⟩)) 0 := fun k hk => by
    have hblk_eq : lpBlk I k = (I.blk ⟨k, hk⟩).1 := by simp [lpBlk, hk]
    rw [hblk_eq]
    simp only [lpRay, (I.blk ⟨k, hk⟩).2, ↓reduceDIte, Fin.eta]
    exact congrArg (fun idx => (I.P (I.blk ⟨k, hk⟩)).verts.getD idx 0) (cc.hbRay_getD (I.blk ⟨k, hk⟩))
  have hcr_x0 : cr.x0 = pre.x0_v :=
    (hcr_blk 0 (by simp [BandKind.blocks]; wr_omega)).trans ((hpt_radX ⟨0, hr_pos⟩).trans pre.hx0_v.symm)
  have hcr_xLast : cr.xLast = (inp.radX₀ ⟨I.r - 1, by wr_omega⟩).verts[pre.bX0 ⟨I.r - 1, by wr_omega⟩]'(
      Nat.lt_of_succ_lt (pre.hbX0 ⟨I.r - 1, by wr_omega⟩)) :=
    (hcr_blk (I.r - 1) (by simp [BandKind.blocks]; wr_omega)).trans (hpt_radX ⟨I.r - 1, by wr_omega⟩)
  have hcr_yFirst : cr.yFirst = (inp.radY₀ ⟨I.r - 1, by wr_omega⟩).verts[pre.bY0 ⟨I.r - 1, by wr_omega⟩]'(
      Nat.lt_of_succ_lt (pre.hbY0 ⟨I.r - 1, by wr_omega⟩)) := by
    have h1 := hcr_blk I.r (by simp [BandKind.blocks]; wr_omega)
    have hidx : (⟨I.r, by simp [BandKind.blocks]; wr_omega⟩ : Fin (BandKind.planar.blocks * I.r)) =
        ⟨2 * I.r - 1 - (I.r - 1), by simp [BandKind.blocks]; wr_omega⟩ := Fin.ext (by dsimp; wr_omega)
    rw [show cr.yFirst = _ from h1, hidx]; exact hpt_radY ⟨I.r - 1, by wr_omega⟩
  have hcr_yLast : cr.yLast = (inp.radY₀ ⟨0, hr_pos⟩).verts[pre.bY0 ⟨0, hr_pos⟩]'(
      Nat.lt_of_succ_lt (pre.hbY0 ⟨0, hr_pos⟩)) := by
    have h1 := hcr_blk (2 * I.r - 1) (by simp [BandKind.blocks]; wr_omega)
    have hidx : (⟨2 * I.r - 1, by simp [BandKind.blocks]; wr_omega⟩ : Fin (BandKind.planar.blocks * I.r)) =
        ⟨2 * I.r - 1 - 0, by simp [BandKind.blocks]; wr_omega⟩ := Fin.ext rfl
    rw [show cr.yLast = _ from h1, hidx]; exact hpt_radY ⟨0, hr_pos⟩
  have hXg_eq : planarCropBankX hr_pos I.P I.blk cc.rc.Ω_g cc.bRay = pre.X_g := by
    unfold planarCropBankX
    rw [pre.hXg_eq, pre.hx0_v]
    have h0 := hpt_radX ⟨0, hr_pos⟩
    have h1 := hpt_radX ⟨I.r - 1, by wr_omega⟩
    dsimp only at h0 h1 ⊢
    rw [h0, h1]
  have hYg_eq : planarCropBankY hr_pos I.P I.blk cc.rc.Ω_g cc.bRay = pre.Y_g := by
    unfold planarCropBankY
    rw [pre.hYg_eq, pre.hx0_v]
    have h0 := hpt_radX ⟨0, hr_pos⟩
    have h1 : (I.P (I.blk ⟨I.r, by simp [BandKind.blocks]; wr_omega⟩)).verts.getD
        (cc.bRay (I.blk ⟨I.r, by simp [BandKind.blocks]; wr_omega⟩)) 0 =
        (inp.radY₀ ⟨I.r - 1, by wr_omega⟩).verts[pre.bY0 ⟨I.r - 1, by wr_omega⟩]'(
          Nat.lt_of_succ_lt (pre.hbY0 ⟨I.r - 1, by wr_omega⟩)) := by
      have hidx : (⟨I.r, by simp [BandKind.blocks]; wr_omega⟩ : Fin (BandKind.planar.blocks * I.r)) =
          ⟨2 * I.r - 1 - (I.r - 1), by simp [BandKind.blocks]; wr_omega⟩ := Fin.ext (by dsimp; wr_omega)
      rw [hidx]; exact hpt_radY ⟨I.r - 1, by wr_omega⟩
    have h2 : (I.P (I.blk ⟨2 * I.r - 1, by simp [BandKind.blocks]; wr_omega⟩)).verts.getD
        (cc.bRay (I.blk ⟨2 * I.r - 1, by simp [BandKind.blocks]; wr_omega⟩)) 0 =
        (inp.radY₀ ⟨0, hr_pos⟩).verts[pre.bY0 ⟨0, hr_pos⟩]'(
          Nat.lt_of_succ_lt (pre.hbY0 ⟨0, hr_pos⟩)) := by
      have hidx : (⟨2 * I.r - 1, by simp [BandKind.blocks]; wr_omega⟩ : Fin (BandKind.planar.blocks * I.r)) =
          ⟨2 * I.r - 1 - 0, by simp [BandKind.blocks]; wr_omega⟩ := Fin.ext rfl
      rw [hidx]; exact hpt_radY ⟨0, hr_pos⟩
    dsimp only at h0 h1 h2 ⊢
    rw [h0, h1, h2]
  have hbank_ord :
      let L := cr.Ω_g.rotate (cr.Ω_g.idxOf cr.x0);
      L.idxOf cr.xLast < L.idxOf cr.yFirst ∧
      L.idxOf cr.yFirst < L.idxOf cr.yLast ∧
      L.idxOf cr.yLast < L.length := by
    have hΩ := cc.hΩ_eq
    change cr.Ω_g = cc.rc.Ω_g at hΩ
    simpa [hΩ, hcr_x0, hcr_xLast, hcr_yFirst, hcr_yLast] using pre.hidx_xy
  have hkeptE_ok : ∀ e ∈ ascCompactList I.S.graph.m cr.eMask_g, ∃ h : e < I.S.graph.m,
      (I.S.graph.edge ⟨e, h⟩).1 < I.S.graph.n ∧ (I.S.graph.edge ⟨e, h⟩).2 < I.S.graph.n ∧
      cr.vMask_g.getD (I.S.graph.edge ⟨e, h⟩).1 0 ≠ 0 ∧
      cr.vMask_g.getD (I.S.graph.edge ⟨e, h⟩).2 0 ≠ 0 := fun e he => by
    obtain ⟨hem, he_nz⟩ := (mem_ascCompactList I.S.graph.m cr.eMask_g e).mp he
    have he_in : e ∈ (I.T.innerSubgraph I.arcChoice cc.rc.Γ_g).edges := (cc.heMask_iff e hem).mp he_nz
    obtain ⟨i, hi, hei⟩ := (cc.rc.emb.he_img e).mp he_in
    have hends := cc.rc.emb.he_ends i hi
    have hfin : (⟨cc.rc.emb.eEmb i, cc.rc.emb.he_lt i hi⟩ : Fin I.S.graph.m) = ⟨e, hem⟩ := Fin.ext hei
    rw [hfin] at hends
    obtain ⟨hu1, hu2⟩ := cc.rc.hS_g.1 _ (List.getElem_mem hi)
    have h1lt : (I.S.graph.edge ⟨e, hem⟩).1 < I.S.graph.n := by
      rw [hends]; exact cc.rc.emb.hv_lt _ hu1
    have h2lt : (I.S.graph.edge ⟨e, hem⟩).2 < I.S.graph.n := by
      rw [hends]; exact cc.rc.emb.hv_lt _ hu2
    have h1v : (I.S.graph.edge ⟨e, hem⟩).1 ∈ (I.T.innerSubgraph I.arcChoice cc.rc.Γ_g).verts := by
      rw [hends]; exact (cc.rc.emb.hv_img _).mpr ⟨_, hu1, rfl⟩
    have h2v : (I.S.graph.edge ⟨e, hem⟩).2 ∈ (I.T.innerSubgraph I.arcChoice cc.rc.Γ_g).verts := by
      rw [hends]; exact (cc.rc.emb.hv_img _).mpr ⟨_, hu2, rfl⟩
    exact ⟨hem, h1lt, h2lt, (cc.hvMask_iff _ h1lt).mpr h1v, (cc.hvMask_iff _ h2lt).mpr h2v⟩
  have hΩg_ok : ∀ v ∈ cr.Ω_g, v < I.S.graph.n ∧ cr.vMask_g.getD v 0 ≠ 0 := fun v hv => by
    rw [cc.hΩ_eq] at hv
    have hvlt : v < I.S.graph.n :=
      letterRing_Ω_lt I.T I.hR hCyl I.arcChoice I.hN ⟨I.c + Wall.lemma106L I.p + 1, hg_lt⟩ cc.rc hv
    have hvin : v ∈ (I.T.innerSubgraph I.arcChoice cc.rc.Γ_g).verts :=
      Or.inl (Or.inl ((cc.rc.hΩ_track v).mp hv))
    exact ⟨hvlt, (cc.hvMask_iff v hvlt).mpr hvin⟩
  exact ⟨hbX0_eq, hbY0_eq, hbR_eq, hXg_eq, hYg_eq, hbank_ord, hkeptE_ok, hΩg_ok⟩

private lemma lpCropGuardB_eq (I : Lemma107PlanarInput) (hpre : I.Pre lemma107PlanarD)
    (cc : PlanarCropCert I)
    (inp : PlanarStepInputs I.T I.hR I.arcChoice cc.hn cc.hs I.hN I.P
      ⟨I.c, hpre.2.2.2.2.2.2.1⟩ cc.hc_room I.r I.blk I.L I.Gd I.gpairs)
    (pre : PlanarCropPreStrip I.T I.hR I.arcChoice cc.hn cc.hs I.hN cc.hc_room
      inp.P_paths inp.radX₀ inp.radY₀ inp.radG1 inp.radG2 inp.R_crop I.Gd cc.rc)
    (hbR_eq : ∀ (j : Fin inp.kR) (a : Fin I.K), inp.R_crop j = I.P a → cc.bRay a = pre.bR j)
    (j : Fin I.Gd.length) :
    (planarCropDet I).bRay.getD (I.gpairs.getD j.1 (0, 0)).1 0 = pre.bR (pre.gA j) ∧
    (planarCropDet I).bRay.getD (I.gpairs.getD j.1 (0, 0)).2 0 = pre.bR (pre.gB j) := by
  have hP := hpre.2.2.2.2.2.2.2.1
  have hray_uniq : ∀ a b : Fin I.K, (I.P a).first = (I.P b).first → a = b := fun a b hab => by
    by_contra hne
    exact Set.disjoint_left.mp (hP.2.1 a b hne)
      (path_first_mem' (hP.1 a).1.1.1) (hab ▸ path_first_mem' (hP.1 b).1.1.1)
  obtain ⟨h1, h2, hgf, hgl⟩ := inp.hGd_ends j
  have hj_gp : j.1 < I.gpairs.length := by rw [← inp.hGd_len]; exact j.2
  have hget_gp : I.gpairs.getD j.1 (0, 0) = I.gpairs[j.1]'hj_gp :=
    List.getD_eq_getElem _ _ hj_gp
  rw [hget_gp]
  constructor
  · rw [cc.hbRay_getD ⟨_, h1⟩]
    obtain ⟨cA, hcA⟩ := inp.hR_crop_isP (pre.gA j)
    obtain ⟨h0g, h0eq⟩ := pre.hgPref j 0 (Nat.zero_le _)
    have hpos_r : 0 < (inp.R_crop (pre.gA j)).verts.length := by have := pre.hbR (pre.gA j); wr_omega
    have hf1 : (I.Gd[j]).verts[0]'h0g = (I.Gd[j]).first := by
      unfold Path.first; rw [List.headD_eq_head?, List.head?_eq_getElem?, List.getElem?_eq_getElem h0g]; rfl
    have hf2 : (inp.R_crop (pre.gA j)).verts[0]'hpos_r = (inp.R_crop (pre.gA j)).first := by
      unfold Path.first; rw [List.headD_eq_head?, List.head?_eq_getElem?, List.getElem?_eq_getElem hpos_r]; rfl
    have heqA : (⟨(I.gpairs[j.1]'hj_gp).1, h1⟩ : Fin I.K) = cA :=
      hray_uniq _ cA (by rw [← hgf, ← hf1, h0eq, hf2, hcA])
    exact hbR_eq (pre.gA j) _ (heqA ▸ hcA)
  · rw [cc.hbRay_getD ⟨_, h2⟩]
    obtain ⟨cB, hcB⟩ := inp.hR_crop_isP (pre.gB j)
    obtain ⟨h0g, h0eq⟩ := pre.hgSuff j 0 (Nat.zero_le _)
    have hpos_r : 0 < (inp.R_crop (pre.gB j)).verts.length := by have := pre.hbR (pre.gB j); wr_omega
    let Q : Path := I.Gd[j]
    have hlt_last : Q.verts.length - 1 - 0 < Q.verts.length := by
      have : pre.bR (pre.gA j) + pre.bR (pre.gB j) + 1 < Q.verts.length := pre.hgLen j
      wr_omega
    have hl1 : Q.verts[Q.verts.length - 1 - 0]'hlt_last = Q.last := by
      unfold Path.last; rw [List.getLastD_eq_getLast?, List.getLast?_eq_getElem?,
        List.getElem?_eq_getElem (by wr_omega)]; rfl
    have hf2 : (inp.R_crop (pre.gB j)).verts[0]'hpos_r = (inp.R_crop (pre.gB j)).first := by
      unfold Path.first; rw [List.headD_eq_head?, List.head?_eq_getElem?, List.getElem?_eq_getElem hpos_r]; rfl
    have heqB : (⟨(I.gpairs[j.1]'hj_gp).2, h2⟩ : Fin I.K) = cB :=
      hray_uniq _ cB (by rw [← hgl, ← hl1, h0eq, hf2, hcB])
    exact hbR_eq (pre.gB j) _ (heqB ▸ hcB)

private lemma lpCropP_facts (I : Lemma107PlanarInput) (hpre : I.Pre lemma107PlanarD)
    (cc : PlanarCropCert I)
    (inp : PlanarStepInputs I.T I.hR I.arcChoice cc.hn cc.hs I.hN I.P
      ⟨I.c, hpre.2.2.2.2.2.2.1⟩ cc.hc_room I.r I.blk I.L I.Gd I.gpairs)
    (pre : PlanarCropPreStrip I.T I.hR I.arcChoice cc.hn cc.hs I.hN cc.hc_room
      inp.P_paths inp.radX₀ inp.radY₀ inp.radG1 inp.radG2 inp.R_crop I.Gd cc.rc)
    (hbX0_eq : ∀ i : Fin I.r, cc.bRay (I.blk ⟨i.1, by simp [BandKind.blocks]; wr_omega⟩) = pre.bX0 i)
    (hbY0_eq : ∀ i : Fin I.r, cc.bRay (I.blk ⟨2 * I.r - 1 - i.1, by simp [BandKind.blocks]; wr_omega⟩) = pre.bY0 i) :
    let cr := planarCropDet I
    (∀ (vInv eInv : List ℕ), vInv.length = I.S.graph.n → eInv.length = I.S.graph.m →
      ∀ j < I.r, CropPathOk (cr.bX0.getD j 0) (cr.bY0.getD j 0) vInv eInv (I.L.getD j ⟨[], []⟩)) ∧
    (∀ (vInv eInv : List ℕ),
      vInv.length = I.S.graph.n → eInv.length = I.S.graph.m →
      (∀ v < I.S.graph.n, cr.vMask_g.getD v 0 ≠ 0 →
        vInv.getD v 0 = (ascCompactList I.S.graph.n cr.vMask_g).idxOf v) →
      (∀ e < I.S.graph.m, cr.eMask_g.getD e 0 ≠ 0 →
        eInv.getD e 0 = (ascCompactList I.S.graph.m cr.eMask_g).idxOf e) →
      lcCropTxDet I.L 0 I.r cr.bX0 cr.bY0 vInv eInv = cr.P_crop) := by
  intro cr
  constructor
  · intro vInv eInv hvL heL j hj
    have hLj : I.L.getD j ⟨[], []⟩ = inp.P_paths ⟨j, hj⟩ := by
      rw [inp.hP_paths_eq ⟨j, hj⟩]; simp [letterPath]
    have hQ := inp.hL_path _ (inp.hP_in_crop ⟨j, hj⟩).1
    have hlen := (pre.hcrop_P ⟨j, hj⟩).1
    rw [hLj, cc.hbX0_getD ⟨j, hj⟩, cc.hbY0_getD ⟨j, hj⟩, hbX0_eq ⟨j, hj⟩, hbY0_eq ⟨j, hj⟩]
    refine ⟨hQ.2.2.1, hlen, fun v hv => hvL.symm ▸ hQ.2.2.2.1 v hv, fun e he => ?_⟩
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp he
    exact heL.symm ▸ (hQ.2.2.2.2 ⟨i, hi⟩).1
  · intro vInv eInv _ _ hvI heI
    rw [lcCropTxDet_zero]
    apply congrArg Transaction.mk
    apply List.map_congr_left
    intro j hj
    have hj' : j < I.r := List.mem_range.mp hj
    have hLj : I.L.getD j ⟨[], []⟩ = inp.P_paths ⟨j, hj'⟩ := by
      rw [inp.hP_paths_eq ⟨j, hj'⟩]; simp [letterPath]
    have hba : cr.bX0.getD j 0 = pre.bX0 ⟨j, hj'⟩ := by
      rw [cc.hbX0_getD ⟨j, hj'⟩, hbX0_eq ⟨j, hj'⟩]
    have hbb : cr.bY0.getD j 0 = pre.bY0 ⟨j, hj'⟩ := by
      rw [cc.hbY0_getD ⟨j, hj'⟩, hbY0_eq ⟨j, hj'⟩]
    have hsub := pre.hcrop_P ⟨j, hj'⟩
    have hqsub_p := hsub.2.2.2.1
    have hqsub_push := hsub.2.2.2.2.2.2.2
    refine cropLinkagePathDet_congr ?_ ?_
    · intro v hv
      rw [hLj, hba, hbb] at hv
      have hv' : v ∈ (cc.rc.emb.pushPath (pullPath cc.rc.vInv cc.rc.eInv
          ((inp.P_paths ⟨j, hj'⟩).subpath (pre.bX0 ⟨j, hj'⟩)
            ((inp.P_paths ⟨j, hj'⟩).verts.length - 1 - pre.bY0 ⟨j, hj'⟩)))).verts := by
        rw [hqsub_push]; exact hv
      obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hv'
      have hult : u < cc.rc.S_g.graph.n := hqsub_p.2.2.2.1 u hu
      have hvlt : cc.rc.emb.vEmb u < I.S.graph.n := cc.rc.emb.hv_lt u hult
      have hvin : cc.rc.emb.vEmb u ∈ (I.T.innerSubgraph I.arcChoice cc.rc.Γ_g).verts :=
        (cc.rc.emb.hv_img _).mpr ⟨u, hult, rfl⟩
      rw [hvI _ hvlt ((cc.hvMask_iff _ hvlt).mpr hvin)]
      exact (ascInvTable_getD I.S.graph.n _ hvlt).symm
    · intro e he
      rw [hLj, hba, hbb] at he
      have he' : e ∈ (cc.rc.emb.pushPath (pullPath cc.rc.vInv cc.rc.eInv
          ((inp.P_paths ⟨j, hj'⟩).subpath (pre.bX0 ⟨j, hj'⟩)
            ((inp.P_paths ⟨j, hj'⟩).verts.length - 1 - pre.bY0 ⟨j, hj'⟩)))).edges := by
        rw [hqsub_push]; exact he
      obtain ⟨u, hu, rfl⟩ := List.mem_map.mp he'
      obtain ⟨idx, hidx, rfl⟩ := List.mem_iff_getElem.mp hu
      have hult : (pullPath cc.rc.vInv cc.rc.eInv
          ((inp.P_paths ⟨j, hj'⟩).subpath (pre.bX0 ⟨j, hj'⟩)
            ((inp.P_paths ⟨j, hj'⟩).verts.length - 1 - pre.bY0 ⟨j, hj'⟩))).edges[idx]'hidx <
          cc.rc.S_g.graph.m := (hqsub_p.2.2.2.2 ⟨idx, hidx⟩).1
      have helt : cc.rc.emb.eEmb _ < I.S.graph.m := cc.rc.emb.he_lt _ hult
      have hein : cc.rc.emb.eEmb _ ∈ (I.T.innerSubgraph I.arcChoice cc.rc.Γ_g).edges :=
        (cc.rc.emb.he_img _).mpr ⟨_, hult, rfl⟩
      rw [heI _ helt ((cc.heMask_iff _ helt).mpr hein)]
      exact (ascInvTable_getD I.S.graph.m _ helt).symm

private lemma lpCropGd_facts (I : Lemma107PlanarInput) (hpre : I.Pre lemma107PlanarD)
    (cc : PlanarCropCert I)
    (inp : PlanarStepInputs I.T I.hR I.arcChoice cc.hn cc.hs I.hN I.P
      ⟨I.c, hpre.2.2.2.2.2.2.1⟩ cc.hc_room I.r I.blk I.L I.Gd I.gpairs)
    (pre : PlanarCropPreStrip I.T I.hR I.arcChoice cc.hn cc.hs I.hN cc.hc_room
      inp.P_paths inp.radX₀ inp.radY₀ inp.radG1 inp.radG2 inp.R_crop I.Gd cc.rc)
    (hg_b_eq : ∀ j : Fin I.Gd.length,
      (planarCropDet I).bRay.getD (I.gpairs.getD j.1 (0, 0)).1 0 = pre.bR (pre.gA j) ∧
      (planarCropDet I).bRay.getD (I.gpairs.getD j.1 (0, 0)).2 0 = pre.bR (pre.gB j)) :
    let cr := planarCropDet I
    (∀ (vInv eInv : List ℕ), vInv.length = I.S.graph.n → eInv.length = I.S.graph.m →
      ∀ j < I.Gd.length,
        let pr := I.gpairs.getD j (0, 0)
        CropPathOk (cr.bRay.getD pr.1 0) (cr.bRay.getD pr.2 0) vInv eInv (I.Gd.getD j ⟨[], []⟩)) ∧
    (∀ (vInv eInv : List ℕ),
      vInv.length = I.S.graph.n → eInv.length = I.S.graph.m →
      (∀ v < I.S.graph.n, cr.vMask_g.getD v 0 ≠ 0 →
        vInv.getD v 0 = (ascCompactList I.S.graph.n cr.vMask_g).idxOf v) →
      (∀ e < I.S.graph.m, cr.eMask_g.getD e 0 ≠ 0 →
        eInv.getD e 0 = (ascCompactList I.S.graph.m cr.eMask_g).idxOf e) →
      let bGdA := (List.range I.Gd.length).map fun j => cr.bRay.getD (I.gpairs.getD j (0, 0)).1 0
      let bGdB := (List.range I.Gd.length).map fun j => cr.bRay.getD (I.gpairs.getD j (0, 0)).2 0
      lcCropTxDet I.Gd 0 I.Gd.length bGdA bGdB vInv eInv = cr.Gd_crop) := by
  intro cr
  constructor
  · intro vInv eInv hvL heL j hj
    have hQ : (I.Gd[j]'hj).IsPathIn I.S.graph {v | v < I.S.graph.n} {e | e < I.S.graph.m} :=
      inp.hL_path _ (List.mem_append_right _ (List.getElem_mem hj))
    dsimp only [cr]
    rw [List.getD_eq_getElem _ _ hj, (hg_b_eq ⟨j, hj⟩).1, (hg_b_eq ⟨j, hj⟩).2]
    refine ⟨hQ.2.2.1, pre.hgLen ⟨j, hj⟩, fun v hv => hvL.symm ▸ hQ.2.2.2.1 v hv, fun e he => ?_⟩
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp he
    exact heL.symm ▸ (hQ.2.2.2.2 ⟨i, hi⟩).1
  · intro vInv eInv _ _ hvI heI bGdA bGdB
    rw [lcCropTxDet_zero]
    apply congrArg Transaction.mk
    apply List.map_congr_left
    intro j hj
    have hj' : j < I.Gd.length := List.mem_range.mp hj
    have hbA_get : bGdA.getD j 0 = cr.bRay.getD (I.gpairs.getD j (0, 0)).1 0 := by
      rw [List.getD_eq_getElem _ _ (by simp [bGdA, hj'])]; simp [bGdA]
    have hbB_get : bGdB.getD j 0 = cr.bRay.getD (I.gpairs.getD j (0, 0)).2 0 := by
      rw [List.getD_eq_getElem _ _ (by simp [bGdB, hj'])]; simp [bGdB]
    rw [hbA_get, hbB_get]
    have hba := (hg_b_eq ⟨j, hj'⟩).1
    have hbb := (hg_b_eq ⟨j, hj'⟩).2
    have hpush := pre.hgSub_push ⟨j, hj'⟩
    have hgp := pre.hgSub_p ⟨j, hj'⟩
    refine cropLinkagePathDet_congr ?_ ?_
    · intro v hv
      rw [List.getD_eq_getElem _ _ hj', hba, hbb] at hv
      have hv' : v ∈ (cc.rc.emb.pushPath (pre.gSub ⟨j, hj'⟩)).verts := by
        rw [hpush]; exact hv
      obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hv'
      have hult : u < cc.rc.S_g.graph.n := hgp.2.2.2.1 u hu
      have hvlt : cc.rc.emb.vEmb u < I.S.graph.n := cc.rc.emb.hv_lt u hult
      have hvin : cc.rc.emb.vEmb u ∈ (I.T.innerSubgraph I.arcChoice cc.rc.Γ_g).verts :=
        (cc.rc.emb.hv_img _).mpr ⟨u, hult, rfl⟩
      rw [hvI _ hvlt ((cc.hvMask_iff _ hvlt).mpr hvin)]
      exact (ascInvTable_getD I.S.graph.n _ hvlt).symm
    · intro e he
      rw [List.getD_eq_getElem _ _ hj', hba, hbb] at he
      have he' : e ∈ (cc.rc.emb.pushPath (pre.gSub ⟨j, hj'⟩)).edges := by
        rw [hpush]; exact he
      obtain ⟨u, hu, rfl⟩ := List.mem_map.mp he'
      obtain ⟨idx, hidx, rfl⟩ := List.mem_iff_getElem.mp hu
      have hult : (pre.gSub ⟨j, hj'⟩).edges[idx]'hidx < cc.rc.S_g.graph.m := (hgp.2.2.2.2 ⟨idx, hidx⟩).1
      have helt : cc.rc.emb.eEmb ((pre.gSub ⟨j, hj'⟩).edges[idx]'hidx) < I.S.graph.m :=
        cc.rc.emb.he_lt _ hult
      have hein : cc.rc.emb.eEmb ((pre.gSub ⟨j, hj'⟩).edges[idx]'hidx) ∈
          (I.T.innerSubgraph I.arcChoice cc.rc.Γ_g).edges :=
        (cc.rc.emb.he_img _).mpr ⟨_, hult, rfl⟩
      rw [heI _ helt ((cc.heMask_iff _ helt).mpr hein)]
      exact (ascInvTable_getD I.S.graph.m _ helt).symm

/-! ## 3. Cycle-0 Vertices and `StripCutsSinglePre` Sub-Lemmas -/

private lemma lpCropR0Verts_eq (I : Lemma107PlanarInput) (hpre : I.Pre lemma107PlanarD)
    (cc : PlanarCropCert I) (hr0_lt : I.c + 1 < I.s) (vInv : List ℕ) (rem : ℕ)
    (hvI : ∀ v < I.S.graph.n, (planarCropDet I).vMask_g.getD v 0 ≠ 0 →
      vInv.getD v 0 = (ascCompactList I.S.graph.n (planarCropDet I).vMask_g).idxOf v) :
    (I.C ⟨I.c + 1, hr0_lt⟩).verts.map (fun v => vInv.getD v 0) =
      ((planarStripInput cc (planarCropDet I).Gd_crop (planarCropDet I).mCI0 rem).C
        ⟨0, by simp [Wall.lemma106L]⟩).verts := by
  have hCyl := hpre.2.2.2.2.1
  have hg_lt : I.c + Wall.lemma106L I.p + 1 < I.s := bandStep_g_lt cc.hn cc.hc_room
  have hLpos : 0 < Wall.lemma106L I.p := by simp [Wall.lemma106L]
  let g_fin : Fin I.s := ⟨I.c + Wall.lemma106L I.p + 1, hg_lt⟩
  let r0_fin : Fin I.s := ⟨I.c + 1, hr0_lt⟩
  let r0_sub : Fin g_fin.1 := ⟨I.c + 1, by dsimp [g_fin]; wr_omega⟩
  have hfin : (⟨I.c + 1 + 0, by dsimp [g_fin]; wr_omega⟩ : Fin g_fin.1) = r0_sub := Fin.ext (Nat.add_zero _)
  have hC0 : (planarStripInput cc (planarCropDet I).Gd_crop (planarCropDet I).mCI0 rem).C
      ⟨0, by simp [Wall.lemma106L]⟩ = cc.rc.C_sub r0_sub := congrArg cc.rc.C_sub hfin
  rw [hC0, congrArg Cycle.verts (cc.rc.hC_sub r0_sub)]
  apply List.map_congr_left
  intro v hv
  have hvlt : v < I.S.graph.n := (I.hN.grounded r0_fin).1.2.2.2.2.1 v hv
  have hvin : v ∈ (I.T.innerSubgraph I.arcChoice cc.rc.Γ_g).verts := by
    let Fg := I.T.fullTrace I.hR (I.hN.grounded g_fin) (I.hN.avoids_center g_fin)
    have hFg_cyc : I.T.map.IsCycle Fg :=
      I.T.fullTrace_isCycle I.hR (I.hN.grounded g_fin) (I.hN.avoids_center g_fin)
    have hpart := I.T.lemma_10_3_part1 I.hR hCyl I.arcChoice I.hN (show r0_fin < g_fin from by
      dsimp [r0_fin, g_fin]; wr_omega)
    obtain ⟨_, _, _, hV_union, _, _, _, _, _⟩ :=
      I.T.inner_outer_partition I.hR hCyl I.arcChoice hFg_cyc (I.hN.separates g_fin)
    have hv_in_Fg : v ∈ (I.T.innerSubgraph I.arcChoice Fg).verts := by
      have hmem : v ∈ (I.T.innerSubgraph I.arcChoice Fg).verts ∪
          (I.T.outerSubgraph I.arcChoice Fg).verts := by rw [hV_union]; exact hvlt
      exact hmem.resolve_right fun hO => Set.disjoint_left.mp hpart.1 (Or.inr hv) (Or.inl hO)
    rw [cc.rc.hΓ_eq]
    rcases hv_in_Fg with (⟨c, hc, hlab⟩ | ⟨i, hi, hvcell⟩) | ⟨z, hlab, hz⟩
    · obtain ⟨d, hd, hse⟩ := (I.T.posTrace_onCycle_iff Fg c).mpr ⟨c, hc, I.T.map.toMap.sameEdge_refl c⟩
      have hΓ_cyc : I.T.map.IsCycle (I.T.posTrace Fg) := I.T.posTrace_isCycle hFg_cyc
      apply Or.inl; apply Or.inl
      rcases (I.T.map.toMap.sameEdge_iff I.T.valid.1).mp hse with h | h | h | h
      · exact ⟨d, hd, h ▸ hlab⟩
      · obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hd
        exact ⟨(I.T.posTrace Fg)[(k + 1) % (I.T.posTrace Fg).length]'(Nat.mod_lt _ hΓ_cyc.1),
          List.getElem_mem _,
          (I.T.valid.lab_eq_of_sameVertex (hΓ_cyc.2.2.2 ⟨k, hk⟩)).symm.trans (h ▸ hlab)⟩
      · exact ⟨d, hd, (I.T.valid.lab_eq_of_sameVertex (I.T.map.toMap.sameVertex_t2 d)).trans (h ▸ hlab)⟩
      · have hct02 : I.T.map.lab (I.T.map.t0 (I.T.map.t2 d)) = some v := h ▸ hlab
        rw [I.T.valid.1.t0_t2] at hct02
        have hct0 : I.T.map.lab (I.T.map.t0 d) = some v :=
          (I.T.valid.lab_eq_of_sameVertex (I.T.map.toMap.sameVertex_t2 (I.T.map.t0 d))).trans hct02
        obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hd
        exact ⟨(I.T.posTrace Fg)[(k + 1) % (I.T.posTrace Fg).length]'(Nat.mod_lt _ hΓ_cyc.1),
          List.getElem_mem _,
          (I.T.valid.lab_eq_of_sameVertex (hΓ_cyc.2.2.2 ⟨k, hk⟩)).symm.trans hct0⟩
    · exact Or.inl (Or.inr ⟨i, (I.T.posTrace_sameFaceSide_iff Fg _ _).mpr hi, hvcell⟩)
    · exact Or.inr ⟨z, hlab, (I.T.posTrace_sameFaceSide_iff Fg _ _).mpr hz⟩
  rw [hvI v hvlt ((cc.hvMask_iff v hvlt).mpr hvin), ← cc.hvInv_getD v hvlt]
  exact (ascInvTable_getD I.S.graph.n _ hvlt).symm

private lemma lpCropStrip_pre (I : Lemma107PlanarInput) (hpre : I.Pre lemma107PlanarD)
    (cc : PlanarCropCert I)
    (inp : PlanarStepInputs I.T I.hR I.arcChoice cc.hn cc.hs I.hN I.P
      ⟨I.c, hpre.2.2.2.2.2.2.1⟩ cc.hc_room I.r I.blk I.L I.Gd I.gpairs)
    (pre : PlanarCropPreStrip I.T I.hR I.arcChoice cc.hn cc.hs I.hN cc.hc_room
      inp.P_paths inp.radX₀ inp.radY₀ inp.radG1 inp.radG2 inp.R_crop I.Gd cc.rc)
    (hbX0_eq : ∀ i : Fin I.r, cc.bRay (I.blk ⟨i.1, by simp [BandKind.blocks]; wr_omega⟩) = pre.bX0 i)
    (hbY0_eq : ∀ i : Fin I.r, cc.bRay (I.blk ⟨2 * I.r - 1 - i.1, by simp [BandKind.blocks]; wr_omega⟩) = pre.bY0 i)
    (hXg_eq : planarCropBankX (lemma107Planar_r_pos cc.hn cc.hr) I.P I.blk cc.rc.Ω_g cc.bRay = pre.X_g)
    (hYg_eq : planarCropBankY (lemma107Planar_r_pos cc.hn cc.hr) I.P I.blk cc.rc.Ω_g cc.bRay = pre.Y_g)
    (hg_b_eq : ∀ j : Fin I.Gd.length,
      (planarCropDet I).bRay.getD (I.gpairs.getD j.1 (0, 0)).1 0 = pre.bR (pre.gA j) ∧
      (planarCropDet I).bRay.getD (I.gpairs.getD j.1 (0, 0)).2 0 = pre.bR (pre.gB j))
    (rem : ℕ) :
    StripCutsSinglePre (planarStripInput cc (planarCropDet I).Gd_crop (planarCropDet I).mCI0 rem) := by
  have hp := hpre.1
  have hn := cc.hn
  have hnoK := hpre.2.2.2.1
  refine ⟨?_⟩
  dsimp only [planarStripInput]
  have hP_len : (planarCropTx cc.rc cc.bRay).paths.length = I.r := by simp [planarCropTx]
  have hnoK_g : ¬ (completeGraph I.p).HasMinor cc.rc.S_g.graph :=
    fun hmin => hnoK (societyEmbed_hasMinor cc.rc.emb hmin)
  have hGd_sub : ∀ j : Fin I.Gd.length,
      (planarCropDet I).Gd_crop.paths[j.1]'(by rw [cc.hGd_crop_len]; exact j.2) = pre.gSub j := fun j => by
    obtain ⟨h1, h2, hgf, hgl⟩ := inp.hGd_ends j
    have hj_gp : j.1 < I.gpairs.length := by rw [← inp.hGd_len]; exact j.2
    have hget := cc.hGd_crop_get j ⟨_, h1⟩ ⟨_, h2⟩ hgf hgl
    have hpush := pre.hgSub_push j
    have hba : cc.bRay ⟨(I.gpairs[j.1]'hj_gp).1, h1⟩ = pre.bR (pre.gA j) := by
      have h' := (hg_b_eq j).1
      rw [List.getD_eq_getElem _ _ hj_gp, cc.hbRay_getD ⟨_, h1⟩] at h'
      exact h'
    have hbb : cc.bRay ⟨(I.gpairs[j.1]'hj_gp).2, h2⟩ = pre.bR (pre.gB j) := by
      have h' := (hg_b_eq j).2
      rw [List.getD_eq_getElem _ _ hj_gp, cc.hbRay_getD ⟨_, h2⟩] at h'
      exact h'
    rw [hget, hba, hbb, ← hpush]
    exact pullPath_pushPath_eq cc.rc (pre.hgSub_p j)
  have hXsub_eq : planarCropBankXSub cc.hn cc.hr cc.rc cc.bRay = pre.X_g.map cc.rc.vInv :=
    congrArg (List.map cc.rc.vInv) hXg_eq
  have hYsub_eq : planarCropBankYSub cc.hn cc.hr cc.rc cc.bRay = pre.Y_g.map cc.rc.vInv :=
    congrArg (List.map cc.rc.vInv) hYg_eq
  have hPtx_get : ∀ i : Fin I.r,
      (planarCropTx cc.rc cc.bRay).paths[i.1]'(by simp [planarCropTx, i.2]) =
        pullPath cc.rc.vInv cc.rc.eInv
          ((inp.P_paths i).subpath (pre.bX0 i) ((inp.P_paths i).verts.length - 1 - pre.bY0 i)) := fun i => by
    simp only [planarCropTx, List.getElem_ofFn, inp.hP_paths_eq i, hbX0_eq i, hbY0_eq i]
  refine ⟨cc.rc.hS_g, cc.rc.hCyl_g, hp, by wr_omega, cc.hOT, ?_, completeGraph_eq_wall I.p ▸ hnoK_g, ?_, ?_, ?_, ?_,
    cc.hmCI0_len, ?_⟩
  · rw [hP_len]
    have hbound : Wall.lemma106A I.p * (8 * I.n) ≤ lemma107PlanarD I.p * I.n := by
      have h1 : 8 * Wall.lemma106A I.p ≤ lemma107PlanarD I.p := by
        simp [lemma107PlanarD, wallBandStepD, bandStepD]; wr_omega
      wr_nlinarith
    have := cc.hr; wr_omega
  · intro gd hgd
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hgd
    have hj' : j < I.Gd.length := cc.hGd_crop_len ▸ hj
    rw [hGd_sub ⟨j, hj'⟩]
    exact ⟨pre.hgSub_p ⟨j, hj'⟩, pre.hgSub_f ⟨j, hj'⟩, pre.hgSub_l ⟨j, hj'⟩, pre.hgSub_in ⟨j, hj'⟩⟩
  · intro i j hij v hv
    have hi' : i.1 < I.Gd.length := cc.hGd_crop_len ▸ i.2
    have hj' : j.1 < I.Gd.length := cc.hGd_crop_len ▸ j.2
    have hne : (⟨i.1, hi'⟩ : Fin I.Gd.length) ≠ ⟨j.1, hj'⟩ :=
      fun h => hij (Fin.ext (by simpa using congrArg Fin.val h))
    change v ∈ ((planarCropDet I).Gd_crop.paths[i.1]'i.2).verts at hv
    rw [hGd_sub ⟨i.1, hi'⟩] at hv
    change v ∉ ((planarCropDet I).Gd_crop.paths[j.1]'j.2).verts
    rw [hGd_sub ⟨j.1, hj'⟩]
    exact pre.hguards_sub_disj ⟨i.1, hi'⟩ ⟨j.1, hj'⟩ hne v hv
  · intro gd hgd q hq
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hgd
    have hj' : j < I.Gd.length := cc.hGd_crop_len ▸ hj
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hq
    have hi' : i < I.r := by simpa [planarCropTx] using hi
    rw [hGd_sub ⟨j, hj'⟩, hPtx_get ⟨i, hi'⟩]
    exact pre.hguards_sub_miss_P ⟨j, hj'⟩ ⟨i, hi'⟩
  · intro gd hgd
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hgd
    have hj' : j < I.Gd.length := cc.hGd_crop_len ▸ hj
    rw [hGd_sub ⟨j, hj'⟩, hXsub_eq, hYsub_eq]
    exact ⟨pre.hgSub_nXf ⟨j, hj'⟩, pre.hgSub_nYf ⟨j, hj'⟩, pre.hgSub_nXl ⟨j, hj'⟩, pre.hgSub_nYl ⟨j, hj'⟩⟩
  · intro v hv
    exact cc.hmCI0_iff v hv

/-! ## 4. Top-Level Constructor `planarCropRunFacts_of_pre` -/

public section

/-- Construct `PlanarCropRunFacts I` from `I.Pre lemma107PlanarD`. -/
theorem planarCropRunFacts_of_pre (I : Lemma107PlanarInput) (hpre : I.Pre lemma107PlanarD) :
    Nonempty (PlanarCropRunFacts I) := by
  classical
  have ⟨_, hn, hS, _, hCyl, hs, hc, hP, _, _, hblk, hL, hlink, hout, _, _⟩ := hpre
  obtain ⟨cc⟩ := planarCropDet_cert I hpre
  have hr2 : 2 ≤ I.r := by
    have h1 : 1 ≤ lemma107PlanarD I.p := by simp [lemma107PlanarD, wallBandStepD, bandStepD]
    have := cc.hr; wr_nlinarith
  have hg_lt : I.c + Wall.lemma106L I.p + 1 < I.s := bandStep_g_lt hn cc.hc_room
  have hr0_lt : I.c + 1 < I.s := by
    have : 0 < Wall.lemma106L I.p := by simp [Wall.lemma106L]
    wr_omega
  obtain ⟨hFg_cyc, hFr0_cyc, hFg_len, hFr0_len, hΓg_cyc, hΓg_val, hΓg_len, hΩg_len,
    hsideOut_bridge, hMout_labN⟩ := lpCropCycleAndSide_facts I hg_lt hr0_lt
  obtain ⟨inp⟩ := preparePlanarStepInputs I.T I.hR I.arcChoice hn hs I.hN I.P hP ⟨I.c, hc⟩ cc.hc_room
    I.r hr2 I.blk hblk I.L I.Gd I.gpairs hL hlink hout
  obtain ⟨pre⟩ := planarCrop_prepare I.T hS I.hR hCyl I.arcChoice hn hs I.hN cc.hc_room cc.hr
    inp.P_paths inp.radX₀ inp.radY₀ inp.radG1 inp.radG2
    inp.hRadX₀_orth inp.hRadY₀_orth inp.hG1_orth inp.hG2_orth inp.hAll_disj inp.hAll_cyc
    (I.L ++ I.Gd) inp.R_crop inp.hL_path inp.hL_disj inp.hR_orth inp.hR_disj inp.hcot
    inp.hP_in_crop inp.hP_disj I.Gd inp.hguards_disj inp.hguards_miss_P inp.hguards_in_crop cc.rc
  obtain ⟨hbX0_eq, hbY0_eq, hbR_eq, hXg_eq, hYg_eq, hbank_ord, hkeptE_ok, hΩg_ok⟩ :=
    lpCropBanks_and_masks I hpre cc inp pre
  have hg_b_eq := lpCropGuardB_eq I hpre cc inp pre hbR_eq
  obtain ⟨hL_cropOk, hP_crop_eq⟩ := lpCropP_facts I hpre cc inp pre hbX0_eq hbY0_eq
  obtain ⟨hGd_cropOk, hGd_crop_eq⟩ := lpCropGd_facts I hpre cc inp pre hg_b_eq
  have hL_len : I.r ≤ I.L.length := by rw [hL]; simp [BandKind.pairs]
  have hgpairs_len : I.gpairs.length = I.Gd.length := inp.hGd_len.symm
  have hgpairs_lt : ∀ j < I.Gd.length,
      (I.gpairs.getD j (0, 0)).1 < I.K ∧ (I.gpairs.getD j (0, 0)).2 < I.K := fun j hj => by
    obtain ⟨h1, h2, _, _⟩ := inp.hGd_ends ⟨j, hj⟩
    rw [List.getD_eq_getElem _ _ (by rw [hgpairs_len]; exact hj)]
    exact ⟨h1, h2⟩
  have hP_crop_enc_le : (planarCropDet I).P_crop.encode.length ≤ (Transaction.mk I.L).encode.length :=
    cropTx_encode_le I.L I.r (fun j => (planarCropDet I).bX0.getD j 0)
      (fun j => (planarCropDet I).bY0.getD j 0) _ _ hL_len fun j hj =>
        (inp.hL_path _ (List.mem_append_left _ (List.getElem_mem _))).2.2.1
  have hGd_crop_enc_le : (planarCropDet I).Gd_crop.encode.length ≤ (Transaction.mk I.Gd).encode.length :=
    cropTx_encode_le I.Gd I.Gd.length
      (fun j => (planarCropDet I).bRay.getD (I.gpairs.getD j (0, 0)).1 0)
      (fun j => (planarCropDet I).bRay.getD (I.gpairs.getD j (0, 0)).2 0) _ _ le_rfl fun j hj =>
        (inp.hL_path _ (List.mem_append_right _ (List.getElem_mem _))).2.2.1
  exact ⟨{
    cc := cc, hg_lt := hg_lt, hr0_lt := hr0_lt
    hM_valid := I.T.valid, hM_sph := I.T.sphere
    hrawG_cyc := hFg_cyc, hrawR0_cyc := hFr0_cyc
    hrawG_len := hFg_len, hrawR0_len := hFr0_len
    hΓg_cyc := hΓg_cyc, hΓg_val := hΓg_val
    hΓg_len := hΓg_len, hΩg_len := hΩg_len
    hbank_ord := hbank_ord, hkeptE_ok := hkeptE_ok, hΩg_ok := hΩg_ok
    hL_len := hL_len, hgpairs_len := hgpairs_len, hgpairs_lt := hgpairs_lt
    hL_cropOk := hL_cropOk, hGd_cropOk := hGd_cropOk
    hP_crop_eq := hP_crop_eq, hGd_crop_eq := hGd_crop_eq
    hP_crop_enc_le := hP_crop_enc_le, hGd_crop_enc_le := hGd_crop_enc_le
    hsideOut_bridge := hsideOut_bridge, hMout_labN := hMout_labN
    hr0Verts_eq := fun vInv rem _ hvI => lpCropR0Verts_eq I hpre cc hr0_lt vInv rem hvI
    hstrip_pre := fun rem =>
      lpCropStrip_pre I hpre cc inp pre hbX0_eq hbY0_eq hXg_eq hYg_eq hg_b_eq rem }⟩

end

end MinorDecomp
