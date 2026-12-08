/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MinorDecomp.Nest.BandAlgoPlanarCertHost
public import MinorDecomp.Nest.Lemma107BandWords
public import MinorDecomp.Nest.Lemma108Contract
import Mathlib.Data.List.GetD
import Mathlib.Data.List.OfFn
import MinorDecomp.Wram.FastArithHook

/-!
# Stage 6 Complete Certification for Planar Lemma 10.7 (`BandAlgoPlanarCertMain`)

Certifies the full deterministic planar Lemma 10.7 pipeline (`planarPictureDet`,
`planarPicturePartsDet`, `planarPictureWordsDet` in `Nest/BandAlgoPlanarDet.lean`):

1. `lpSphereParts_eq`: proves `lpSphereParts sp = B.parts` (and `lpSphereWords sp = B.words`)
   when `sp : PlanarSphereDet` matches a `BandSphere G n` on `M`, `fOpen`, `fOut`, `ports`,
   `cells`, `refs`, `D`, and `Γ`.
2. `planarPicturePartsDet_eq_aux`: aligns all 13 part groups of `planarPicturePartsDet` with
   `BandSphereData.parts` of `planarData_of_given ... shc.G'`.
3. `planarPictureDet_certifies`: final deterministic certification theorem with zero temporary
   hypotheses, proving `IsPlanarPictureAnswer lemma107PlanarD I (planarPictureWordsDet I st)`.
-/

namespace MinorDecomp

open MinorDecomp.Nest MinorDecomp.Wall MinorDecomp.Wram MinorDecomp.LetterKind

/-! ## 1. Auxiliary Helpers for Masks, `List.ofFn`, and Sphere Parts -/

private lemma list_ofFn_two {α : Type*} (f : Fin BandKind.planar.openings → α) :
    List.ofFn f = [f ⟨0, by decide⟩, f ⟨1, by decide⟩] := by
  apply List.ext_getElem (by rfl)
  intro j h1 h2
  rw [List.length_ofFn] at h1
  change j < 2 at h1
  simp only [List.getElem_ofFn]
  have : j = 0 ∨ j = 1 := by wr_omega
  rcases this with rfl | rfl <;> rfl

private lemma list_ofFn_one {α : Type*} (f : Fin BandKind.planar.families → α) :
    List.ofFn f = [f ⟨0, by decide⟩] := by
  apply List.ext_getElem (by rfl)
  intro j h1 h2
  rw [List.length_ofFn] at h1
  change j < 1 at h1
  simp only [List.getElem_ofFn]
  have : j = 0 := by wr_omega
  subst this; rfl

private lemma markListMask_getD_eq_one (N : ℕ) (ls : List ℕ) {i : ℕ} (hi : i < N) :
    (markListMask N ls).getD i 0 = 1 ↔ i ∈ ls := by
  rw [List.getD_eq_getElem _ _ (by simp [markListMask, hi])]
  simp only [markListMask, List.getElem_map, List.getElem_range]
  split_ifs with h <;> simp [h]

private lemma markListMask_bit (N : ℕ) (ls : List ℕ) {i : ℕ} (hi : i < N) :
    (markListMask N ls).getD i 0 = 0 ∨ (markListMask N ls).getD i 0 = 1 := by
  rw [List.getD_eq_getElem _ _ (by simp [markListMask, hi])]
  simp only [markListMask, List.getElem_map, List.getElem_range]
  split_ifs <;> simp

private lemma lcNodeList_mem_iff' (M : NodeMap) (v : ℕ) :
    v ∈ lcNodeList M ↔ M.IsNode v := by
  unfold lcNodeList
  simp only [List.mem_filterMap, List.mem_range]
  constructor
  · rintro ⟨z, hz, hsome⟩
    by_cases h0 : M.labN z = 0
    · simp [h0] at hsome
    · simp only [h0, ↓reduceIte, Option.some.injEq] at hsome
      have hsucc : M.labN z = v + 1 := by wr_omega
      exact ⟨⟨z, hz⟩, (labN_eq_succ_iff M (z := ⟨z, hz⟩)).mp hsucc⟩
  · rintro ⟨z, hz⟩
    refine ⟨z.1, z.2, ?_⟩
    have hsucc : M.labN z.1 = v + 1 := (labN_eq_succ_iff M (z := z)).mpr hz
    simp [hsucc]

private lemma bandVoutMaskDet_bit (n : ℕ) (innerVMask z1Mask rectVMask portsMask : List ℕ)
    {v : ℕ} (hv : v < n) :
    (bandVoutMaskDet n innerVMask z1Mask rectVMask portsMask).getD v 0 = 0 ∨
    (bandVoutMaskDet n innerVMask z1Mask rectVMask portsMask).getD v 0 = 1 := by
  rw [List.getD_eq_getElem _ _ (by simp [bandVoutMaskDet, hv])]
  simp only [bandVoutMaskDet, List.getElem_ofFn]
  split_ifs <;> simp

private lemma bandEoutMaskDet_bit (G : Graph) (innerEMask z1Mask rectEMask : List ℕ)
    {e : ℕ} (he : e < G.m) :
    (bandEoutMaskDet G innerEMask z1Mask rectEMask).getD e 0 = 0 ∨
    (bandEoutMaskDet G innerEMask z1Mask rectEMask).getD e 0 = 1 := by
  rw [List.getD_eq_getElem _ _ (by simp [bandEoutMaskDet, he])]
  simp only [bandEoutMaskDet, List.getElem_ofFn]
  split_ifs <;> simp

private lemma planarCropDet_vMask_bit (I : Lemma107PlanarInput) {v : ℕ} (hv : v < I.S.graph.n) :
    (planarCropDet I).vMask_g.getD v 0 = 0 ∨ (planarCropDet I).vMask_g.getD v 0 = 1 := by
  change (markListMask I.S.graph.n _).getD v 0 = 0 ∨ (markListMask I.S.graph.n _).getD v 0 = 1
  exact markListMask_bit I.S.graph.n _ hv

private lemma planarCropDet_eMask_bit (I : Lemma107PlanarInput) {e : ℕ} (he : e < I.S.graph.m) :
    (planarCropDet I).eMask_g.getD e 0 = 0 ∨ (planarCropDet I).eMask_g.getD e 0 = 1 := by
  change (markListMask I.S.graph.m _).getD e 0 = 0 ∨ (markListMask I.S.graph.m _).getD e 0 = 1
  exact markListMask_bit I.S.graph.m _ he

private lemma planarRectDet_zMask_bit (I : Lemma107PlanarInput) (cr : PlanarCropDet)
    (st : PlanarStripOut) {v : ℕ} (hv : v < I.S.graph.n) :
    (planarRectDet I cr st).zMask.getD v 0 = 0 ∨ (planarRectDet I cr st).zMask.getD v 0 = 1 := by
  change (markListMask I.S.graph.n _).getD v 0 = 0 ∨ (markListMask I.S.graph.n _).getD v 0 = 1
  exact markListMask_bit I.S.graph.n _ hv

private lemma planarRectDet_selAll_len (I : Lemma107PlanarInput) (cr : PlanarCropDet)
    (st : PlanarStripOut) :
    (planarRectDet I cr st).selAll.length = 8 * I.n := by
  simp [planarRectDet]

private lemma lpPeelSphereDet_ports (G : Graph) (n : ℕ) (rb : PlanarRefBandDet)
    (fOpenRef : ℕ) (ports : List ℕ) (Ds : List Cycle) (Γs : List (List ℕ)) (Γ_other : List ℕ) :
    (lpPeelSphereDet G n rb fOpenRef ports Ds Γs Γ_other).ports = ports := by
  unfold lpPeelSphereDet; split_ifs with hout
  · dsimp only; split_ifs <;> rfl
  · rfl

private lemma planarSpheresHostDet_ports (I : Lemma107PlanarInput) (rc2 : PlanarRectDet)
    (rb : PlanarRefBandDet) (cyc : PlanarCyclesDet) :
    (planarSpheresHostDet I rc2 rb cyc).sph0.ports =
      bandOpeningDet rc2.xR rc2.yR rc2.inR rb.inG1 ∧
    (planarSpheresHostDet I rc2 rb cyc).sph1.ports =
      bandOpeningDet rc2.y1 rc2.x1 rc2.inL rb.inG2 := by
  unfold planarSpheresHostDet
  split_ifs with h1
  · dsimp only; split_ifs with h2 <;>
      exact ⟨lpPeelSphereDet_ports _ _ _ _ _ _ _ _, lpPeelSphereDet_ports _ _ _ _ _ _ _ _⟩
  · exact ⟨lpPeelSphereDet_ports _ _ _ _ _ _ _ _, lpPeelSphereDet_ports _ _ _ _ _ _ _ _⟩

private lemma lpSphereParts_eq {G : Graph} {n : ℕ} (B : BandSphere G n) (sp : PlanarSphereDet)
    (hM : B.M = sp.M) (hfo : B.fOpen.1 = sp.fOpen) (hfout : B.fOut.1 = sp.fOut)
    (hports : B.ports = sp.ports) (hcells : B.cells = sp.cells)
    (hrefs : ∀ k : Fin B.cells.length,
      (B.refs k).faceA.1 = sp.faceAs.getD k.1 0 ∧
      (B.refs k).faceB.1 = sp.faceBs.getD k.1 0 ∧
      ∀ a ∈ B.cells[k].ports, ∀ b ∈ B.cells[k].ports,
        ((B.refs k).chord a b).1 = sp.chord k.1 a b)
    (hDΓ : ∀ i : Fin (3 * n + 2),
      B.D i = sp.D.getD i.1 ⟨[], []⟩ ∧ (B.Γ i).map Fin.val = sp.Γ.getD i.1 [])
    (hDlen : sp.D.length = 3 * n + 2) (hΓlen : sp.Γ.length = 3 * n + 2) :
    lpSphereParts sp = B.parts := by
  have h1 : [sp.M.encode, [sp.fOpen, sp.fOut, sp.cells.length], sp.ports] =
      [B.M.encode, [B.fOpen.1, B.fOut.1, B.cells.length], B.ports] := by
    rw [← hM, ← hfo, ← hfout, ← hcells, ← hports]
  have h2 : sp.cells.map Cell.encode = List.ofFn (fun k : Fin B.cells.length => B.cells[k].encode) := by
    apply List.ext_getElem (by simp [hcells])
    intro j h1' h2'
    have hj : j < B.cells.length := by rw [List.length_ofFn] at h2'; exact h2'
    have hjs : j < sp.cells.length := by rw [List.length_map] at h1'; exact h1'
    simp only [List.getElem_map, List.getElem_ofFn]
    exact congrArg Cell.encode (by
      have h := congrArg (fun l : List Cell => l.getD j emptyCell) hcells.symm
      rwa [List.getD_eq_getElem _ _ hjs, List.getD_eq_getElem _ _ hj] at h)
  have h3 : (List.range sp.cells.length).map (lpRefWords sp) = List.ofFn B.refWords := by
    apply List.ext_getElem (by simp [hcells])
    intro j h1' h2'
    have hj : j < B.cells.length := by simpa using h2'
    simp only [List.getElem_map, List.getElem_range, List.getElem_ofFn]
    unfold lpRefWords BandSphere.refWords
    obtain ⟨hfa, hfb, hch⟩ := hrefs ⟨j, hj⟩
    have hcell_get : sp.cells.getD j emptyCell = B.cells[j]'hj := by
      rw [← hcells, List.getD_eq_getElem _ _ hj]
    rw [hfa, hfb, hcell_get]
    congr 1
    apply List.flatMap_congr
    intro a ha
    apply List.map_congr_left
    intro b hb
    exact (hch a ha b hb).symm
  have h4 : sp.D.map Cycle.verts = List.ofFn (fun i : Fin (3 * n + 2) => (B.D i).verts) := by
    apply List.ext_getElem (by simp [hDlen])
    intro j h1' h2'
    have hj : j < 3 * n + 2 := by rw [List.length_ofFn] at h2'; exact h2'
    have hjs : j < sp.D.length := hDlen.symm ▸ hj
    simp only [List.getElem_map, List.getElem_ofFn]
    rw [(hDΓ ⟨j, hj⟩).1, List.getD_eq_getElem _ _ hjs]
  have h5 : sp.D.map Cycle.edges = List.ofFn (fun i : Fin (3 * n + 2) => (B.D i).edges) := by
    apply List.ext_getElem (by simp [hDlen])
    intro j h1' h2'
    have hj : j < 3 * n + 2 := by rw [List.length_ofFn] at h2'; exact h2'
    have hjs : j < sp.D.length := hDlen.symm ▸ hj
    simp only [List.getElem_map, List.getElem_ofFn]
    rw [(hDΓ ⟨j, hj⟩).1, List.getD_eq_getElem _ _ hjs]
  have h6 : sp.Γ = List.ofFn (fun i : Fin (3 * n + 2) => (B.Γ i).map Fin.val) := by
    apply List.ext_getElem (by simp [hΓlen])
    intro j h1' h2'
    have hj : j < 3 * n + 2 := by rw [List.length_ofFn] at h2'; exact h2'
    have hjs : j < sp.Γ.length := hΓlen.symm ▸ hj
    simp only [List.getElem_ofFn]
    rw [(hDΓ ⟨j, hj⟩).2, List.getD_eq_getElem _ _ hjs]
  unfold lpSphereParts BandSphere.parts
  rw [h1, h2, h3, h4, h5, h6]

/-! ## 2. Stage 6 Parts Alignment (`planarPicturePartsDet_eq_aux`) -/

private noncomputable def planarPicturePartsAt (I : Lemma107PlanarInput)
    (cr : PlanarCropDet) (rc2 : PlanarRectDet) (sh : PlanarSpheresHostDet) : List (List ℕ) :=
  let G := I.S.graph
  let portsAllMask := markListMask G.n (sh.sph0.ports ++ sh.sph1.ports)
  let voutMask := bandVoutMaskDet G.n cr.vMask_g rc2.zMask rc2.rectVMask portsAllMask
  let eoutMask := bandEoutMaskDet G cr.eMask_g rc2.zMask rc2.rectEMask
  let topIdx := 3 * I.n + 1
  let ports0Mask := markListMask G.n sh.sph0.ports
  let ports1Mask := markListMask G.n sh.sph1.ports
  let d0TopMask := markListMask G.n (sh.sph0.D.getD topIdx ⟨[], []⟩).verts
  let d1TopMask := markListMask G.n (sh.sph1.D.getD topIdx ⟨[], []⟩).verts
  let node0Mask := markListMask G.n (lcNodeList sh.sph0.M)
  let node1Mask := markListMask G.n (lcNodeList sh.sph1.M)
  let o0 : Fin BandKind.planar.openings := ⟨0, by decide⟩
  let o1 : Fin BandKind.planar.openings := ⟨1, by decide⟩
  let cut0 := List.ofFn fun k : Fin (I.nG o0) => bandCutDet (I.P (I.gap o0 k)) ports0Mask
  let cut1 := List.ofFn fun k : Fin (I.nG o1) => bandCutDet (I.P (I.gap o1 k)) ports1Mask
  let join0 := List.ofFn fun k : Fin (I.nG o0) =>
    bandJoinDet (I.P (I.gap o0 k)) (cut0.getD k.1 0) d0TopMask node0Mask
  let join1 := List.ofFn fun k : Fin (I.nG o1) =>
    bandJoinDet (I.P (I.gap o1 k)) (cut1.getD k.1 0) d1TopMask node1Mask
  let enter0 := List.replicate (I.nG o0) 0
  let enter1 := List.replicate (I.nG o1) 0
  let sel := bandSelDet rc2.selAll I.n
  [rc2.zMask, [cr.g], voutMask, eoutMask] ++
    [cut0, cut1] ++ [join0, join1] ++ [enter0, enter1] ++ [sel] ++
    [lpSphereWords sh.sph0, lpSphereWords sh.sph1] ++
    (sh.sph0.insideV ++ sh.sph1.insideV) ++
    (sh.sph0.insideE ++ sh.sph1.insideE) ++
    [sh.sph0.coreV, sh.sph1.coreV] ++
    [sh.sph0.coreE, sh.sph1.coreE] ++
    [sh.host.encode, [sh.hole0, sh.hole1], [sh.rev0.toNat, sh.rev1.toNat]]

private lemma planarPicturePartsDet_eq_at (I : Lemma107PlanarInput) (st : PlanarStripOut) :
    planarPicturePartsDet I st =
      planarPicturePartsAt I (planarCropDet I) (planarRectDet I (planarCropDet I) st)
        (planarSpheresHostDet I (planarRectDet I (planarCropDet I) st)
          (planarRefBandDet (planarCropDet I) (planarRectDet I (planarCropDet I) st))
          (planarCyclesDet I (planarCropDet I) (planarRectDet I (planarCropDet I) st)
            (planarRefBandDet (planarCropDet I) (planarRectDet I (planarCropDet I) st)))) := by
  unfold planarPicturePartsDet planarPictureDet planarPicturePartsAt
  dsimp only

private theorem planarPicturePartsDet_eq_aux (I : Lemma107PlanarInput) {st : PlanarStripOut}
    (hS_valid : I.S.graph.IsValid)
    (hP_verts : ∀ a : Fin I.K, ∀ v ∈ (I.P a).verts, v < I.S.graph.n)
    (cc : PlanarCropCert I)
    (cr : PlanarCropDet) (rc2 : PlanarRectDet) (rb_det : PlanarRefBandDet)
    (sh : PlanarSpheresHostDet)
    (hg_cr : cr.g = I.c + Wall.lemma106L I.p + 1)
    (hvMask_iff : ∀ v < I.S.graph.n, cr.vMask_g.getD v 0 ≠ 0 ↔
      v ∈ (I.T.innerSubgraph I.arcChoice cc.rc.Γ_g).verts)
    (heMask_iff : ∀ e < I.S.graph.m, cr.eMask_g.getD e 0 ≠ 0 ↔
      e ∈ (I.T.innerSubgraph I.arcChoice cc.rc.Γ_g).edges)
    (hvMask_bit : ∀ v < I.S.graph.n, cr.vMask_g.getD v 0 = 0 ∨ cr.vMask_g.getD v 0 = 1)
    (heMask_bit : ∀ e < I.S.graph.m, cr.eMask_g.getD e 0 = 0 ∨ cr.eMask_g.getD e 0 = 1)
    (hzMask_bit : ∀ v < I.S.graph.n, rc2.zMask.getD v 0 = 0 ∨ rc2.zMask.getD v 0 = 1)
    (hselAll_len : rc2.selAll.length = 8 * I.n)
    (hsh_ports0 : sh.sph0.ports = bandOpeningDet rc2.xR rc2.yR rc2.inR rb_det.inG1)
    (hsh_ports1 : sh.sph1.ports = bandOpeningDet rc2.y1 rc2.x1 rc2.inL rb_det.inG2)
    (bc : PlanarBandCertAt I st cc rc2 rb_det)
    (shc : PlanarSpheresHostCertAt I st cc rc2 rb_det bc sh) :
    planarPicturePartsAt I cr rc2 sh =
      (planarData_of_given I.T I.hR I.arcChoice I.hN I.P I.c I.r I.blk I.L I.Gd
        I.gpairs I.nG I.gap shc.G').parts := by
  unfold planarPicturePartsAt
  dsimp only
  let G := I.S.graph
  let portsAllMask := markListMask G.n (sh.sph0.ports ++ sh.sph1.ports)
  let voutMask := bandVoutMaskDet G.n cr.vMask_g rc2.zMask rc2.rectVMask portsAllMask
  let eoutMask := bandEoutMaskDet G cr.eMask_g rc2.zMask rc2.rectEMask
  let topIdx := 3 * I.n + 1
  let ports0Mask := markListMask G.n sh.sph0.ports
  let ports1Mask := markListMask G.n sh.sph1.ports
  let d0TopMask := markListMask G.n (sh.sph0.D.getD topIdx ⟨[], []⟩).verts
  let d1TopMask := markListMask G.n (sh.sph1.D.getD topIdx ⟨[], []⟩).verts
  let node0Mask := markListMask G.n (lcNodeList sh.sph0.M)
  let node1Mask := markListMask G.n (lcNodeList sh.sph1.M)
  let o0 : Fin BandKind.planar.openings := ⟨0, by decide⟩
  let o1 : Fin BandKind.planar.openings := ⟨1, by decide⟩
  let cut0 := List.ofFn fun k : Fin (I.nG o0) => bandCutDet (I.P (I.gap o0 k)) ports0Mask
  let cut1 := List.ofFn fun k : Fin (I.nG o1) => bandCutDet (I.P (I.gap o1 k)) ports1Mask
  let join0 := List.ofFn fun k : Fin (I.nG o0) =>
    bandJoinDet (I.P (I.gap o0 k)) (cut0.getD k.1 0) d0TopMask node0Mask
  let join1 := List.ofFn fun k : Fin (I.nG o1) =>
    bandJoinDet (I.P (I.gap o1 k)) (cut1.getD k.1 0) d1TopMask node1Mask
  let enter0 := List.replicate (I.nG o0) 0
  let enter1 := List.replicate (I.nG o1) 0
  let sel := bandSelDet rc2.selAll I.n
  let partsDet : List (List ℕ) :=
    [rc2.zMask, [cr.g], voutMask, eoutMask] ++
      [cut0, cut1] ++ [join0, join1] ++ [enter0, enter1] ++ [sel] ++
      [lpSphereWords sh.sph0, lpSphereWords sh.sph1] ++
      (sh.sph0.insideV ++ sh.sph1.insideV) ++
      (sh.sph0.insideE ++ sh.sph1.insideE) ++
      [sh.sph0.coreV, sh.sph1.coreV] ++
      [sh.sph0.coreE, sh.sph1.coreE] ++
      [sh.host.encode, [sh.hole0, sh.hole1], [sh.rev0.toNat, sh.rev1.toNat]]
  change partsDet = _
  let d := planarData_of_given I.T I.hR I.arcChoice I.hN I.P I.c I.r I.blk I.L I.Gd
    I.gpairs I.nG I.gap shc.G'
  have hdf := planarData_of_given_fields I.T I.hR I.arcChoice I.hN I.P I.c I.r I.blk I.L I.Gd
    I.gpairs I.nG I.gap shc.G'
  -- Group 1: `zMask`, `[g]`, `voutMask`, `eoutMask`.
  have hZ_eq : rc2.zMask = setMask G.n d.Z := by
    refine list_eq_setMask_of_bits G.n d.Z rc2.zMask bc.hzMask_len
      (fun v hv => hzMask_bit v hv) (fun v hv => ?_)
    have hbit := hzMask_bit v hv
    have h1 : rc2.zMask.getD v 0 = 1 ↔ rc2.zMask.getD v 0 ≠ 0 := by wr_omega
    rw [h1, bc.hzMask_iff v hv, hdf.1, shc.hZ, bc.hG_Z]
    rfl
  have hg_eq : cr.g = d.g := by
    rw [hg_cr, hdf.2.1, shc.hg, bc.hG_g]
  have hVout_eq : voutMask = setMask G.n d.Vout := by
    have hspec := bandVoutMaskDet_spec
      (innerV := (I.T.innerSubgraph I.arcChoice cc.rc.Γ_g).verts)
      (Z1 := ((stripZ cc.rc.S_g st.M_Z).image cc.rc.emb.vEmb : Set ℕ))
      (rectV := cc.rc.emb.vEmb '' bc.rcert.rect.V_rect)
      (portsAll := {v | v ∈ sh.sph0.ports ∨ v ∈ sh.sph1.ports})
      cr.vMask_g rc2.zMask rc2.rectVMask portsAllMask
      (fun v hv => by
        have hbit := hvMask_bit v hv
        exact (show cr.vMask_g.getD v 0 = 1 ↔ cr.vMask_g.getD v 0 ≠ 0 by wr_omega).trans (hvMask_iff v hv))
      (fun v hv => by
        rw [show rc2.zMask.getD v 0 = 0 ↔ ¬ rc2.zMask.getD v 0 ≠ 0 by simp, bc.hzMask_iff v hv]; rfl)
      (fun v hv => by
        rw [show rc2.rectVMask.getD v 0 = 0 ↔ ¬ rc2.rectVMask.getD v 0 ≠ 0 by simp,
          bc.rcert.hrectVMask_iff v hv])
      (fun v hv => by
        rw [markListMask_getD_eq_one G.n _ hv, List.mem_append]; rfl)
    refine list_eq_setMask_of_bits G.n d.Vout voutMask hspec.1
      (fun v hv => bandVoutMaskDet_bit G.n _ _ _ _ hv) (fun v hv => ?_)
    rw [hspec.2 v hv, hdf.2.2.1, shc.hVout, bc.hG_Vout]
    have hp0 : (bc.G.sph ⟨0, by decide⟩).ports = sh.sph0.ports := by
      rw [bc.hports0, hsh_ports0, bandOpeningDet, bc.rcert.hxR, bc.rcert.hyR, bc.rcert.hinR,
        bc.hinG1_eq]
    have hp1 : (bc.G.sph ⟨1, by decide⟩).ports = sh.sph1.ports := by
      rw [bc.hports1, hsh_ports1, bandOpeningDet, bc.rcert.hy1, bc.rcert.hx1, bc.rcert.hinL,
        bc.hinG2_eq]
    simp only [Set.mem_union, Set.mem_ofPred_eq, hp0, hp1, Finset.mem_coe]
    tauto
  have hEout_eq : eoutMask = setMask G.m d.Eout := by
    have hG_end : ∀ e : Fin G.m, (G.edge e).1 < G.n ∧ (G.edge e).2 < G.n := fun e =>
      hS_valid _ (List.getElem_mem e.2)
    have hspec := bandEoutMaskDet_spec hG_end
      (innerE := (I.T.innerSubgraph I.arcChoice cc.rc.Γ_g).edges)
      (Z1 := ((stripZ cc.rc.S_g st.M_Z).image cc.rc.emb.vEmb : Set ℕ))
      (rectE := cc.rc.emb.eEmb '' bc.rcert.rect.E_rect)
      cr.eMask_g rc2.zMask rc2.rectEMask
      (fun e he => by
        have hbit := heMask_bit e he
        exact (show cr.eMask_g.getD e 0 = 1 ↔ cr.eMask_g.getD e 0 ≠ 0 by wr_omega).trans (heMask_iff e he))
      (fun v hv => by
        rw [show rc2.zMask.getD v 0 = 0 ↔ ¬ rc2.zMask.getD v 0 ≠ 0 by simp, bc.hzMask_iff v hv]; rfl)
      (fun e he => by
        rw [show rc2.rectEMask.getD e 0 = 0 ↔ ¬ rc2.rectEMask.getD e 0 ≠ 0 by simp,
          bc.rcert.hrectEMask_iff e he])
    refine list_eq_setMask_of_bits G.m d.Eout eoutMask hspec.1
      (fun e he => bandEoutMaskDet_bit G _ _ _ he) (fun e he => ?_)
    rw [hspec.2 e he, hdf.2.2.2.1, shc.hEout, bc.hG_Eout]
    simp only [Set.mem_ofPred_eq, Finset.mem_coe]
    exact ⟨fun h => ⟨he, h⟩, fun ⟨_, h⟩ => h⟩
  -- Group 2 & 3: `cut0`, `cut1`, `join0`, `join1`.
  have hcut_aux : ∀ (o : Fin BandKind.planar.openings) (portsL : List ℕ)
      (hportsL : (shc.G'.sph o).ports = portsL) (k : Fin (I.nG o)),
      bandCutDet (I.P (I.gap o k)) (markListMask G.n portsL) = d.cut o k := by
    intro o portsL hportsL k
    rw [hdf.2.2.2.2.1]
    have hco := shc.G'.rays.cut_opening o k
    have hlt := (shc.G'.rays.join_lt_cut o k).2
    refine bandCutDet_spec (S := {v | v ∈ portsL}) (fun j hj => ?_) hlt ?_ ?_
    · have hvlt : (I.P (I.gap o k)).verts.getD j 0 < G.n := by
        rw [List.getD_eq_getElem _ _ hj]
        exact hP_verts (I.gap o k) _ (List.getElem_mem hj)
      rw [markListMask_getD_eq_one G.n portsL hvlt]; rfl
    · rw [← List.getD_eq_getElem _ 0 hlt, ← hportsL]; exact hco.1
    · intro t ht
      have ht' := Nat.lt_trans ht hlt
      rw [← List.getD_eq_getElem _ 0 ht', ← hportsL]
      exact hco.2.2 t ht o
  have hcut0_eq : cut0 = List.ofFn fun k => d.cut o0 k := by
    apply List.ext_getElem (by simp [cut0])
    intro j hj _
    have hj' : j < I.nG o0 := by simpa [cut0] using hj
    simp only [cut0, List.getElem_ofFn]
    exact hcut_aux o0 sh.sph0.ports shc.hsph0_ports ⟨j, hj'⟩
  have hcut1_eq : cut1 = List.ofFn fun k => d.cut o1 k := by
    apply List.ext_getElem (by simp [cut1])
    intro j hj _
    have hj' : j < I.nG o1 := by simpa [cut1] using hj
    simp only [cut1, List.getElem_ofFn]
    exact hcut_aux o1 sh.sph1.ports shc.hsph1_ports ⟨j, hj'⟩
  have hjoin_aux : ∀ (o : Fin BandKind.planar.openings) (sp : PlanarSphereDet)
      (hM : (shc.G'.sph o).M = sp.M)
      (hDtop : (shc.G'.sph o).D (BandSphere.top I.n) = sp.D.getD topIdx ⟨[], []⟩)
      (cutL : List ℕ) (hcutL : cutL = List.ofFn fun k => d.cut o k) (k : Fin (I.nG o)),
      bandJoinDet (I.P (I.gap o k)) (cutL.getD k.1 0)
        (markListMask G.n (sp.D.getD topIdx ⟨[], []⟩).verts)
        (markListMask G.n (lcNodeList sp.M)) = d.join o k := by
    classical
    intro o sp hM hDtop cutL hcutL k
    have hck : cutL.getD k.1 0 = shc.G'.rays.cut o k := by
      rw [hcutL, List.getD_eq_getElem _ _ (by simp [k.2]), List.getElem_ofFn, hdf.2.2.2.2.1]
    rw [hck, hdf.2.2.2.2.2.1]
    obtain ⟨hjlt, hclt⟩ := shc.G'.rays.join_lt_cut o k
    have hjl := shc.G'.rays.join_last o k
    let S : Finset (Fin (shc.G'.rays.cut o k)) :=
      Finset.univ.filter fun j =>
        (I.P (I.gap o k)).verts[j.1]'(Nat.lt_trans j.2 hclt) ∈ ((shc.G'.sph o).D (BandSphere.top I.n)).verts ∧
        (shc.G'.sph o).M.IsNode ((I.P (I.gap o k)).verts[j.1]'(Nat.lt_trans j.2 hclt))
    have hmem_join : (⟨shc.G'.rays.join o k, hjlt⟩ : Fin (shc.G'.rays.cut o k)) ∈ S := by
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
      have hget := List.getD_eq_getElem (I.P (I.gap o k)).verts 0 (Nat.lt_trans hjlt hclt)
      rw [← hget]
      exact ⟨hjl.1, hjl.2.2.1⟩
    have hne : S.Nonempty := ⟨⟨shc.G'.rays.join o k, hjlt⟩, hmem_join⟩
    have hspec := bandJoinDet_spec (le_of_lt hclt)
      (A := {v | v ∈ ((shc.G'.sph o).D (BandSphere.top I.n)).verts})
      (B := {v | (shc.G'.sph o).M.IsNode v})
      (maskA := markListMask G.n (sp.D.getD topIdx ⟨[], []⟩).verts)
      (maskB := markListMask G.n (lcNodeList sp.M))
      (fun j hj => by
        have hjP : j < (I.P (I.gap o k)).verts.length := Nat.lt_trans hj hclt
        have hvlt : (I.P (I.gap o k)).verts.getD j 0 < G.n := by
          rw [List.getD_eq_getElem _ _ hjP]; exact hP_verts (I.gap o k) _ (List.getElem_mem hjP)
        rw [markListMask_getD_eq_one G.n _ hvlt, ← hDtop]; rfl)
      (fun j hj => by
        have hjP : j < (I.P (I.gap o k)).verts.length := Nat.lt_trans hj hclt
        have hvlt : (I.P (I.gap o k)).verts.getD j 0 < G.n := by
          rw [List.getD_eq_getElem _ _ hjP]; exact hP_verts (I.gap o k) _ (List.getElem_mem hjP)
        rw [markListMask_getD_eq_one G.n _ hvlt, lcNodeList_mem_iff', ← hM]; rfl)
      S (fun j => by simp [S]) hne
    rw [hspec]
    apply le_antisymm
    · by_contra hgt
      have hgt' : shc.G'.rays.join o k < (S.max' hne).1 := Nat.lt_of_not_ge hgt
      have hmax_mem := Finset.max'_mem S hne
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hmax_mem
      have hget := List.getD_eq_getElem (I.P (I.gap o k)).verts 0 (Nat.lt_trans (S.max' hne).2 hclt)
      rw [← hget] at hmax_mem
      exact (hjl.2.2.2 (S.max' hne).1 hgt' (le_of_lt (S.max' hne).2) hmax_mem.1).2 hmax_mem.2
    · exact Finset.le_max' S ⟨shc.G'.rays.join o k, hjlt⟩ hmem_join
  have hjoin0_eq : join0 = List.ofFn fun k => d.join o0 k := by
    apply List.ext_getElem (by simp [join0])
    intro j hj _
    have hj' : j < I.nG o0 := by simpa [join0] using hj
    simp only [join0, List.getElem_ofFn]
    exact hjoin_aux o0 sh.sph0 shc.hsph0_M (shc.hsph0_DΓ (BandSphere.top I.n)).1 cut0 hcut0_eq ⟨j, hj'⟩
  have hjoin1_eq : join1 = List.ofFn fun k => d.join o1 k := by
    apply List.ext_getElem (by simp [join1])
    intro j hj _
    have hj' : j < I.nG o1 := by simpa [join1] using hj
    simp only [join1, List.getElem_ofFn]
    exact hjoin_aux o1 sh.sph1 shc.hsph1_M (shc.hsph1_DΓ (BandSphere.top I.n)).1 cut1 hcut1_eq ⟨j, hj'⟩
  -- Group 4: `enter0`, `enter1`.
  have henter_d : d.enter = bc.G.rays.enter := hdf.2.2.2.2.2.2.1.trans shc.henter
  have henter0_eq : enter0 = List.ofFn fun k => d.enter o0 k := by
    apply List.ext_getElem (by simp [enter0])
    intro j hj _
    have hj' : j < I.nG o0 := by simpa [enter0] using hj
    simp only [enter0, List.getElem_replicate, List.getElem_ofFn]
    exact ((congrFun (congrFun henter_d o0) ⟨j, hj'⟩).trans (bc.hG_enter o0 ⟨j, hj'⟩)).symm
  have henter1_eq : enter1 = List.ofFn fun k => d.enter o1 k := by
    apply List.ext_getElem (by simp [enter1])
    intro j hj _
    have hj' : j < I.nG o1 := by simpa [enter1] using hj
    simp only [enter1, List.getElem_replicate, List.getElem_ofFn]
    exact ((congrFun (congrFun henter_d o1) ⟨j, hj'⟩).trans (bc.hG_enter o1 ⟨j, hj'⟩)).symm
  -- Group 5: `sel`.
  have hsel_eq : sel = List.ofFn fun t => (d.sel ⟨0, by decide⟩ t).1 := by
    have h4n : 4 * I.n + 4 ≤ rc2.selAll.length := by have := cc.hn; wr_omega
    have hsel_d : d.sel = bc.G.sel := hdf.2.2.2.2.2.2.2.1.trans shc.hsel
    apply List.ext_getElem (by simp [sel, bandSelDet]; wr_omega)
    intro j hj _
    have hj' : j < I.n := by simp [sel, bandSelDet] at hj; wr_omega
    simp only [List.getElem_ofFn]
    have hg := bandSelDet_getElem h4n ⟨j, hj'⟩
    have hget : rc2.selAll[3 * I.n + 4 + j]'(by wr_omega) =
        rc2.selAll.getD (3 * I.n + 4 + j) 0 := (List.getD_eq_getElem _ _ (by wr_omega)).symm
    change (bandSelDet rc2.selAll I.n)[j]'_ = _
    rw [hg, hget, bc.hselAll ⟨3 * I.n + 4 + j, by have := cc.hn; wr_omega⟩]
    have hsel_t : d.sel ⟨0, by decide⟩ ⟨j, hj'⟩ = bc.sel ⟨3 * I.n + 4 + j, by have := cc.hn; wr_omega⟩ :=
      (congrFun (congrFun hsel_d ⟨0, by decide⟩) ⟨j, hj'⟩).trans (bc.hG_sel ⟨j, hj'⟩)
    exact (congrArg Fin.val hsel_t).symm
  -- Group 6: `lpSphereWords sph0`, `lpSphereWords sph1`.
  have hsph0_w : lpSphereWords sh.sph0 = (d.sph o0).words := by
    unfold lpSphereWords BandSphere.words
    rw [hdf.2.2.2.2.2.2.2.2.1]
    exact congrArg encParts (lpSphereParts_eq (shc.G'.sph o0) sh.sph0
      shc.hsph0_M shc.hsph0_fOpen shc.hsph0_fOut shc.hsph0_ports shc.hsph0_cells
      shc.hsph0_refs shc.hsph0_DΓ shc.hsph0_D_len shc.hsph0_Γ_len)
  have hsph1_w : lpSphereWords sh.sph1 = (d.sph o1).words := by
    unfold lpSphereWords BandSphere.words
    rw [hdf.2.2.2.2.2.2.2.2.1]
    exact congrArg encParts (lpSphereParts_eq (shc.G'.sph o1) sh.sph1
      shc.hsph1_M shc.hsph1_fOpen shc.hsph1_fOut shc.hsph1_ports shc.hsph1_cells
      shc.hsph1_refs shc.hsph1_DΓ shc.hsph1_D_len shc.hsph1_Γ_len)
  -- Assemble all 13 groups.
  have hhost_eq : sh.host.encode = d.host.encode := by
    rw [← shc.hhost]; rfl
  have hhole0_eq : sh.hole0 = (d.hole o0).1 := by
    rw [← shc.hhole0]; rfl
  have hhole1_eq : sh.hole1 = (d.hole o1).1 := by
    rw [← shc.hhole1]; rfl
  have hrev0_eq : sh.rev0.toNat = (d.rev o0).toNat := by
    rw [← shc.hrev0]; rfl
  have hrev1_eq : sh.rev1.toNat = (d.rev o1).toNat := by
    rw [← shc.hrev1]; rfl
  have hiV0_eq : sh.sph0.insideV = List.ofFn fun i => setMask G.n ((d.sph o0).insideV i) :=
    shc.hsph0_insideV
  have hiV1_eq : sh.sph1.insideV = List.ofFn fun i => setMask G.n ((d.sph o1).insideV i) :=
    shc.hsph1_insideV
  have hiE0_eq : sh.sph0.insideE = List.ofFn fun i => setMask G.m ((d.sph o0).insideE i) :=
    shc.hsph0_insideE
  have hiE1_eq : sh.sph1.insideE = List.ofFn fun i => setMask G.m ((d.sph o1).insideE i) :=
    shc.hsph1_insideE
  have hcV0_eq : sh.sph0.coreV = setMask G.n (d.sph o0).coreV := shc.hsph0_coreV
  have hcV1_eq : sh.sph1.coreV = setMask G.n (d.sph o1).coreV := shc.hsph1_coreV
  have hcE0_eq : sh.sph0.coreE = setMask G.m (d.sph o0).coreE := shc.hsph0_coreE
  have hcE1_eq : sh.sph1.coreE = setMask G.m (d.sph o1).coreE := shc.hsph1_coreE
  change partsDet = d.parts
  dsimp only [partsDet]
  unfold BandSphereData.parts
  rw [list_ofFn_two (fun o => List.ofFn fun k => d.cut o k),
    list_ofFn_two (fun o => List.ofFn fun k => d.join o k),
    list_ofFn_two (fun o => List.ofFn fun k => d.enter o k),
    list_ofFn_one (fun φ => List.ofFn fun t => (d.sel φ t).1),
    list_ofFn_two (fun o => (d.sph o).words),
    list_ofFn_two (fun o => List.ofFn fun i => setMask G.n ((d.sph o).insideV i)),
    list_ofFn_two (fun o => List.ofFn fun i => setMask G.m ((d.sph o).insideE i)),
    list_ofFn_two (fun o => setMask G.n (d.sph o).coreV),
    list_ofFn_two (fun o => setMask G.m (d.sph o).coreE),
    list_ofFn_two (fun o => (d.hole o).1),
    list_ofFn_two (fun o => (d.rev o).toNat)]
  simp only [List.flatten_cons, List.flatten_nil, List.append_nil]
  rw [hZ_eq, hg_eq, hVout_eq, hEout_eq, hcut0_eq, hcut1_eq, hjoin0_eq, hjoin1_eq,
    henter0_eq, henter1_eq, hsel_eq, hsph0_w, hsph1_w,
    hiV0_eq, hiV1_eq, hiE0_eq, hiE1_eq, hcV0_eq, hcV1_eq, hcE0_eq, hcE1_eq,
    hhost_eq, hhole0_eq, hhole1_eq, hrev0_eq, hrev1_eq]

/-! ## 3. Final Certification Theorem (`planarPictureDet_certifies`) -/

public section

/-- **Final deterministic certification theorem for planar Lemma 10.7 (`AA^R`, `lem:band-step`):**
given any valid input `I` satisfying `I.Pre lemma107PlanarD`, a Stage 1 restriction certificate `cc`
(constructed by `planarCropDet_cert I hpre`), and a strip output `st` meeting `PlanarStripPost`,
the deterministic pipeline `planarPictureWordsDet I st` produces a valid planar Lemma 10.7 drawing
(`IsPlanarPictureAnswer lemma107PlanarD I (planarPictureWordsDet I st)`). -/
theorem planarPictureDet_certifies (I : Lemma107PlanarInput) (hpre : I.Pre lemma107PlanarD)
    (cc : PlanarCropCert I) {rem : ℕ} {st : PlanarStripOut}
    (hst : PlanarStripPost (planarStripInput cc (planarCropDet I).Gd_crop (planarCropDet I).mCI0 rem) st) :
    IsPlanarPictureAnswer lemma107PlanarD I (planarPictureWordsDet I st) := by
  have ⟨_, _, hS_valid, _, _, hs, hc, hP, _⟩ := hpre
  obtain ⟨bc⟩ := planarRefBandDet_cert I hpre cc hst
  let cycc := planarCyclesDet_cert I cc bc
  obtain ⟨shc⟩ := planarSpheresHostDet_cert I cc bc cycc
  have hP_verts : ∀ a : Fin I.K, ∀ v ∈ (I.P a).verts, v < I.S.graph.n := fun a v hv =>
    (hP.1 a).1.1.2.2.2.1 v hv
  refine ⟨planarData_of_given I.T I.hR I.arcChoice I.hN I.P I.c I.r I.blk I.L I.Gd
    I.gpairs I.nG I.gap shc.G', ?_⟩
  rw [planarPictureWordsDet, planarPicturePartsDet_eq_at]
  exact congrArg encParts (planarPicturePartsDet_eq_aux I hS_valid.1 hP_verts cc
    (planarCropDet I) (planarRectDet I (planarCropDet I) st)
    (planarRefBandDet (planarCropDet I) (planarRectDet I (planarCropDet I) st))
    (planarSpheresHostDet I (planarRectDet I (planarCropDet I) st)
      (planarRefBandDet (planarCropDet I) (planarRectDet I (planarCropDet I) st))
      (planarCyclesDet I (planarCropDet I) (planarRectDet I (planarCropDet I) st)
        (planarRefBandDet (planarCropDet I) (planarRectDet I (planarCropDet I) st))))
    cc.hg_eq cc.hvMask_iff cc.heMask_iff
    (fun v hv => planarCropDet_vMask_bit I hv)
    (fun e he => planarCropDet_eMask_bit I he)
    (fun v hv => planarRectDet_zMask_bit I (planarCropDet I) st hv)
    (planarRectDet_selAll_len I (planarCropDet I) st)
    (planarSpheresHostDet_ports I _ _ _).1
    (planarSpheresHostDet_ports I _ _ _).2
    bc shc)

end

end MinorDecomp
