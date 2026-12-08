/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MinorDecomp.Nest.BandAlgoPlanarRunSpheresBandAt
public import MinorDecomp.Nest.BandAlgoPlanarRunSpheresFits
public import MinorDecomp.Nest.BandAlgoPlanarRunHost
import MinorDecomp.Wram.FastArithHook

/-!
# The Tables of Stage (e) as Values of the Planar Picture

Stage (e) works on the data `z : LpRunSphStIn`: the spheres `z.sph 0`, `z.sph 1`, the host peel
`z.host` and the band data `z.band`. The post of stage (e) speaks of the planar picture
`planarPictureDet z.I z.st`. This file shows that the two agree.

* The host part of the picture is the host peel (`lpRunPic_sh`), and its two spheres are the two
  sphere peels (`lpRunHost_sph0`, `lpRunHost_sph1`).
* The band outputs of the picture are those of `z.band` (`lpRunPic_cut0`, …).
* The descriptor words of stage (e) are `lpRunSpheresDesc` at the pointers
  `lpRunSpheresPtrsOf` (`lpRunSpheresDesc_eq`).
-/

namespace MinorDecomp

open WordRAM WordRAM.Sep WordRAM.Std MinorDecomp.Nest MinorDecomp.Wall MinorDecomp.Wram

@[expose] public section

/-- The pointers of the tables of stage (e): the descriptor at `hp`, the two spheres with slots
from `b0` and `b1`, the host words at `bh + 29 S`, and the band outputs in the block at `q`. -/
noncomputable def lpRunSpheresPtrsOf (z : LpRunSphStIn) (hp b0 b1 bh q : ℕ) :
    LpRunSpheresPtrs :=
  let n := z.I.S.graph.n
  let m := z.I.S.graph.m
  let g0 := z.I.nG ⟨0, by decide⟩
  let g1 := z.I.nG ⟨1, by decide⟩
  let c0 := q + 2 + 5 * m + 8 * n
  ⟨hp, (z.sph 0).ptrsAt b0, (z.sph 1).ptrsAt b1, bh + 29 * z.S, q + 2 + 4 * m + n,
    q + 2 + 4 * m + 2 * n, c0, c0 + 2 * g0, c0 + g0, c0 + 2 * g0 + g1,
    c0 + 2 * g0 + 2 * g1 + z.I.n, c0 + 3 * g0 + 2 * g1 + z.I.n, c0 + 2 * g0 + 2 * g1⟩

end

/-- The host part of the planar picture is the host peel of stage (e). -/
public theorem lpRunPic_sh (z : LpRunSphStIn) : (planarPictureDet z.I z.st).sh = z.host.sh := by
  simp only [planarPictureDet, LpRunHostIn.sh]

/-- The first sphere of the host peel is the peel of the sphere of opening `0`. -/
public theorem lpRunHostZ_sph0 (z : LpRunSphStIn) : z.host.sh.sph0 = (z.sph 0).pl.sp := by
  rw [LpRunSphStIn.sph, ite_eq_left rfl]
  exact lpRunHost_sph0 z.I z.rc2 z.rb z.cyc

/-- The second sphere of the host peel is the peel of the sphere of opening `1`. -/
public theorem lpRunHostZ_sph1 (z : LpRunSphStIn) : z.host.sh.sph1 = (z.sph 1).pl.sp := by
  rw [LpRunSphStIn.sph, ite_eq_right one_ne_zero]
  exact lpRunHost_sph1 z.I z.rc2 z.rb z.cyc

/-- The first sphere of the planar picture is the peel of the sphere of opening `0`. -/
public theorem lpRunPic_sph0 (z : LpRunSphStIn) :
    (planarPictureDet z.I z.st).sh.sph0 = (z.sph 0).pl.sp := by
  rw [lpRunPic_sh, lpRunHostZ_sph0]

/-- The second sphere of the planar picture is the peel of the sphere of opening `1`. -/
public theorem lpRunPic_sph1 (z : LpRunSphStIn) :
    (planarPictureDet z.I z.st).sh.sph1 = (z.sph 1).pl.sp := by
  rw [lpRunPic_sh, lpRunHostZ_sph1]

/-- The band data of the spec of stage (e) is the band data of `z`. -/
public theorem lpRunBandData_eq (z : LpRunSphStIn) : lpRunBandData z.I z.st = z.band := by
  unfold lpRunBandData
  simp only [lpRunPic_sph0, lpRunPic_sph1]

/-- Gap radial path `i` of opening `0` in the words of the input. -/
public theorem lpRunIn_gap0 (I : Lemma107PlanarInput) (i : ℕ) (h : i < I.nG ⟨0, by decide⟩) :
    (I.parts.getD (5 + 0) []).getD i 0 = (I.gap ⟨0, by decide⟩ ⟨i, h⟩).1 := by
  simp [Lemma107PlanarInput.parts, BandKind.openings]
  split
  · rfl
  · exact absurd h ‹_›

/-- Gap radial path `i` of opening `1` in the words of the input. -/
public theorem lpRunIn_gap1 (I : Lemma107PlanarInput) (i : ℕ) (h : i < I.nG ⟨1, by decide⟩) :
    (I.parts.getD (5 + 1) []).getD i 0 = (I.gap ⟨1, by decide⟩ ⟨i, h⟩).1 := by
  simp [Lemma107PlanarInput.parts, BandKind.openings]
  split
  · rfl
  · exact absurd h ‹_›

/-- The vertices of the top cycle, as the top list of the vertex lists of the cycles. -/
public theorem lpRunD_top (D : List Cycle) (t : ℕ) :
    (D.getD t ⟨[], []⟩).verts = (D.map Cycle.verts).getD t [] := by
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_map]
  cases D[t]? <;> rfl

/-- The out mask of the vertices of the picture. -/
public theorem lpRunPic_vout (z : LpRunSphStIn) :
    (planarPictureDet z.I z.st).voutMask = bandVoutMaskDet z.band.n z.band.vMask z.band.zMask
      z.band.rectVMask (markListMask z.band.n (z.band.ports0 ++ z.band.ports1)) := by
  have h : (planarPictureDet z.I z.st).voutMask = bandVoutMaskDet z.I.S.graph.n
      (planarCropDet z.I).vMask_g z.rc2.zMask z.rc2.rectVMask (markListMask z.I.S.graph.n
        ((planarPictureDet z.I z.st).sh.sph0.ports ++ (planarPictureDet z.I z.st).sh.sph1.ports)) :=
    by simp only [planarPictureDet]
  rw [h, lpRunPic_sph0, lpRunPic_sph1]

/-- The cuts of opening `0` in the picture. -/
public theorem lpRunPic_cut0 (z : LpRunSphStIn) :
    (planarPictureDet z.I z.st).cut0 = (List.range z.band.cuts0.nG).map z.band.cuts0.cutAt := by
  have hn : z.band.cuts0.nG = z.I.nG ⟨0, by decide⟩ := (lpRunIn_parts_nG z.I).1
  have h1 : (planarPictureDet z.I z.st).cut0 = List.ofFn fun k : Fin (z.I.nG ⟨0, by decide⟩) =>
      bandCutDet (z.I.P (z.I.gap ⟨0, by decide⟩ k))
        (markListMask z.I.S.graph.n (planarPictureDet z.I z.st).sh.sph0.ports) := by
    simp only [planarPictureDet]
  rw [h1, lpRunPic_sph0]
  apply List.ext_getElem
  · simp [hn]
  · intro i h2 h3
    simp only [List.getElem_ofFn, List.getElem_map, List.getElem_range]
    simp only [LpRunCutsIn.cutAt, LpRunCutsIn.step, LpRunCutIn.cut, LpRunCutIn.ray,
      LpRunCutIn.gIdx]
    rw [lpRunIn_gap0 z.I i (by simpa using h2)]
    simp only [lpRunRay, Fin.is_lt, ↓reduceDIte, Fin.eta]

/-- The cuts of opening `1` in the picture. -/
public theorem lpRunPic_cut1 (z : LpRunSphStIn) :
    (planarPictureDet z.I z.st).cut1 = (List.range z.band.cuts1.nG).map z.band.cuts1.cutAt := by
  have hn : z.band.cuts1.nG = z.I.nG ⟨1, by decide⟩ := (lpRunIn_parts_nG z.I).2
  have h1 : (planarPictureDet z.I z.st).cut1 = List.ofFn fun k : Fin (z.I.nG ⟨1, by decide⟩) =>
      bandCutDet (z.I.P (z.I.gap ⟨1, by decide⟩ k))
        (markListMask z.I.S.graph.n (planarPictureDet z.I z.st).sh.sph1.ports) := by
    simp only [planarPictureDet]
  rw [h1, lpRunPic_sph1]
  apply List.ext_getElem
  · simp [hn]
  · intro i h2 h3
    simp only [List.getElem_ofFn, List.getElem_map, List.getElem_range]
    simp only [LpRunCutsIn.cutAt, LpRunCutsIn.step, LpRunCutIn.cut, LpRunCutIn.ray,
      LpRunCutIn.gIdx]
    rw [lpRunIn_gap1 z.I i (by simpa using h2)]
    simp only [lpRunRay, Fin.is_lt, ↓reduceDIte, Fin.eta]

/-- The joins of opening `0` in the picture. -/
public theorem lpRunPic_join0 (z : LpRunSphStIn) :
    (planarPictureDet z.I z.st).join0 =
      (List.range z.band.cuts0.nG).map z.band.cuts0.joinAt := by
  have hn : z.band.cuts0.nG = z.I.nG ⟨0, by decide⟩ := (lpRunIn_parts_nG z.I).1
  have hD : (z.sph 0).pl.sp.D = z.cyc.D1 := by
    rw [LpRunSphStIn.sph, ite_eq_left rfl]
    exact lpRunSph_D_eq ..
  have h1 : (planarPictureDet z.I z.st).join0 = List.ofFn fun k : Fin (z.I.nG ⟨0, by decide⟩) =>
      bandJoinDet (z.I.P (z.I.gap ⟨0, by decide⟩ k))
        ((planarPictureDet z.I z.st).cut0.getD k.1 0)
        (markListMask z.I.S.graph.n
          ((planarPictureDet z.I z.st).sh.sph0.D.getD (3 * z.I.n + 1) ⟨[], []⟩).verts)
        (markListMask z.I.S.graph.n (lcNodeList (planarPictureDet z.I z.st).sh.sph0.M)) := by
    simp only [planarPictureDet]
  rw [h1, lpRunPic_cut0, lpRunPic_sph0, hD, lpRunD_top]
  apply List.ext_getElem
  · simp [hn]
  · intro i h2 h3
    have hi : i < z.band.cuts0.nG := by simpa [hn] using h2
    have hc : ((List.range z.band.cuts0.nG).map z.band.cuts0.cutAt).getD i 0 =
        z.band.cuts0.cutAt i := by
      rw [List.getD_eq_getElem _ _ (by simpa using hi), List.getElem_map, List.getElem_range]
    simp only [List.getElem_ofFn, List.getElem_map, List.getElem_range]
    rw [hc]
    simp only [LpRunCutsIn.cutAt, LpRunCutsIn.joinAt, LpRunCutsIn.step, LpRunCutIn.cut,
      LpRunCutIn.join, LpRunCutIn.ray, LpRunCutIn.gIdx]
    rw [lpRunIn_gap0 z.I i (by simpa using h2)]
    simp only [lpRunRay, Fin.is_lt, ↓reduceDIte, Fin.eta]

/-- The joins of opening `1` in the picture. -/
public theorem lpRunPic_join1 (z : LpRunSphStIn) :
    (planarPictureDet z.I z.st).join1 =
      (List.range z.band.cuts1.nG).map z.band.cuts1.joinAt := by
  have hn : z.band.cuts1.nG = z.I.nG ⟨1, by decide⟩ := (lpRunIn_parts_nG z.I).2
  have hD : (z.sph 1).pl.sp.D = z.cyc.D2 := by
    rw [LpRunSphStIn.sph, ite_eq_right one_ne_zero]
    exact lpRunSph_D_eq ..
  have h1 : (planarPictureDet z.I z.st).join1 = List.ofFn fun k : Fin (z.I.nG ⟨1, by decide⟩) =>
      bandJoinDet (z.I.P (z.I.gap ⟨1, by decide⟩ k))
        ((planarPictureDet z.I z.st).cut1.getD k.1 0)
        (markListMask z.I.S.graph.n
          ((planarPictureDet z.I z.st).sh.sph1.D.getD (3 * z.I.n + 1) ⟨[], []⟩).verts)
        (markListMask z.I.S.graph.n (lcNodeList (planarPictureDet z.I z.st).sh.sph1.M)) := by
    simp only [planarPictureDet]
  rw [h1, lpRunPic_cut1, lpRunPic_sph1, hD, lpRunD_top]
  apply List.ext_getElem
  · simp [hn]
  · intro i h2 h3
    have hi : i < z.band.cuts1.nG := by simpa [hn] using h2
    have hc : ((List.range z.band.cuts1.nG).map z.band.cuts1.cutAt).getD i 0 =
        z.band.cuts1.cutAt i := by
      rw [List.getD_eq_getElem _ _ (by simpa using hi), List.getElem_map, List.getElem_range]
    simp only [List.getElem_ofFn, List.getElem_map, List.getElem_range]
    rw [hc]
    simp only [LpRunCutsIn.cutAt, LpRunCutsIn.joinAt, LpRunCutsIn.step, LpRunCutIn.cut,
      LpRunCutIn.join, LpRunCutIn.ray, LpRunCutIn.gIdx]
    rw [lpRunIn_gap1 z.I i (by simpa using h2)]
    simp only [lpRunRay, Fin.is_lt, ↓reduceDIte, Fin.eta]

/-- The tables of stage (e) at the pointers `lpRunSpheresPtrsOf`, as the tables that the parts of
stage (e) write. -/
public theorem lpRunSpheresTabs_eq (z : LpRunSphStIn) (hp b0 b1 bh q : ℕ) (ch0 ch1 : List ℕ) :
    lpRunSpheresTabs z.I z.st (lpRunSpheresPtrsOf z hp b0 b1 bh q) ch0 ch1 =
      Assn.list hp (lpRunSpheresDesc z.I z.st (lpRunSpheresPtrsOf z hp b0 b1 bh q)) *
      lpRunSphTabs (z.sph 0).pl.sp ((z.sph 0).ptrsAt b0) ch0 *
      lpRunSphTabs (z.sph 1).pl.sp ((z.sph 1).ptrsAt b1) ch1 *
      Assn.list (bh + 29 * z.S) z.host.sh.host.encode * lpRunBandOuts z q := by
  have he0 : (planarPictureDet z.I z.st).enter0 = List.replicate (z.I.nG ⟨0, by decide⟩) 0 :=
    rfl
  have he1 : (planarPictureDet z.I z.st).enter1 = List.replicate (z.I.nG ⟨1, by decide⟩) 0 :=
    rfl
  have hs : (planarPictureDet z.I z.st).sel = bandSelDet z.band.selAll z.band.I.n := rfl
  have heo : (planarPictureDet z.I z.st).eoutMask =
      bandEoutMaskDet z.band.I.S.graph z.band.eMask z.band.zMask z.band.rectEMask := rfl
  unfold lpRunSpheresTabs lpRunBandOuts
  simp only [lpRunPic_vout, lpRunPic_cut0, lpRunPic_cut1, lpRunPic_join0, lpRunPic_join1, he0,
    he1, hs, heo, lpRunPic_sh, lpRunHostZ_sph0, lpRunHostZ_sph1, lpRunSpheresPtrsOf, Assn.free,
    mul_assoc]

/-- The descriptor words of stage (e) are its descriptor at the pointers `lpRunSpheresPtrsOf`. -/
public theorem lpRunSpheresDesc_eq (z : LpRunSphStIn) (hp b0 b1 bh q : ℕ)
    (hr0 : z.host.sh.rev0 = false) (hr1 : z.host.sh.rev1 = false) :
    lpRunSpheresDescWords z b0 b1 bh q z.host.sh.host.encode.length z.host.sh.hole0
        z.host.sh.hole1 = lpRunSpheresDesc z.I z.st (lpRunSpheresPtrsOf z hp b0 b1 bh q) := by
  unfold lpRunSpheresDescWords lpRunSpheresDesc lpRunSphTailWords lpRunBandCut0
  simp only [lpRunSpheresPtrsOf, lpRunPic_sh, lpRunHostZ_sph0, lpRunHostZ_sph1, hr0, hr1,
    Bool.toNat_false, List.append_assoc]

/-- A sum over some of the indices is at most the sum over all of them. -/
theorem lpRunSum_filter_le (l : List ℕ) (p : ℕ → Bool) (f : ℕ → ℕ) :
    ((l.filter p).map f).sum ≤ (l.map f).sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.filter_cons]
    split <;> simp only [List.map_cons, List.sum_cons] <;> wr_omega

/-- The cells that the host keeps, with new faces, encode in at most the words of all the cells. -/
theorem lpRunOutCells_enc_le (cells : List Cell) (p : ℕ → Bool) (fc : ℕ → ℕ) :
    ((((List.range cells.length).filter p).map fun k =>
      Cell.mk (cells.getD k emptyCell).ports (cells.getD k emptyCell).verts
        (cells.getD k emptyCell).edges (fc k)).flatMap Cell.encode).length ≤
      (cells.flatMap Cell.encode).length := by
  have hall : (List.range cells.length).map (fun k => (cells.getD k emptyCell).encode.length) =
      cells.map fun c => c.encode.length := by
    apply List.ext_getElem
    · simp
    · intro i h1 h2
      simp only [List.getElem_map, List.getElem_range]
      rw [List.getD_eq_getElem _ _ (by simpa using h1)]
  rw [List.length_flatMap, List.length_flatMap, List.map_map, ← hall]
  refine le_of_eq_of_le ?_ (lpRunSum_filter_le _ p _)
  congr 1
  apply List.map_congr_left
  intro k _
  simp only [Function.comp_apply, glueCell_encode_length]

/-- The words of the host rendition fit in five slots. -/
public theorem lpRunHost_enc_le (x : LpRunHostIn) (hok : x.Ok) :
    x.sh.host.encode.length ≤ 5 * x.S := by
  have hSH := hok.hSH
  have hmC := hok.hmC
  have hE := glueNodeMap_encode_length x.sh.host.map
  have hL : x.sh.host.encode.length = x.sh.host.map.encode.length + 3 +
      (x.sh.host.cells.flatMap Cell.encode).length := by
    simp only [Rendition.encode, List.length_append, List.length_cons, List.length_nil]
    wr_omega
  have hC : (x.sh.host.cells.flatMap Cell.encode).length ≤ x.S := by
    simp only [LpRunHostIn.sh, lpRunHost_sph0, lpRunHost_sph1] at hmC ⊢
    unfold planarSpheresHostDet
    split_ifs with h1
    · dsimp only
      split_ifs with h2
      · dsimp only
        rw [List.flatMap_append, List.length_append]
        refine le_trans (Nat.add_le_add_right (lpRunOutCells_enc_le _ _ _) _) ?_
        simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, List.length_append,
          glueCell_encode_length, List.length_nil]
        wr_omega
      · simp
    · simp
  wr_omega

/-- The pointers of stage (e) fit in a word. -/
public theorem lpRunSpheresPtrsOf_fits {w : ℕ} (z : LpRunSphStIn) (hp b0 b1 bh q : ℕ)
    (hok0 : (z.sph 0).Ok) (hok1 : (z.sph 1).Ok) (hokh : z.host.Ok) (hd : hp + 67 < 2 ^ w)
    (hb0 : b0 + lpRunSphSpace z.S z.I.n z.I.S.graph.n z.I.S.graph.m < 2 ^ w)
    (hb1 : b1 + lpRunSphSpace z.S z.I.n z.I.S.graph.n z.I.S.graph.m < 2 ^ w)
    (hbh : bh + 34 * z.S < 2 ^ w)
    (hq : q + lpRunBandSpace z.I.S.graph.n z.I.S.graph.m z.I.n (z.I.nG ⟨0, by decide⟩)
      (z.I.nG ⟨1, by decide⟩) < 2 ^ w) :
    (lpRunSpheresPtrsOf z hp b0 b1 bh q).Fits z.I z.st w := by
  obtain ⟨hn0, hgn0, hgm0, hS0⟩ := z.sph_dims 0
  obtain ⟨hn1, hgn1, hgm1, hS1⟩ := z.sph_dims 1
  have f0 := lpRunSph_fits (z.sph 0) hok0 b0 (by rw [hS0, hn0, hgn0, hgm0]; exact hb0)
  have f1 := lpRunSph_fits (z.sph 1) hok1 b1 (by rw [hS1, hn1, hgn1, hgm1]; exact hb1)
  have he : z.host.sh.host.encode.length ≤ 5 * z.S := lpRunHost_enc_le z.host hokh
  have hg0 : z.band.cuts0.nG = z.I.nG ⟨0, by decide⟩ := (lpRunIn_parts_nG z.I).1
  have hg1 : z.band.cuts1.nG = z.I.nG ⟨1, by decide⟩ := (lpRunIn_parts_nG z.I).2
  have hc0 : (planarPictureDet z.I z.st).cut0.length = z.I.nG ⟨0, by decide⟩ := by
    rw [lpRunPic_cut0, List.length_map, List.length_range, hg0]
  have hc1 : (planarPictureDet z.I z.st).cut1.length = z.I.nG ⟨1, by decide⟩ := by
    rw [lpRunPic_cut1, List.length_map, List.length_range, hg1]
  have hj0 : (planarPictureDet z.I z.st).join0.length = z.I.nG ⟨0, by decide⟩ := by
    rw [lpRunPic_join0, List.length_map, List.length_range, hg0]
  have hj1 : (planarPictureDet z.I z.st).join1.length = z.I.nG ⟨1, by decide⟩ := by
    rw [lpRunPic_join1, List.length_map, List.length_range, hg1]
  have he0 : (planarPictureDet z.I z.st).enter0.length = z.I.nG ⟨0, by decide⟩ := by
    rw [show (planarPictureDet z.I z.st).enter0 = List.replicate (z.I.nG ⟨0, by decide⟩) 0 from
      rfl, List.length_replicate]
  have he1 : (planarPictureDet z.I z.st).enter1.length = z.I.nG ⟨1, by decide⟩ := by
    rw [show (planarPictureDet z.I z.st).enter1 = List.replicate (z.I.nG ⟨1, by decide⟩) 0 from
      rfl, List.length_replicate]
  have hs : (planarPictureDet z.I z.st).sel.length ≤ z.I.n := by
    rw [show (planarPictureDet z.I z.st).sel = bandSelDet z.rc2.selAll z.I.n from rfl,
      bandSelDet]
    exact List.length_take_le _ _
  unfold LpRunSpheresPtrs.Fits
  simp only [lpRunSpheresPtrsOf, lpRunPic_sh, lpRunHostZ_sph0, lpRunHostZ_sph1]
  unfold lpRunBandSpace at hq
  refine ⟨hd, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact f0
  · exact f1
  all_goals wr_omega

end MinorDecomp
