module

public import MinorDecomp.Nest.Lemma107PlanarGivenRef
public import MinorDecomp.Nest.Lemma107PlanarGivenCycles
public import MinorDecomp.Nest.Lemma107PlanarTop
public import MinorDecomp.Nest.BandAlgoPasteSkelMath
import all MinorDecomp.Nest.Lemma107PlanarTop
import MinorDecomp.Wram.FastArithHook

/-!
# Explicit Planar Band Step with Deterministic Skeleton (`Lemma107PlanarGivenStep`)

Packages `planarBandSkelDet` (`Nest/BandAlgoPasteSkelMath.lean`) into a `PlanarBandSkeletonSpec`
and provides `runPlanarBandStep_of_choices_detSkel`: the variant of
`runPlanarBandStep_of_choices` (`Nest/Lemma107PlanarTop.lean`) that uses `planarBandSkelDet` and
`refineAndPastePlanarBandMixed_explicit` (`Nest/Lemma107PlanarGivenRef.lean`), exposing
`PlanarBandRefExplicit` together with path containment in `out.D1` and `out.D2`.
-/

namespace MinorDecomp

public section

/-- Package `planarBandSkelDet` and `planarBandSkelDet_spec` into a `PlanarBandSkeletonSpec` with
base face flags `b₁.1 = 0`, `b₂.1 = 2`, `f_op1.1 = 16`, `f_op2.1 = 20`. -/
theorem planarBandSkeletonSpec_of_det (c0 c1 c2 c3 : ℕ) (inX inG1 inY inG2 inR inL : List ℕ)
    (hnd : ([c0, c1, c2, c3] ++ inX ++ inG1 ++ inY ++ inG2 ++ inR ++ inL).Nodup) :
    ∃ skel : PlanarBandSkeletonSpec c0 c1 c2 c3 inX inG1 inY inG2 inR inL,
      skel.B = planarBandSkelDet c0 c1 c2 c3 inX inG1 inY inG2 inR inL ∧
      skel.b₁.1 = 0 ∧ skel.b₂.1 = 2 ∧ skel.f_op1.1 = 16 ∧ skel.f_op2.1 = 20 := by
  obtain ⟨f_outer, f_rect, f_open₁, f_open₂, hf0, hf2, hf16, hf20, hval, hchi, hori, hnode,
    hSo, hSr, hS1, hS2, hne_or, hne_o1, hne_o2, hne_r1, hne_r2, hne_12, hdisj12,
    hlo, hlr, hl1, hl2, hcov⟩ :=
    planarBandSkelDet_spec c0 c1 c2 c3 inX inG1 inY inG2 inR inL hnd
  exact ⟨{
    B := planarBandSkelDet c0 c1 c2 c3 inX inG1 inY inG2 inR inL
    b₁ := f_outer, b₂ := f_rect, f_op1 := f_open₁, f_op2 := f_open₂
    hB_val := hval, hB_chi := hchi, hB_ori := hori, hB_node := hnode
    hSb₁ := hSo, hSb₂ := hSr, hSop1 := hS1, hSop2 := hS2
    hb12 := hne_or, hb1_op1 := hne_o1, hb1_op2 := hne_o2
    hb2_op1 := hne_r1, hb2_op2 := hne_r2, hop12 := hne_12
    hB_disj12 := hdisj12, hlb1 := hlo, hlb2 := hlr, hlop1 := hl1, hlop2 := hl2
    hB_cover := hcov }, rfl, hf0, hf2, hf16, hf20⟩

/-- Parametric planar band step using the deterministic skeleton `planarBandSkelDet` and
`refineAndPastePlanarBandMixed_explicit`, exposing `PlanarBandRefExplicit` on `out.rbm.rb` as well
as `out.bx`, `out.by_`, and pushed-path inclusion in `out.D1` and `out.D2`. -/
theorem runPlanarBandStep_of_choices_detSkel {S : Society} {R : Rendition} (T : TracedMap S R)
    (hS : S.IsValid) (hR : R.IsRendition S) (hCyl : R.IsCylindrical)
    (arcChoice : Fin R.cells.length → Bool)
    {s p n c : ℕ} (hn : 10 ≤ n) (hs : 0 < s)
    {C : Fin s → Cycle} (hN : T.IsNest hR C)
    (hc_room : c + wallBandStepD p * n < s)
    {mP g1 g2 : ℕ}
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
      let all : List Path := List.ofFn radX₀ ++ List.ofFn radG1 ++ (List.ofFn radY₀).reverse ++ List.ofFn radG2
      ∀ a b : Fin all.length, a ≠ b → Disjoint {v | v ∈ all[a].verts} {v | v ∈ all[b].verts})
    (hAll_cyc :
      let all : List Path := List.ofFn radX₀ ++ List.ofFn radG1 ++ (List.ofFn radY₀).reverse ++ List.ofFn radG2
      CyclicSublist (all.map Path.first) S.sites)
    {kR : ℕ} (L_crop : List Path) (R_crop : Fin kR → Path)
    (hL_path : ∀ q ∈ L_crop, q.IsPathIn S.graph {v | v < S.graph.n} {e | e < S.graph.m})
    (hR_orth : ∀ r : Fin kR, T.IsOrthogonal arcChoice hs
      (fun m => T.fullTrace hR (hN.grounded m) (hN.avoids_center m)) C (R_crop r))
    (hP_in_crop : ∀ i : Fin mP, P_paths i ∈ L_crop ∧
      ∃ a b : Fin kR, a ≠ b ∧ R_crop a = radX₀ i ∧ R_crop b = radY₀ i ∧
        (P_paths i).first = (radX₀ i).first ∧ (P_paths i).last = (radY₀ i).first)
    (hP_disj : ∀ i j : Fin mP, i ≠ j → Disjoint {v | v ∈ (P_paths i).verts} {v | v ∈ (P_paths j).verts})
    (guards : List Path)
    (hguards_miss_P : ∀ q ∈ guards, ∀ i : Fin mP, Disjoint {v | v ∈ q.verts} {v | v ∈ (P_paths i).verts})
    (hguards_in_L : ∀ q ∈ guards, q ∈ L_crop)
    (ext : PlanarStripExtract T hR arcChoice hn hs hN hc_room P_paths radX₀ radY₀ radG1 radG2 R_crop guards)
    (hM_out_node_iff : ∀ v ∈ (T.outerSubgraph arcChoice ext.rc.Γ_g).verts, ext.rc.M_out.IsNode v ↔ R.map.IsNode v)
    (hrings : RingCropOuterRings T hR arcChoice hN ⟨c + Wall.lemma106L p + 1, bandStep_g_lt hn hc_room⟩ ext.rc)
    (rect : RetainedRectData ext.rc.S_g ext.Z_g (8 * n) (bandStep_8n_ge4 hn) ext.st)
    (ms_out_sfs : MultiCellStepSfs { toNodeMap := ext.rc.M_out, real := fun _ => false } ext.rc.outerCells)
    (ms_r : MultiCellStep { toNodeMap := rectMapLift ext.rc rect, real := fun _ => false } (liftRectCells ext.rc rect)) :
    ∃ (out : PlanarBandStepOutput T hR arcChoice hn hs hN hc_room P_paths radX₀ radY₀ radG1 radG2 guards),
      Nonempty (PlanarBandStepExtra T hR arcChoice hn hs hN hc_room P_paths radX₀ radY₀ radG1 radG2 R_crop guards out) ∧
      out.rc = ext.rc ∧ out.Z_g = ext.Z_g ∧ out.sel = ext.sel ∧
      HEq out.st ext.st ∧ HEq out.rect rect ∧
      (∀ k, out.bx k = ext.bX0 (ext.sel k)) ∧
      (∀ k, out.by_ k = ext.bY0 (ext.sel k)) ∧
      (∀ i : Fin (3 * n + 2),
        ∀ v ∈ (ext.rc.emb.pushPath (ext.st.rails ⟨8 * n - 3 - i.1, by wr_omega⟩)).verts, v ∈ (out.D1 i).verts) ∧
      (∀ i : Fin (3 * n + 2),
        ∀ v ∈ (ext.rc.emb.pushPath (ext.st.rails ⟨2 + i.1, by wr_omega⟩)).verts, v ∈ (out.D2 i).verts) ∧
      (∀ i : Fin (3 * n + 2),
        let kR : Fin (8 * n) := ⟨8 * n - 3 - i.1, by wr_omega⟩
        let kL : Fin (8 * n) := ⟨2 + i.1, by wr_omega⟩
        let Ci := C ⟨(c + Wall.lemma106L p + 1) + 1 + i.1, planarMergeRingLt i.2 (bandStep_g_room hn hc_room)⟩
        let ciMask := markListMask S.graph.n Ci.verts
        let axR := lastIdxInMask ciMask (radX₀ (ext.sel kR)).verts
        let ayR := lastIdxInMask ciMask (radY₀ (ext.sel kR)).verts
        let axL := lastIdxInMask ciMask (radX₀ (ext.sel kL)).verts
        let ayL := lastIdxInMask ciMask (radY₀ (ext.sel kL)).verts
        let uXR := (radX₀ (ext.sel kR)).verts.getD axR 0; let uYR := (radY₀ (ext.sel kR)).verts.getD ayR 0
        let uXL := (radX₀ (ext.sel kL)).verts.getD axL 0; let uYL := (radY₀ (ext.sel kL)).verts.getD ayL 0
        out.D1 i = spliceCycleDet
          [lcCycleArcAvoiding Ci uXR uYR [uXL, uYL],
            (lcMidPath (radX₀ (ext.sel kR)) axR (ext.bX0 (ext.sel kR))
              (ext.rc.emb.pushPath (ext.st.rails kR)) (radY₀ (ext.sel kR)) ayR (ext.bY0 (ext.sel kR))).reverse] ∧
        out.D2 i = spliceCycleDet
          [lcCycleArcAvoiding Ci uYL uXL [uXR, uYR],
            lcMidPath (radX₀ (ext.sel kL)) axL (ext.bX0 (ext.sel kL))
              (ext.rc.emb.pushPath (ext.st.rails kL)) (radY₀ (ext.sel kL)) ayL (ext.bY0 (ext.sel kL))] ∧
        (∀ w : Fin g1 → ℕ,
          (∀ j, w j ∈ ((radG1 j).subpath 0 (out.fg1 j)).verts ∧ w j ∈ (out.D1 i).verts) →
          (List.ofFn w).Sublist (out.D1 i).verts) ∧
        (∀ w : Fin g2 → ℕ,
          (∀ j, w j ∈ ((radG2 j).subpath 0 (out.fg2 j)).verts ∧ w j ∈ (out.D2 i).verts) →
          (List.ofFn w).Sublist (out.D2 i).verts)) ∧
      ∃ skel : PlanarBandSkeletonSpec (ext.rc.emb.vEmb rect.x1) (ext.rc.emb.vEmb rect.xR)
          (ext.rc.emb.vEmb rect.yR) (ext.rc.emb.vEmb rect.y1)
          (rect.inX.map ext.rc.emb.vEmb) out.inG1 (rect.inY.map ext.rc.emb.vEmb) out.inG2
          (rect.inR.map ext.rc.emb.vEmb) (rect.inL.map ext.rc.emb.vEmb),
        skel.B = planarBandSkelDet (ext.rc.emb.vEmb rect.x1) (ext.rc.emb.vEmb rect.xR)
          (ext.rc.emb.vEmb rect.yR) (ext.rc.emb.vEmb rect.y1)
          (rect.inX.map ext.rc.emb.vEmb) out.inG1 (rect.inY.map ext.rc.emb.vEmb) out.inG2
          (rect.inR.map ext.rc.emb.vEmb) (rect.inL.map ext.rc.emb.vEmb) ∧
        skel.b₁.1 = 0 ∧ skel.b₂.1 = 2 ∧ skel.f_op1.1 = 16 ∧ skel.f_op2.1 = 20 ∧
        ∃ rb' : RefinedPlanarBand T hR arcChoice hN ⟨c + Wall.lemma106L p + 1, bandStep_g_lt hn hc_room⟩
          ext.rc (bandStep_8n_ge4 hn) rect out.inG1 out.inG2,
          HEq out.rbm.rb rb' ∧
          Nonempty (PlanarBandRefExplicit T hR arcChoice hN ⟨c + Wall.lemma106L p + 1, bandStep_g_lt hn hc_room⟩
            ext.rc (bandStep_8n_ge4 hn) rect out.inG1 out.inG2 out.shift ms_out_sfs ms_r skel rb') := by
  classical
  let g : Fin s := ⟨c + Wall.lemma106L p + 1, bandStep_g_lt hn hc_room⟩
  obtain ⟨prep, hprep_rect⟩ := planarBand_rectPrep_of T hR hCyl arcChoice hn hs hN hc_room P_paths radX₀ radY₀
    radG1 radG2 hRadX₀_orth hRadY₀_orth hAll_disj L_crop R_crop hL_path hR_orth hP_in_crop hP_disj
    guards hguards_miss_P hguards_in_L ext rect
  subst hprep_rect
  let rc := ext.rc
  let sel := ext.sel
  let st := ext.st
  let rect := prep.rect
  let radX : Fin (8 * n) → Path := fun k => radX₀ (sel k)
  let radY : Fin (8 * n) → Path := fun k => radY₀ (sel k)
  let bx : Fin (8 * n) → ℕ := fun k => ext.bX0 (sel k)
  let by_ : Fin (8 * n) → ℕ := fun k => ext.bY0 (sel k)
  have hbx : ∀ k, bx k + 1 < (radX k).verts.length := fun k => ext.hbX0 (sel k)
  have hby : ∀ k, by_ k + 1 < (radY k).verts.length := fun k => ext.hbY0 (sel k)
  -- Nodup of skeleton labels, then build `skel` via `planarBandSkelDet_spec`:
  let c0 := rc.emb.vEmb rect.x1; let c1 := rc.emb.vEmb rect.xR
  let c2 := rc.emb.vEmb rect.yR; let c3 := rc.emb.vEmb rect.y1
  let inX := rect.inX.map rc.emb.vEmb; let inY := rect.inY.map rc.emb.vEmb
  let inR := rect.inR.map rc.emb.vEmb; let inL := rect.inL.map rc.emb.vEmb
  obtain ⟨_, _, _, _, _, _, hbdry_nd, hRL_miss, _, _, _, _, _, _, _, _⟩ := rectMapLift_props rc rect
  have hΩ_rot_nd : ([c0] ++ inX ++ [c1] ++ prep.inG1 ++ [c2] ++ inY ++ [c3] ++ prep.inG2).Nodup :=
    prep.hrot ▸ List.nodup_rotate.mpr rc.hΩ_nd
  have hmem_Ω_iff : ∀ v, v ∈ rc.Ω_g ↔ v ∈ [c0] ++ inX ++ [c1] ++ prep.inG1 ++ [c2] ++ inY ++ [c3] ++ prep.inG2 :=
    fun v => by rw [← prep.hrot, List.mem_rotate]
  have hskel_nd : ([c0, c1, c2, c3] ++ inX ++ prep.inG1 ++ inY ++ prep.inG2 ++ inR ++ inL).Nodup := by
    have hperm : ([c0, c1, c2, c3] ++ inX ++ prep.inG1 ++ inY ++ prep.inG2).Perm
        ([c0] ++ inX ++ [c1] ++ prep.inG1 ++ [c2] ++ inY ++ [c3] ++ prep.inG2) := by
      simp only [List.cons_append, List.nil_append, List.append_assoc]
      refine List.Perm.cons c0 ?_
      have h1' : (c1 :: c2 :: c3 :: (inX ++ (prep.inG1 ++ (inY ++ prep.inG2)))).Perm
          (inX ++ (c1 :: c2 :: c3 :: (prep.inG1 ++ (inY ++ prep.inG2)))) := by
        simpa [List.append_assoc] using (List.perm_append_comm (l₁ := [c1, c2, c3]) (l₂ := inX)).append_right (prep.inG1 ++ (inY ++ prep.inG2))
      refine h1'.trans (List.Perm.append_left inX (List.Perm.cons c1 ?_))
      have h2' : (c2 :: c3 :: (prep.inG1 ++ (inY ++ prep.inG2))).Perm (prep.inG1 ++ (c2 :: c3 :: (inY ++ prep.inG2))) := by
        simpa [List.append_assoc] using (List.perm_append_comm (l₁ := [c2, c3]) (l₂ := prep.inG1)).append_right (inY ++ prep.inG2)
      refine h2'.trans (List.Perm.append_left prep.inG1 (List.Perm.cons c2 ?_))
      simpa [List.append_assoc] using (List.perm_append_comm (l₁ := [c3]) (l₂ := inY)).append_right prep.inG2
    have hRL_nd : (inR ++ inL).Nodup :=
      ((List.sublist_append_right ([c0] ++ inX ++ [c1]) inR).append (List.sublist_append_right ([c2] ++ inY ++ [c3]) inL)).nodup
        (by dsimp only [c0, c1, c2, c3, inX, inY, inR, inL]; simpa [List.append_assoc] using hbdry_nd)
    rw [show [c0, c1, c2, c3] ++ inX ++ prep.inG1 ++ inY ++ prep.inG2 ++ inR ++ inL =
        ([c0, c1, c2, c3] ++ inX ++ prep.inG1 ++ inY ++ prep.inG2) ++ (inR ++ inL) by simp [List.append_assoc], List.nodup_append]
    exact ⟨hperm.nodup_iff.mpr hΩ_rot_nd, hRL_nd, fun a ha b hb hab =>
      hRL_miss a (hab ▸ List.mem_append.mp hb) ((hmem_Ω_iff a).mpr (hperm.subset ha))⟩
  obtain ⟨skel, hskel_B, hskel_0, hskel_2, hskel_16, hskel_20⟩ :=
    planarBandSkeletonSpec_of_det c0 c1 c2 c3 inX prep.inG1 inY prep.inG2 inR inL hskel_nd
  obtain ⟨rbm, hring_enclose, ⟨refExp⟩⟩ :=
    refineAndPastePlanarBandMixed_explicit T hR hCyl arcChoice hN g rc hrings
      (bandStep_8n_ge4 hn) rect prep.inG1 prep.inG2 prep.shift prep.hrot ms_out_sfs ms_r skel
  have hSubAll_disj :
      let all : List Path := List.ofFn radX ++ List.ofFn radG1 ++ (List.ofFn radY).reverse ++ List.ofFn radG2
      ∀ a b : Fin all.length, a ≠ b → Disjoint {v | v ∈ all[a].verts} {v | v ∈ all[b].verts} := by
    intro all a b hab
    let all0 : List Path := List.ofFn radX₀ ++ List.ofFn radG1 ++ (List.ofFn radY₀).reverse ++ List.ofFn radG2
    have hlen0 : all0.length = mP + g1 + mP + g2 := by simp [all0]; wr_omega
    let f : Fin all.length → ℕ := fun p =>
      if h1 : p.1 < 8 * n then (sel ⟨p.1, h1⟩).1
      else if h2 : p.1 < 8 * n + g1 then mP + (p.1 - 8 * n)
      else if h3 : p.1 < 8 * n + g1 + 8 * n then mP + g1 + (mP - 1 - (sel ⟨8 * n - 1 - (p.1 - (8 * n + g1)), by wr_omega⟩).1)
      else mP + g1 + mP + (p.1 - (8 * n + g1 + 8 * n))
    have hlen : all.length = 8 * n + g1 + 8 * n + g2 := by simp [all]; wr_omega
    have hf_lt : ∀ p : Fin all.length, f p < all0.length := fun p => by
      have hp2 : p.1 < 8 * n + g1 + 8 * n + g2 := hlen ▸ p.2
      rw [hlen0]; dsimp only [f]; split_ifs with h1 h2 h3
      · have := (sel ⟨p.1, h1⟩).2; wr_omega
      · wr_omega
      · have := (sel ⟨8 * n - 1 - (p.1 - (8 * n + g1)), by wr_omega⟩).2; wr_omega
      · wr_omega
    have hmap_eq : ∀ p : Fin all.length, all[p] = all0[f p]'(hf_lt p) := fun p => by
      have hp2 : p.1 < 8 * n + g1 + 8 * n + g2 := hlen ▸ p.2
      simp only [Fin.getElem_fin]; dsimp only [all, all0, f]; split_ifs with h1 h2 h3
      · rw [List.getElem_append_left (by simp; wr_omega), List.getElem_append_left (by simp; wr_omega),
            List.getElem_append_left (by simp; wr_omega), List.getElem_ofFn,
            List.getElem_append_left (by simp; wr_omega), List.getElem_append_left (by simp; wr_omega),
            List.getElem_append_left (by simp), List.getElem_ofFn]
      · rw [List.getElem_append_left (by simp; wr_omega), List.getElem_append_left (by simp; wr_omega),
            List.getElem_append_right (by simp; wr_omega), List.getElem_ofFn,
            List.getElem_append_left (by simp; wr_omega), List.getElem_append_left (by simp; wr_omega),
            List.getElem_append_right (by simp), List.getElem_ofFn]
        simp only [List.length_ofFn]; congr 1; exact Fin.ext (by dsimp; wr_omega)
      · rw [List.getElem_append_left (by simp; wr_omega), List.getElem_append_right (by simp; wr_omega),
            List.getElem_reverse, List.getElem_ofFn,
            List.getElem_append_left (by simp; wr_omega), List.getElem_append_right (by simp),
            List.getElem_reverse, List.getElem_ofFn]
        simp only [radY, List.length_append, List.length_ofFn]; congr 1
        exact Fin.ext (by dsimp; have := (sel ⟨8 * n - 1 - (p.1 - (8 * n + g1)), by wr_omega⟩).2; wr_omega)
      · rw [List.getElem_append_right (by simp; wr_omega), List.getElem_ofFn,
            List.getElem_append_right (by simp; wr_omega), List.getElem_ofFn]
        simp only [List.length_append, List.length_reverse, List.length_ofFn]; congr 1; exact Fin.ext (by dsimp; wr_omega)
    rw [hmap_eq a, hmap_eq b]
    exact hAll_disj ⟨f a, hf_lt a⟩ ⟨f b, hf_lt b⟩ fun h => hab (by
      have hv : f a = f b := congrArg Fin.val h
      have ha_lt : a.1 < 8 * n + g1 + 8 * n + g2 := hlen ▸ a.2
      have hb_lt : b.1 < 8 * n + g1 + 8 * n + g2 := hlen ▸ b.2
      dsimp only [f] at hv
      by_cases ha1 : a.1 < 8 * n <;> by_cases hb1 : b.1 < 8 * n
      · simp only [ha1, hb1, ↓reduceDIte] at hv
        have heq : (⟨a.1, ha1⟩ : Fin (8 * n)) = ⟨b.1, hb1⟩ := ext.hsel_mono.injective (Fin.ext hv)
        have hval := congrArg Fin.val heq
        exact Fin.ext hval
      · simp only [ha1, hb1, ↓reduceDIte] at hv
        have hsa := (sel ⟨a.1, ha1⟩).2
        split_ifs at hv with hb2 hb3
        · wr_omega
        · have hsb := (sel ⟨8 * n - 1 - (b.1 - (8 * n + g1)), by wr_omega⟩).2; wr_omega
        · wr_omega
      · simp only [ha1, hb1, ↓reduceDIte] at hv
        have hsb := (sel ⟨b.1, hb1⟩).2
        split_ifs at hv with ha2 ha3
        · wr_omega
        · have hsa := (sel ⟨8 * n - 1 - (a.1 - (8 * n + g1)), by wr_omega⟩).2; wr_omega
        · wr_omega
      · simp only [ha1, hb1, ↓reduceDIte] at hv
        by_cases ha2 : a.1 < 8 * n + g1 <;> by_cases hb2 : b.1 < 8 * n + g1
        · simp only [ha2, hb2, ↓reduceDIte] at hv; exact Fin.ext (by wr_omega)
        · simp only [ha2, hb2, ↓reduceDIte] at hv
          split_ifs at hv with hb3
          · have hsb := (sel ⟨8 * n - 1 - (b.1 - (8 * n + g1)), by wr_omega⟩).2; wr_omega
          · wr_omega
        · simp only [ha2, hb2, ↓reduceDIte] at hv
          split_ifs at hv with ha3
          · have hsa := (sel ⟨8 * n - 1 - (a.1 - (8 * n + g1)), by wr_omega⟩).2; wr_omega
          · wr_omega
        · simp only [ha2, hb2, ↓reduceDIte] at hv
          by_cases ha3 : a.1 < 8 * n + g1 + 8 * n <;> by_cases hb3 : b.1 < 8 * n + g1 + 8 * n
          · simp only [ha3, hb3, ↓reduceDIte] at hv
            have hsa := (sel ⟨8 * n - 1 - (a.1 - (8 * n + g1)), by wr_omega⟩).2
            have hsb := (sel ⟨8 * n - 1 - (b.1 - (8 * n + g1)), by wr_omega⟩).2
            have heq := ext.hsel_mono.injective (Fin.ext (by wr_omega : (sel ⟨8 * n - 1 - (a.1 - (8 * n + g1)), by wr_omega⟩).1 = (sel ⟨8 * n - 1 - (b.1 - (8 * n + g1)), by wr_omega⟩).1))
            have := congrArg Fin.val heq; dsimp at this; exact Fin.ext (by wr_omega)
          · simp only [ha3, hb3, ↓reduceDIte] at hv; have := (sel ⟨8 * n - 1 - (a.1 - (8 * n + g1)), by wr_omega⟩).2; wr_omega
          · simp only [ha3, hb3, ↓reduceDIte] at hv; have := (sel ⟨8 * n - 1 - (b.1 - (8 * n + g1)), by wr_omega⟩).2; wr_omega
          · simp only [ha3, hb3, ↓reduceDIte] at hv; exact Fin.ext (by wr_omega))
  have hSubAll_cyc :
      let all : List Path := List.ofFn radX ++ List.ofFn radG1 ++ (List.ofFn radY).reverse ++ List.ofFn radG2
      CyclicSublist (all.map Path.first) S.sites := by
    intro all
    have hsub : all.Sublist (List.ofFn radX₀ ++ List.ofFn radG1 ++ (List.ofFn radY₀).reverse ++ List.ofFn radG2) :=
      (((sublist_ofFn_strictMono sel ext.hsel_mono radX₀).append (List.Sublist.refl _)).append
        (List.reverse_sublist.mpr (sublist_ofFn_strictMono sel ext.hsel_mono radY₀))).append (List.Sublist.refl _)
    obtain ⟨r, hr⟩ := hAll_cyc
    exact ⟨r, (hsub.map Path.first).trans hr⟩
  obtain ⟨cyc, hcyc_det⟩ := buildPlanarFaceCycles_mixed_det T hS hR hCyl arcChoice hn hs hN (bandStep_g_room hn hc_room) rc
    radX radY (fun k => hRadX₀_orth (sel k)) (fun k => hRadY₀_orth (sel k))
    bx by_ hbx hby (fun k => ext.hbX0_Cg (sel k)) (fun k => ext.hbY0_Cg (sel k))
    (rc.emb.eEmb '' rect.E_rect) {v | v ∈ rect.inX.map rc.emb.vEmb} {v | v ∈ rect.inY.map rc.emb.vEmb}
    prep.hbx_E prep.hby_E prep.hbx_Ω_inX prep.hby_Ω_inY st.rails ext.hst_paths ext.hst_proper
    (fun k => by rw [(ext.hst_orig k).2.1]; exact (ext.hcrop_P (sel k)).2.2.2.2.2.1)
    (fun k => by rw [(ext.hst_orig k).2.2]; exact (ext.hcrop_P (sel k)).2.2.2.2.2.2.1)
    (fun k hk1 hk2 e he => by obtain ⟨e0, he0, rfl⟩ := List.mem_map.mp he; exact ⟨e0, rect.hrails_E k hk1 hk2 e0 he0, rfl⟩)
    prep.hbx_disj_self prep.hby_disj_self
    (fun k₁ k₂ hk => Set.disjoint_left.mpr fun v hv1 hv2 =>
      Set.disjoint_left.mp (hP_disj (sel k₁) (sel k₂) (fun h => hk (ext.hsel_mono.injective h)))
        ((prep.hfull_verts k₁ v).mp hv1) ((prep.hfull_verts k₂ v).mp hv2))
    radG1 radG2 hG1_orth hG2_orth hSubAll_disj hSubAll_cyc
  obtain ⟨tr⟩ := tracePlanarFaceCycles_mixed T hR hCyl arcChoice hn hs hN (bandStep_g_room hn hc_room) rc
    rect prep.inG1 prep.inG2 rbm radX radY (fun k => hRadX₀_orth (sel k)) (fun k => hRadY₀_orth (sel k))
    bx by_ hbx hby (fun k => ext.hbX0_Ω (sel k)) (fun k => ext.hbY0_Ω (sel k)) prep.hbx_E
    prep.tXR prep.tYR prep.tXM prep.tYM prep.tX0 prep.tY0 prep.tX1 prep.tY1
    prep.htXR_le prep.htYR_le prep.htXM_le prep.htYM_le prep.htX0_le prep.htY0_le prep.htX1_le prep.htY1_le
    prep.htXR_E prep.htYR_E prep.htXM_E prep.htYM_E prep.htX0_E prep.htY0_E prep.htX1_E prep.htY1_E
    prep.htXR_op1 prep.htYR_op1 prep.htXM_op1 prep.htYM_op1 prep.htX0_op2 prep.htY0_op2 prep.htX1_op2 prep.htY1_op2
    (fun b₁ b₂ k₁ k₂ hne => by
      let all : List Path := List.ofFn radX ++ List.ofFn radG1 ++ (List.ofFn radY).reverse ++ List.ofFn radG2
      let f : Bool × Fin (8 * n) → Fin all.length := fun q =>
        if q.1 then ⟨q.2.1, by simp [all]; wr_omega⟩ else ⟨8 * n + g1 + (8 * n - 1 - q.2.1), by simp [all]; wr_omega⟩
      have hf_eq : ∀ q : Bool × Fin (8 * n), all[f q] = if q.1 then radX q.2 else radY q.2 := by
        rintro ⟨b, k⟩; cases b
        · simp only [Fin.getElem_fin]; dsimp [f, all]
          rw [List.getElem_append_left (by simp; wr_omega), List.getElem_append_right (by simp), List.getElem_reverse, List.getElem_ofFn]
          simp only [List.length_append, List.length_ofFn]; congr 1; exact Fin.ext (by dsimp; have := k.2; wr_omega)
        · simp only [Fin.getElem_fin]; dsimp [f, all]
          rw [List.getElem_append_left (by simp; wr_omega), List.getElem_append_left (by simp; wr_omega), List.getElem_append_left (by simp), List.getElem_ofFn]
      have hf_ne : f (b₁, k₁) ≠ f (b₂, k₂) := fun h => hne (by
        have hv : (f (b₁, k₁)).1 = (f (b₂, k₂)).1 := congrArg Fin.val h
        have hk1 := k₁.2; have hk2 := k₂.2
        cases b₁ <;> cases b₂
        · have hv' : 8 * n + g1 + (8 * n - 1 - k₁.1) = 8 * n + g1 + (8 * n - 1 - k₂.1) := hv
          have hk_eq : k₁.1 = k₂.1 := by wr_omega
          exact Prod.ext rfl (Fin.ext hk_eq)
        · have hv' : 8 * n + g1 + (8 * n - 1 - k₁.1) = k₂.1 := hv; wr_omega
        · have hv' : k₁.1 = 8 * n + g1 + (8 * n - 1 - k₂.1) := hv; wr_omega
        · have hv' : k₁.1 = k₂.1 := hv; exact Prod.ext rfl (Fin.ext hv'))
      have hd := hSubAll_disj (f (b₁, k₁)) (f (b₂, k₂)) hf_ne
      rwa [hf_eq (b₁, k₁), hf_eq (b₂, k₂)] at hd)
    ext.hst_paths
    (fun k => by rw [(ext.hst_orig k).2.1]; exact (ext.hcrop_P (sel k)).2.2.2.2.2.1)
    (fun k => by rw [(ext.hst_orig k).2.2]; exact (ext.hcrop_P (sel k)).2.2.2.2.2.2.1)
    ext.hst_disj
    (fun v hv => let ⟨r, hr⟩ := st.hX'_seg; List.mem_rotate.mp (hr.sublist.subset hv))
    (fun v hv => let ⟨r, hr⟩ := prep.hY'_seg_fwd; List.mem_rotate.mp (hr.sublist.subset hv))
    radG1 radG2 cyc
  let out : PlanarBandStepOutput T hR arcChoice hn hs hN hc_room P_paths radX₀ radY₀ radG1 radG2 guards := {
    rc := rc, Z_g := ext.Z_g, Z1 := ext.Z_g.image rc.emb.vEmb, hZ1_eq := rfl
    hZ1_card := prep.hZ1_card, hZ1_sub := prep.hZ1_sub
    hZ_g_lt := fun z hz => ⟨(ext.hZg_props z hz).1, (ext.hZg_props z hz).2.1⟩
    hZ1_miss_rpen := prep.hZ1_miss_rpen, hZ1_miss_Og := prep.hZ1_miss_Og
    sel := sel, hsel_mono := ext.hsel_mono, st := st, rect := rect
    inG1 := prep.inG1, inG2 := prep.inG2, shift := prep.shift, hrot := prep.hrot, rbm := rbm
    bx := bx, by_ := by_, hbx := hbx, hby := hby
    fullRail := fun k => (((radX k).subpath 0 (bx k)).append (rc.emb.pushPath (st.rails k))).append ((radY k).subpath 0 (by_ k)).reverse
    hfull_eq := fun _ => rfl, hfull_verts := prep.hfull_verts, hfull_miss_Z1 := prep.hfull_miss_Z1
    hmid_in_rect := fun m =>
      ⟨fun v hv => let ⟨u, hu, heq⟩ := List.mem_map.mp hv; ⟨u, rect.hrails_V ⟨3 * n + 4 + m.1, by have := m.2; wr_omega⟩ (by dsimp; wr_omega) (by dsimp; have := m.2; wr_omega) u hu, heq⟩,
       fun e he => let ⟨e0, he0, heq⟩ := List.mem_map.mp he; ⟨e0, rect.hrails_E ⟨3 * n + 4 + m.1, by have := m.2; wr_omega⟩ (by dsimp; wr_omega) (by dsimp; have := m.2; wr_omega) e0 he0, heq⟩⟩
    hmid_verts_or := prep.hmid_verts_or, hguards_miss_rect := prep.hguards_miss_rect
    D1 := cyc.D1, D2 := cyc.D2, Γ1 := tr.Γ1, Γ2 := tr.Γ2
    fg1 := cyc.fg1, fg2 := cyc.fg2, hfg1 := cyc.hfg1, hfg2 := cyc.hfg2
    hG1_inG1 := fun j => prep.hG1_mem_inG1 j _ (List.getElem_mem _) (cyc.hG1_trim j).1
    hG2_inG2 := fun j => prep.hG2_mem_inG2 j _ (List.getElem_mem _) (cyc.hG2_trim j).1
    hG1_mem_inG1 := prep.hG1_mem_inG1
    hG2_mem_inG2 := prep.hG2_mem_inG2
    hD_cyc := cyc.hD_cyc, hD_E := cyc.hD_E
    hD_parts := fun i =>
      ⟨fun v hv => (cyc.hD_parts i).1 v hv |>.imp id (prep.hfull_verts ⟨8 * n - 3 - i.1, by wr_omega⟩ v).mp,
       fun v hv => (cyc.hD_parts i).2 v hv |>.imp id (prep.hfull_verts ⟨2 + i.1, by wr_omega⟩ v).mp⟩
    hD_enc := cyc.hD_enc, hD_disj := cyc.hD_disj, hD12_disj := cyc.hD12_disj
    hmid_D := fun m i =>
      ⟨Set.disjoint_left.mpr fun v hv => Set.disjoint_left.mp (cyc.hmid_D m i).1 ((prep.hfull_verts _ v).mpr hv),
       Set.disjoint_left.mpr fun v hv => Set.disjoint_left.mp (cyc.hmid_D m i).2 ((prep.hfull_verts _ v).mpr hv)⟩
    hmid_G := fun m =>
      ⟨fun j => Set.disjoint_left.mpr fun v hv => Set.disjoint_left.mp ((cyc.hmid_G m).1 j) ((prep.hfull_verts _ v).mpr hv),
       fun j => Set.disjoint_left.mpr fun v hv => Set.disjoint_left.mp ((cyc.hmid_G m).2 j) ((prep.hfull_verts _ v).mpr hv)⟩
    hG1_trim := cyc.hG1_trim, hG2_trim := cyc.hG2_trim
    hΓ_props := tr.hΓ_props, hΓ_len4 := tr.hΓ_len4, hsep := tr.hsep, hnest := tr.hnest
    hmutual := tr.hmutual, hG_ord := tr.hG_ord, hpieces := tr.hpieces }
  have hports_off_all : ∀ i : Fin (3 * n + 2),
      let ports0 := [rc.emb.vEmb rect.xR] ++ rect.inR.map rc.emb.vEmb ++
        [rc.emb.vEmb rect.yR] ++ prep.inG1.reverse
      let ports1 := [rc.emb.vEmb rect.y1] ++ rect.inL.map rc.emb.vEmb ++
        [rc.emb.vEmb rect.x1] ++ prep.inG2.reverse
      (∀ v ∈ ports0, v ∉ (cyc.D1 i).verts ∧ v ∉ (cyc.D2 i).verts) ∧
      (∀ v ∈ ports1, v ∉ (cyc.D1 i).verts ∧ v ∉ (cyc.D2 i).verts) := by
    have hpos_in_full : ∀ v ∈ (T.innerSubgraph arcChoice rc.Γ_g).verts,
        v ∈ (T.innerSubgraph arcChoice (T.fullTrace hR (hN.grounded g) (hN.avoids_center g))).verts := by
      intro v hv; rw [rc.hΓ_eq] at hv
      rcases hv with (⟨c0, hc0, hlc0⟩ | ⟨idx, hd, hv'⟩) | ⟨z, hlz, hd⟩
      · obtain ⟨d, hd, hse⟩ := (T.posTrace_onCycle_iff _ c0).mp ⟨c0, hc0, T.map.toMap.sameEdge_refl c0⟩
        have hF := T.fullTrace_isCycle hR (hN.grounded g) (hN.avoids_center g)
        left; left
        rcases (T.map.toMap.sameEdge_iff T.valid.1).mp hse with h | h | h | h
        · exact ⟨d, hd, h ▸ hlc0⟩
        · obtain ⟨q, hq, rfl⟩ := List.mem_iff_getElem.mp hd
          exact ⟨_, List.getElem_mem _, (T.valid.lab_eq_of_sameVertex (hF.2.2.2 ⟨q, hq⟩)).symm.trans (h ▸ hlc0)⟩
        · exact ⟨d, hd, (T.valid.lab_eq_of_sameVertex (T.map.toMap.sameVertex_t2 d)).trans (h ▸ hlc0)⟩
        · obtain ⟨q, hq, rfl⟩ := List.mem_iff_getElem.mp hd
          have h1 : T.map.lab (T.map.t0 (T.map.t2 _)) = some v := h ▸ hlc0
          rw [T.valid.1.t0_t2] at h1
          exact ⟨_, List.getElem_mem _, (T.valid.lab_eq_of_sameVertex (hF.2.2.2 ⟨q, hq⟩)).symm.trans
            ((T.valid.lab_eq_of_sameVertex (T.map.toMap.sameVertex_t2 _)).trans h1)⟩
      · exact Or.inl (Or.inr ⟨idx, (T.posTrace_sameFaceSide_iff _ _ _).mp hd, hv'⟩)
      · exact Or.inr ⟨z, hlz, (T.posTrace_sameFaceSide_iff _ _ _).mp hd⟩
    have hport_in_Ig : ∀ v, (v ∈ [rc.emb.vEmb rect.xR] ++ rect.inR.map rc.emb.vEmb ++ [rc.emb.vEmb rect.yR] ++ prep.inG1.reverse ∨
        v ∈ [rc.emb.vEmb rect.y1] ++ rect.inL.map rc.emb.vEmb ++ [rc.emb.vEmb rect.x1] ++ prep.inG2.reverse) →
        v ∈ (T.innerSubgraph arcChoice rc.Γ_g).verts := by
      intro v hv
      have hst_in : ∀ k : Fin (8 * n), ∀ u ∈ (st.rails k).verts, rc.emb.vEmb u ∈ (T.innerSubgraph arcChoice rc.Γ_g).verts :=
        fun k u hu => (rc.emb.hv_img _).mpr ⟨u, (ext.hst_paths k).2.2.2.1 u hu, rfl⟩
      have hmem_first : ∀ k : Fin (8 * n), (st.rails k).first ∈ (st.rails k).verts := fun k => by
        have hp := List.length_pos_of_ne_nil (ext.hst_paths k).1
        unfold Path.first; rw [List.headD_eq_head?, List.head?_eq_getElem?, List.getElem?_eq_getElem hp]; exact List.getElem_mem hp
      have hmem_last : ∀ k : Fin (8 * n), (st.rails k).last ∈ (st.rails k).verts := fun k => by
        have hp := List.length_pos_of_ne_nil (ext.hst_paths k).1
        unfold Path.last; rw [List.getLastD_eq_getLast?, List.getLast?_eq_getElem?, List.getElem?_eq_getElem (Nat.sub_lt hp Nat.zero_lt_one)]; exact List.getElem_mem _
      have hΩ_in : ∀ w ∈ rc.Ω_g, w ∈ (T.innerSubgraph arcChoice rc.Γ_g).verts := fun w hw =>
        Or.inl (Or.inl ((rc.hΩ_track w).mp hw))
      simp only [List.mem_append, List.mem_singleton, List.mem_map, List.mem_reverse] at hv
      rcases hv with (((rfl | ⟨u, hu, rfl⟩) | rfl) | hg1) | (((rfl | ⟨u, hu, rfl⟩) | rfl) | hg2)
      · exact hst_in ⟨8 * n - 2, by wr_omega⟩ _ (rect.hxR ▸ hmem_first _)
      · exact hst_in ⟨8 * n - 2, by wr_omega⟩ u (List.mem_of_mem_tail ((List.dropLast_sublist _).subset (rect.hR_sub u hu)))
      · exact hst_in ⟨8 * n - 2, by wr_omega⟩ _ (rect.hyR ▸ hmem_last _)
      · exact hΩ_in v (List.mem_rotate.mp (by rw [prep.hrot]; simp [hg1]))
      · exact hst_in ⟨1, by wr_omega⟩ _ (rect.hy1 ▸ hmem_last _)
      · exact hst_in ⟨1, by wr_omega⟩ u (List.mem_of_mem_tail ((List.dropLast_sublist _).subset (rect.hL_sub u hu)))
      · exact hst_in ⟨1, by wr_omega⟩ _ (rect.hx1 ▸ hmem_first _)
      · exact hΩ_in v (List.mem_rotate.mp (by rw [prep.hrot]; simp [hg2]))
    have hport_miss_rail : ∀ (k : Fin (8 * n)), 2 ≤ k.1 → k.1 ≤ 8 * n - 3 →
        ∀ v, (v ∈ [rc.emb.vEmb rect.xR] ++ rect.inR.map rc.emb.vEmb ++ [rc.emb.vEmb rect.yR] ++ prep.inG1.reverse ∨
          v ∈ [rc.emb.vEmb rect.y1] ++ rect.inL.map rc.emb.vEmb ++ [rc.emb.vEmb rect.x1] ++ prep.inG2.reverse) →
        v ∉ (P_paths (sel k)).verts := by
      intro k hk1 hk2 v hv hvp
      have hpush_sub : ∀ (q : Fin (8 * n)) (u : ℕ), u ∈ (st.rails q).verts → rc.emb.vEmb u ∈ (P_paths (sel q)).verts := fun q u hu => by
        apply (prep.hfull_verts q _).mp
        simp only [Path.append, Path.reverse, List.mem_append]
        by_cases huf : u = (st.rails q).first
        · left; left
          have hfx := (ext.hst_orig q).2.1 ▸ (ext.hcrop_P (sel q)).2.2.2.2.2.1
          rw [huf, hfx]
          exact (Path.mem_subpath_verts_iff (Nat.zero_le _) (Nat.lt_of_succ_lt (hbx q)) _).mpr ⟨bx q, Nat.zero_le _, le_refl _, Nat.lt_of_succ_lt (hbx q), rfl⟩
        · left; right
          have hpos := List.length_pos_of_ne_nil (ext.hst_paths q).1
          obtain ⟨idx, hidx, rfl⟩ := List.mem_iff_getElem.mp hu
          have hidx_pos : 0 < idx := by
            by_contra h0; have he0 : idx = 0 := by wr_omega
            apply huf; unfold Path.first; rw [List.headD_eq_head?, List.head?_eq_getElem?, List.getElem?_eq_getElem hpos]; simp [he0, st]
          have htail : (rc.emb.pushPath (st.rails q)).verts.tail[idx - 1]'(by simp [SocietyEmbed.pushPath]; wr_omega) = rc.emb.vEmb ((st.rails q).verts[idx]'hidx) := by
            rw [List.getElem_tail]; simp only [SocietyEmbed.pushPath, List.getElem_map]; congr 2; wr_omega
          exact htail ▸ List.getElem_mem _
      have hmem_first : ∀ q : Fin (8 * n), (st.rails q).first ∈ (st.rails q).verts := fun q => by
        have hp := List.length_pos_of_ne_nil (ext.hst_paths q).1
        unfold Path.first; rw [List.headD_eq_head?, List.head?_eq_getElem?, List.getElem?_eq_getElem hp]; exact List.getElem_mem hp
      have hmem_last : ∀ q : Fin (8 * n), (st.rails q).last ∈ (st.rails q).verts := fun q => by
        have hp := List.length_pos_of_ne_nil (ext.hst_paths q).1
        unfold Path.last; rw [List.getLastD_eq_getLast?, List.getLast?_eq_getElem?, List.getElem?_eq_getElem (Nat.sub_lt hp Nat.zero_lt_one)]; exact List.getElem_mem _
      have hne_R : sel k ≠ sel ⟨8 * n - 2, by wr_omega⟩ := fun h => by
        have := congrArg Fin.val (ext.hsel_mono.injective h); dsimp at this; wr_omega
      have hne_1 : sel k ≠ sel ⟨1, by wr_omega⟩ := fun h => by
        have := congrArg Fin.val (ext.hsel_mono.injective h); dsimp at this; wr_omega
      have hnot_inXY_of_inG : ∀ w, (w ∈ prep.inG1 ∨ w ∈ prep.inG2) →
          w ∉ rect.inX.map rc.emb.vEmb ∧ w ∉ rect.inY.map rc.emb.vEmb := by
        intro w hwg
        have hnd := hΩ_rot_nd
        simp only [List.nodup_append, List.mem_append, List.mem_singleton] at hnd
        rcases hwg with hg1 | hg2
        · refine ⟨fun hx => hnd.1.1.1.1.2.2 w (Or.inl (Or.inr hx)) w hg1 rfl,
                  fun hy => hnd.1.1.2.2 w (Or.inl (Or.inr hg1)) w hy rfl⟩
        · refine ⟨fun hx => hnd.2.2 w (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hx)))))) w hg2 rfl,
                  fun hy => hnd.2.2 w (Or.inl (Or.inr hy)) w hg2 rfl⟩
      have hfull_Ω_inXY : ∀ w ∈ (P_paths (sel k)).verts, w ∈ rc.Ω_g →
          w ∈ rect.inX.map rc.emb.vEmb ∨ w ∈ rect.inY.map rc.emb.vEmb := by
        intro w hwp hwΩ
        have hf := (prep.hfull_verts k w).mpr hwp
        simp only [Path.append, Path.reverse, List.mem_append] at hf
        rcases hf with (h1 | h2) | h3
        · exact Or.inl (prep.hbx_Ω_inX k hk1 hk2 w h1 hwΩ)
        · obtain ⟨u, hu, rfl⟩ := List.mem_map.mp (List.mem_of_mem_tail h2)
          have hu_s : u ∈ rc.S_g.sites := by
            have hm : rc.emb.vEmb u ∈ rc.S_g.sites.map rc.emb.vEmb := rc.emb.hsites.symm ▸ hwΩ
            obtain ⟨u', hu', heq⟩ := List.mem_map.mp hm
            exact (rc.emb.hv_inj (rc.hS_g.2.2 u' hu') ((ext.hst_paths k).2.2.2.1 u hu) heq) ▸ hu'
          by_cases huf : u = (st.rails k).first
          · left; rw [huf, (ext.hst_orig k).2.1, (ext.hcrop_P (sel k)).2.2.2.2.2.1]
            exact prep.hbx_Ω_inX k hk1 hk2 _ ((Path.mem_subpath_verts_iff (Nat.zero_le _) (Nat.lt_of_succ_lt (hbx k)) _).mpr ⟨bx k, Nat.zero_le _, le_refl _, Nat.lt_of_succ_lt (hbx k), rfl⟩) (ext.hbX0_Ω (sel k))
          · by_cases hul : u = (st.rails k).last
            · right; rw [hul, (ext.hst_orig k).2.2, (ext.hcrop_P (sel k)).2.2.2.2.2.2.1]
              exact prep.hby_Ω_inY k hk1 hk2 _ ((Path.mem_subpath_verts_iff (Nat.zero_le _) (Nat.lt_of_succ_lt (hby k)) _).mpr ⟨by_ k, Nat.zero_le _, le_refl _, Nat.lt_of_succ_lt (hby k), rfl⟩) (ext.hbY0_Ω (sel k))
            · exact (ext.hst_proper k u ((Path.mem_inner_iff (ext.hst_paths k).2.1 (ext.hst_paths k).1 u).mpr ⟨hu, huf, hul⟩) hu_s).elim
        · exact Or.inr (prep.hby_Ω_inY k hk1 hk2 w (List.mem_reverse.mp (List.mem_of_mem_tail h3)) hwΩ)
      simp only [List.mem_append, List.mem_singleton, List.mem_map, List.mem_reverse] at hv
      rcases hv with (((rfl | ⟨u, hu, rfl⟩) | rfl) | hg1) | (((rfl | ⟨u, hu, rfl⟩) | rfl) | hg2)
      · exact Set.disjoint_left.mp (hP_disj _ _ hne_R) hvp (hpush_sub ⟨8 * n - 2, by wr_omega⟩ _ (rect.hxR ▸ hmem_first _))
      · exact Set.disjoint_left.mp (hP_disj _ _ hne_R) hvp (hpush_sub ⟨8 * n - 2, by wr_omega⟩ u (List.mem_of_mem_tail ((List.dropLast_sublist _).subset (rect.hR_sub u hu))))
      · exact Set.disjoint_left.mp (hP_disj _ _ hne_R) hvp (hpush_sub ⟨8 * n - 2, by wr_omega⟩ _ (rect.hyR ▸ hmem_last _))
      · have hxy := hfull_Ω_inXY v hvp (List.mem_rotate.mp (by rw [prep.hrot]; simp [hg1]))
        have hnot := hnot_inXY_of_inG v (Or.inl hg1)
        exact hxy.elim hnot.1 hnot.2
      · exact Set.disjoint_left.mp (hP_disj _ _ hne_1) hvp (hpush_sub ⟨1, by wr_omega⟩ _ (rect.hy1 ▸ hmem_last _))
      · exact Set.disjoint_left.mp (hP_disj _ _ hne_1) hvp (hpush_sub ⟨1, by wr_omega⟩ u (List.mem_of_mem_tail ((List.dropLast_sublist _).subset (rect.hL_sub u hu))))
      · exact Set.disjoint_left.mp (hP_disj _ _ hne_1) hvp (hpush_sub ⟨1, by wr_omega⟩ _ (rect.hx1 ▸ hmem_first _))
      · have hxy := hfull_Ω_inXY v hvp (List.mem_rotate.mp (by rw [prep.hrot]; simp [hg2]))
        have hnot := hnot_inXY_of_inG v (Or.inr hg2)
        exact hxy.elim hnot.1 hnot.2
    intro i
    let r_i : Fin s := ⟨g.1 + 1 + i.1, planarMergeRingLt i.2 (bandStep_g_room hn hc_room)⟩
    have hdisj_Ci : Disjoint (T.closedInnerSubgraph arcChoice (T.fullTrace hR (hN.grounded g) (hN.avoids_center g)) (C g)).verts
        ((T.outerSubgraph arcChoice (T.fullTrace hR (hN.grounded r_i) (hN.avoids_center r_i))).union (C r_i).toSubgraph).verts :=
      (T.lemma_10_3_part1 hR hCyl arcChoice hN (show g < r_i from Nat.lt_of_succ_le (Nat.le_add_right _ _))).1
    have hmiss : ∀ v, (v ∈ [rc.emb.vEmb rect.xR] ++ rect.inR.map rc.emb.vEmb ++ [rc.emb.vEmb rect.yR] ++ prep.inG1.reverse ∨
        v ∈ [rc.emb.vEmb rect.y1] ++ rect.inL.map rc.emb.vEmb ++ [rc.emb.vEmb rect.x1] ++ prep.inG2.reverse) →
        v ∉ (cyc.D1 i).verts ∧ v ∉ (cyc.D2 i).verts := fun v hv => by
      have hv_Ig := hpos_in_full v (hport_in_Ig v hv)
      refine ⟨fun hv1 => ?_, fun hv2 => ?_⟩
      · rcases (cyc.hD_parts i).1 v hv1 with hCi | hP1
        · exact Set.disjoint_left.mp hdisj_Ci (Or.inl hv_Ig) (Or.inr hCi)
        · exact hport_miss_rail ⟨8 * n - 3 - i.1, by wr_omega⟩ (by dsimp; have := i.2; wr_omega) (by dsimp; wr_omega) v hv
            ((prep.hfull_verts ⟨8 * n - 3 - i.1, by wr_omega⟩ v).mp hP1)
      · rcases (cyc.hD_parts i).2 v hv2 with hCi | hP2
        · exact Set.disjoint_left.mp hdisj_Ci (Or.inl hv_Ig) (Or.inr hCi)
        · exact hport_miss_rail ⟨2 + i.1, by wr_omega⟩ (by dsimp; wr_omega) (by dsimp; have := i.2; wr_omega) v hv
            ((prep.hfull_verts ⟨2 + i.1, by wr_omega⟩ v).mp hP2)
    exact ⟨fun v hv => hmiss v (Or.inl hv), fun v hv => hmiss v (Or.inr hv)⟩
  refine ⟨out, ⟨{
    hM_out_node_iff := hM_out_node_iff
    hring_enclose := hring_enclose
    hD_miss_next := cyc.hD_miss_next
    hports_off_all := hports_off_all
    hgap_order := fun i =>
      ⟨fun w hw => by
        have hsub := (cyc.hPout1 i).2.2.2.2.2.2.2.2.1 w hw
        rcases path_in_cycle_cyclicSublist (cyc.hPout1 i).1 (cyc.hD_cyc i).1 (cyc.hPout1 i).2.1
            (fun e he => ((cyc.hPout1 i).2.2.2.2.2.2.1 e).mpr (Or.inl he)) with ⟨r, hr⟩ | ⟨r, hr⟩
        · exact Or.inl ⟨r, hsub.trans hr⟩
        · exact Or.inr ⟨r, hsub.trans hr⟩,
       fun w hw => by
        have hsub := (cyc.hPout2 i).2.2.2.2.2.2.2.2.1 w hw
        rcases path_in_cycle_cyclicSublist (cyc.hPout2 i).1 (cyc.hD_cyc i).2 (cyc.hPout2 i).2.1
            (fun e he => ((cyc.hPout2 i).2.2.2.2.2.2.1 e).mpr (Or.inl he)) with ⟨r, hr⟩ | ⟨r, hr⟩
        · exact Or.inr (cyclicSublist_reverse_iff.mp ⟨r, hsub.trans hr⟩)
        · exact Or.inl (by
            have h1 := cyclicSublist_reverse_iff.mp ⟨r, hsub.trans hr⟩
            rwa [List.reverse_reverse] at h1)⟩
    hmid_bx_E := fun m => prep.hbx_E ⟨3 * n + 4 + m.1, by have := m.2; wr_omega⟩ (by dsimp; wr_omega) (by dsimp; have := m.2; wr_omega)
    hmid_by_E := fun m => prep.hby_E ⟨3 * n + 4 + m.1, by have := m.2; wr_omega⟩ (by dsimp; wr_omega) (by dsimp; have := m.2; wr_omega)
    hmid_bx_Ω := fun m => prep.hbx_Ω_inX ⟨3 * n + 4 + m.1, by have := m.2; wr_omega⟩ (by dsimp; wr_omega) (by dsimp; have := m.2; wr_omega)
    hmid_by_Ω := fun m => prep.hby_Ω_inY ⟨3 * n + 4 + m.1, by have := m.2; wr_omega⟩ (by dsimp; wr_omega) (by dsimp; have := m.2; wr_omega)
    hmid_st_props := fun m =>
      ⟨ext.hst_paths _, ext.hst_proper _,
       by rw [(ext.hst_orig _).2.1]; exact (ext.hcrop_P (sel _)).2.2.2.2.2.1,
       by rw [(ext.hst_orig _).2.2]; exact (ext.hcrop_P (sel _)).2.2.2.2.2.2.1,
       ext.hst_disj _ ⟨1, by wr_omega⟩ (fun h => by have := Fin.mk.inj h; wr_omega),
       ext.hst_disj _ ⟨8 * n - 2, by wr_omega⟩ (fun h => by have := Fin.mk.inj h; have := m.2; wr_omega)⟩
    bR := ext.bR, hbR := ext.hbR, hbR_Ω := ext.hbR_Ω, hbR_Cg := ext.hbR_Cg
    gA := ext.gA, gB := ext.gB, gSub := ext.gSub
    hgLen := ext.hgLen, hgPref := ext.hgPref, hgSuff := ext.hgSuff
    hgSub_p := ext.hgSub_p, hgSub_push := ext.hgSub_push }⟩,
    rfl, rfl, rfl, HEq.rfl, HEq.rfl, fun _ => rfl, fun _ => rfl,
    fun i v hv => ((cyc.hPout1 i).2.2.2.2.2.1 v).mpr (Or.inr hv),
    fun i v hv => ((cyc.hPout2 i).2.2.2.2.2.1 v).mpr (Or.inr hv),
    hcyc_det,
    skel, hskel_B, hskel_0, hskel_2, hskel_16, hskel_20, rbm.rb, HEq.rfl, ⟨refExp⟩⟩

end

end MinorDecomp
