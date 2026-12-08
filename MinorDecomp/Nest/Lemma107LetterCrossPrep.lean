module

public import MinorDecomp.Nest.Lemma107LetterRect
public import MinorDecomp.Nest.Lemma107PlanarTop
import Mathlib.Data.List.GetD
import Mathlib.Data.List.OfFn
import Mathlib.Data.List.Rotate
import MinorDecomp.Wram.FastArithHook

/-!
# The rectangle of a crosscap strip and the inputs of its level cycles

Lemma 10.7 (`lem:band-step`) of M. Hajiaghayi and M. JafariRaviz, *Graph Minor
Decomposition in Almost-Linear Time* (version of November 27, 2026) keeps the rectangle of the strip
between paths `1` and `8n - 2`, and draws the level cycles from the radial paths and the paths. Here
we cut the rectangle (`cutDrawnStripToRect`) and prove the facts that the level cycles need
(`letterCrossCycles_exists`): where the radial paths meet `Ω_g`, how they meet their paths, and that
their edges lie outside `C_g` or in the rectangle. The proof is `planarBand_rectPrep`
(`Lemma107PlanarTop`) for the crosscap order of the radial paths, where `Y` comes forward.
-/

namespace MinorDecomp

public section

/-- **The rectangle of a crosscap strip and the facts on its radial paths**. The
fields are those of `PlanarRectPrep` that the level cycles and the sphere use. -/
structure LetterCrossPrep {S : Society} {R : Rendition} (T : TracedMap S R)
    (hR : R.IsRendition S) (arcChoice : Fin R.cells.length → Bool)
    {s p n c : ℕ} (hn : 10 ≤ n) (hs : 0 < s) {C : Fin s → Cycle} (hN : T.IsNest hR C)
    (hc_room : c + wallBandStepD p * n < s)
    {mP g1 g2 : ℕ} (P_paths : Fin mP → Path) (radX₀ radY₀ : Fin mP → Path)
    (radG1 : Fin g1 → Path) (radG2 : Fin g2 → Path)
    (ext : LetterCrossExtract T hR arcChoice hn hs hN hc_room P_paths radX₀ radY₀ radG1 radG2) where
  rect : RetainedRectData ext.rc.S_g ext.Z_g (8 * n) (bandStep_8n_ge4 hn) ext.st
  /-- The first gap of `Ω_g`, between `xR` and `y1`. -/
  inG1 : List ℕ
  /-- The second gap of `Ω_g`, between `yR` and `x1`. -/
  inG2 : List ℕ
  shift : ℕ
  hrot : ext.rc.Ω_g.rotate shift =
    [ext.rc.emb.vEmb rect.x1] ++ rect.inX.map ext.rc.emb.vEmb ++ [ext.rc.emb.vEmb rect.xR] ++
      inG1 ++ [ext.rc.emb.vEmb rect.y1] ++ rect.inY.reverse.map ext.rc.emb.vEmb ++
      [ext.rc.emb.vEmb rect.yR] ++ inG2
  hG1_mem_inG1 : ∀ j : Fin g1, ∀ v ∈ (radG1 j).verts, v ∈ ext.rc.Ω_g → v ∈ inG1
  hG2_mem_inG2 : ∀ j : Fin g2, ∀ v ∈ (radG2 j).verts, v ∈ ext.rc.Ω_g → v ∈ inG2
  hZ1_card : (ext.Z_g.image ext.rc.emb.vEmb).card ≤ Wall.lemma106A p
  hZ1_sub : ∀ z ∈ ext.Z_g.image ext.rc.emb.vEmb, z < S.graph.n ∧ z ∉ S.sites
  hZ1_miss_Og : ∀ z ∈ ext.Z_g.image ext.rc.emb.vEmb,
    z ∉ (T.outerSubgraph arcChoice ext.rc.Γ_g).verts
  hZ1_miss_rpen : ∀ z ∈ ext.Z_g.image ext.rc.emb.vEmb,
    z ∉ (C ⟨c + 1 + (p + 17), bandStep_rpen_lt hn hc_room⟩).verts ∧
    z ∉ (T.outerSubgraph arcChoice
      (T.fullTrace hR (hN.grounded ⟨c + 1 + (p + 17), bandStep_rpen_lt hn hc_room⟩)
        (hN.avoids_center ⟨c + 1 + (p + 17), bandStep_rpen_lt hn hc_room⟩))).verts
  hbx_Ω_inX : ∀ k : Fin (8 * n), 2 ≤ k.1 → k.1 ≤ 8 * n - 3 →
    ∀ v ∈ ((radX₀ (ext.sel k)).subpath 0 (ext.bX0 (ext.sel k))).verts, v ∈ ext.rc.Ω_g →
      v ∈ rect.inX.map ext.rc.emb.vEmb
  hby_Ω_inY : ∀ k : Fin (8 * n), 2 ≤ k.1 → k.1 ≤ 8 * n - 3 →
    ∀ v ∈ ((radY₀ (ext.sel k)).subpath 0 (ext.bY0 (ext.sel k))).verts, v ∈ ext.rc.Ω_g →
      v ∈ rect.inY.map ext.rc.emb.vEmb
  hfull_verts : ∀ k : Fin (8 * n), ∀ v,
    v ∈ ((((radX₀ (ext.sel k)).subpath 0 (ext.bX0 (ext.sel k))).append
      (ext.rc.emb.pushPath (ext.st.rails k))).append
      ((radY₀ (ext.sel k)).subpath 0 (ext.bY0 (ext.sel k))).reverse).verts ↔
    v ∈ (P_paths (ext.sel k)).verts
  hbx_disj_self : ∀ k : Fin (8 * n),
    ∀ v ∈ ((radX₀ (ext.sel k)).subpath 0 (ext.bX0 (ext.sel k))).verts,
    v ∈ (ext.rc.emb.pushPath (ext.st.rails k)).verts →
    v = (radX₀ (ext.sel k)).verts[ext.bX0 (ext.sel k)]'(Nat.lt_of_succ_lt (ext.hbX0 (ext.sel k)))
  hby_disj_self : ∀ k : Fin (8 * n),
    ∀ v ∈ ((radY₀ (ext.sel k)).subpath 0 (ext.bY0 (ext.sel k))).verts,
    v ∈ (ext.rc.emb.pushPath (ext.st.rails k)).verts →
    v = (radY₀ (ext.sel k)).verts[ext.bY0 (ext.sel k)]'(Nat.lt_of_succ_lt (ext.hbY0 (ext.sel k)))
  hbx_E : ∀ k : Fin (8 * n), 2 ≤ k.1 → k.1 ≤ 8 * n - 3 →
    ∀ e ∈ ((radX₀ (ext.sel k)).subpath 0 (ext.bX0 (ext.sel k))).edges,
    e ∈ (T.outerSubgraph arcChoice ext.rc.Γ_g).edges ∨ e ∈ ext.rc.emb.eEmb '' rect.E_rect
  hby_E : ∀ k : Fin (8 * n), 2 ≤ k.1 → k.1 ≤ 8 * n - 3 →
    ∀ e ∈ ((radY₀ (ext.sel k)).subpath 0 (ext.bY0 (ext.sel k))).edges,
    e ∈ (T.outerSubgraph arcChoice ext.rc.Γ_g).edges ∨ e ∈ ext.rc.emb.eEmb '' rect.E_rect
  hrad_noZ_X : ∀ (k : Fin (8 * n)) (t : ℕ) (ht : t ≤ ext.bX0 (ext.sel k)),
    (radX₀ (ext.sel k)).verts[t]'(by have := ext.hbX0 (ext.sel k); omega) ∉
      ext.Z_g.image ext.rc.emb.vEmb
  hrad_noZ_Y : ∀ (k : Fin (8 * n)) (t : ℕ) (ht : t ≤ ext.bY0 (ext.sel k)),
    (radY₀ (ext.sel k)).verts[t]'(by have := ext.hbY0 (ext.sel k); omega) ∉
      ext.Z_g.image ext.rc.emb.vEmb
  hfull_miss_Z1 : ∀ k : Fin (8 * n), ∀ v ∈ (P_paths (ext.sel k)).verts,
    v ∉ ext.Z_g.image ext.rc.emb.vEmb
  hmid_verts_or : ∀ m : Fin n, ∀ v ∈ (P_paths (ext.sel ⟨3 * n + 4 + m.1, by omega⟩)).verts,
    v ∈ (T.outerSubgraph arcChoice ext.rc.Γ_g).verts ∨ v ∈ ext.rc.emb.vEmb '' rect.V_rect

set_option maxHeartbeats 2000000 in
/-- **The facts on the radial paths for a given rectangle of a crosscap strip**.
The rectangle `rect` kept from the strip is given, for instance the one of the program of
Lemma 10.7. This is `planarBand_rectPrep` for the crosscap order `X`, first gap, `Y`, second
gap, and its rectangle is `rect`. -/
theorem letterCross_rectPrep_of_rect {S : Society} {R : Rendition} (T : TracedMap S R)
    (hR : R.IsRendition S) (hCyl : R.IsCylindrical) (arcChoice : Fin R.cells.length → Bool)
    {s p n c : ℕ} (hn : 10 ≤ n) (hs : 0 < s) {C : Fin s → Cycle} (hN : T.IsNest hR C)
    (hc_room : c + wallBandStepD p * n < s)
    {mP g1 g2 kR : ℕ} (P_paths : Fin mP → Path) (radX₀ radY₀ : Fin mP → Path)
    (radG1 : Fin g1 → Path) (radG2 : Fin g2 → Path)
    (hRadX₀_orth : ∀ i : Fin mP, T.IsOrthogonal arcChoice hs
      (fun m => T.fullTrace hR (hN.grounded m) (hN.avoids_center m)) C (radX₀ i))
    (hRadY₀_orth : ∀ i : Fin mP, T.IsOrthogonal arcChoice hs
      (fun m => T.fullTrace hR (hN.grounded m) (hN.avoids_center m)) C (radY₀ i))
    (hAll_disj :
      let all : List Path := List.ofFn radX₀ ++ List.ofFn radG1 ++ List.ofFn radY₀ ++
        List.ofFn radG2
      ∀ a b : Fin all.length, a ≠ b → Disjoint {v | v ∈ all[a].verts} {v | v ∈ all[b].verts})
    (L_crop : List Path) (R_crop : Fin kR → Path)
    (hL_path : ∀ q ∈ L_crop, q.IsPathIn S.graph {v | v < S.graph.n} {e | e < S.graph.m})
    (hP_in_crop : ∀ i : Fin mP, P_paths i ∈ L_crop ∧
      ∃ a b : Fin kR, a ≠ b ∧ R_crop a = radX₀ i ∧ R_crop b = radY₀ i ∧
        (P_paths i).first = (radX₀ i).first ∧ (P_paths i).last = (radY₀ i).first)
    (hP_disj : ∀ i j : Fin mP, i ≠ j →
      Disjoint {v | v ∈ (P_paths i).verts} {v | v ∈ (P_paths j).verts})
    (ext : LetterCrossExtract T hR arcChoice hn hs hN hc_room P_paths radX₀ radY₀ radG1 radG2)
    (rect : RetainedRectData ext.rc.S_g ext.Z_g (8 * n) (bandStep_8n_ge4 hn) ext.st) :
    ∃ prep : LetterCrossPrep T hR arcChoice hn hs hN hc_room P_paths radX₀ radY₀ radG1 radG2 ext,
      prep.rect = rect := by
  classical
  let g : Fin s := ⟨c + Wall.lemma106L p + 1, bandStep_g_lt hn hc_room⟩
  let rc := ext.rc
  let sel := ext.sel
  let st := ext.st
  let radX : Fin (8 * n) → Path := fun k => radX₀ (sel k)
  let radY : Fin (8 * n) → Path := fun k => radY₀ (sel k)
  let bx : Fin (8 * n) → ℕ := fun k => ext.bX0 (sel k)
  let by_ : Fin (8 * n) → ℕ := fun k => ext.bY0 (sel k)
  have hbx : ∀ k, bx k + 1 < (radX k).verts.length := fun k => ext.hbX0 (sel k)
  have hby : ∀ k, by_ k + 1 < (radY k).verts.length := fun k => ext.hbY0 (sel k)
  have hmP_pos : 0 < mP := ext.hmP_pos
  -- Deletion properties for `Z1 = ext.Z_g.image rc.emb.vEmb`:
  have hΓg_cyc : T.map.IsCycle rc.Γ_g := rc.hΓ_eq ▸ T.posTrace_isCycle (T.fullTrace_isCycle hR
      (hN.grounded g) (hN.avoids_center g))
  have hΓg_sep : T.SeparatesCenter rc.Γ_g := fun h =>
    hN.separates g ((T.posTrace_sameFaceSide_iff _ _ _).mp (rc.hΓ_eq ▸ h))
  have hpart_g := T.inner_outer_partition hR hCyl arcChoice hΓg_cyc hΓg_sep
  have hO_sub : (T.outerSubgraph arcChoice rc.Γ_g).IsSubgraphOf S.graph := hpart_g.2.1
  have hIO_inter : (T.innerSubgraph arcChoice rc.Γ_g).verts ∩ (T.outerSubgraph arcChoice
      rc.Γ_g).verts = T.trackNodes rc.Γ_g := hpart_g.2.2.1
  have hZ1_card : (ext.Z_g.image
      rc.emb.vEmb).card ≤ Wall.lemma106A p := le_trans Finset.card_image_le ext.hZg_card
  have hZ1_miss_Og : ∀ z ∈ ext.Z_g.image rc.emb.vEmb, z ∉ (T.outerSubgraph arcChoice
      rc.Γ_g).verts := by
    intro z hz hO; obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hz
    have hu_lt := (ext.hZg_props u hu).1
    have hΩ : rc.emb.vEmb u ∈ rc.S_g.sites.map rc.emb.vEmb :=
      rc.emb.hsites.symm ▸ (rc.hΩ_track _).mpr (hIO_inter ▸ ⟨(rc.emb.hv_img _).mpr ⟨u, hu_lt, rfl⟩,
          hO⟩)
    obtain ⟨w, hw, hwe⟩ := List.mem_map.mp hΩ
    exact (ext.hZg_props u hu).2.1 ((rc.emb.hv_inj (rc.hS_g.2.2 w hw) hu_lt hwe) ▸ hw)
  have hZ1_sub : ∀ z ∈ ext.Z_g.image rc.emb.vEmb, z < S.graph.n ∧ z ∉ S.sites := by
    intro z hz; obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hz
    exact ⟨rc.emb.hv_lt u (ext.hZg_props u hu).1, fun hs' => hZ1_miss_Og _ hz
        (hpart_g.2.2.2.2.2.2.1 _ hs')⟩
  have hZ1_miss_rpen : ∀ z ∈ ext.Z_g.image rc.emb.vEmb,
      z ∉ (C ⟨c + 1 + (p + 17), bandStep_rpen_lt hn hc_room⟩).verts ∧
      z ∉ (T.outerSubgraph arcChoice
        (T.fullTrace hR (hN.grounded ⟨c + 1 + (p + 17), bandStep_rpen_lt hn hc_room⟩)
          (hN.avoids_center ⟨c + 1 + (p + 17), bandStep_rpen_lt hn hc_room⟩))).verts := by
    intro z hz; obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hz
    obtain ⟨hu_lt, _, hu_C, hu_O⟩ := ext.hZg_props u hu
    refine ⟨fun hC => hu_C ?_, fun hO => hu_O ((rc.houter_verts_iff ⟨c + 1 + (p + 17),
        by dsimp [g]; simp [Wall.lemma106L]; omega⟩ u hu_lt).mpr hO)⟩
    have hCeq : rc.C_sub ⟨c + 1 + (p + 17), by dsimp [g]; simp [Wall.lemma106L]; omega⟩ =
        pullCycle rc.vInv rc.eInv (C ⟨c + 1 + (p + 17), bandStep_rpen_lt hn hc_room⟩) := rc.hC_sub _
    rw [hCeq]; simp only [pullCycle, List.mem_map]; exact ⟨rc.emb.vEmb u, hC, rc.hv_left u hu_lt⟩
  -- Geometry of `L_Ω`, `A_rect`, `B_rect`, `inG1`, `inG2`:
  obtain ⟨hY'_seg_fwd, hA_sub_Xg, hB_sub_Yg, ha0_le, ha1_lt_b0, hb0_le, hb1_lt, hrot,
      hLΩ_inX, hLΩ_inY, hLΩ_inG1, hLΩ_inG2⟩ :=
    letterCross_rectGeometry T hR arcChoice hn hs hN hc_room ext rect
  let L_Ω := rc.Ω_g.rotate (rc.Ω_g.idxOf ext.x0_v)
  let A_rect := ([rect.x1] ++ rect.inX ++ [rect.xR]).map rc.emb.vEmb
  let B_rect := ([rect.y1] ++ rect.inY.reverse ++ [rect.yR]).map rc.emb.vEmb
  let a0 := L_Ω.idxOf (rc.emb.vEmb rect.x1)
  let a1 := L_Ω.idxOf (rc.emb.vEmb rect.xR)
  let b0 := L_Ω.idxOf (rc.emb.vEmb rect.y1)
  let b1 := L_Ω.idxOf (rc.emb.vEmb rect.yR)
  let inG1 := (L_Ω.drop (a0 + A_rect.length)).take (b0 - (a0 + A_rect.length))
  let inG2 := L_Ω.drop (b0 + B_rect.length) ++ L_Ω.take a0
  let shift := rc.Ω_g.idxOf ext.x0_v + a0
  have hLΩ_nd : L_Ω.Nodup := List.nodup_rotate.mpr rc.hΩ_nd
  have hLΩ_mem : ∀ v, v ∈ L_Ω ↔ v ∈ rc.Ω_g := fun _ => List.mem_rotate
  -- Radial contact ordering helper on `L_Ω`:
  let allList : List Path :=
    List.ofFn radX₀ ++ List.ofFn radG1 ++ List.ofFn radY₀ ++ List.ofFn radG2
  let K_all : ℕ := mP + g1 + mP + g2
  have hall_len : allList.length = K_all := by simp [allList, K_all]; omega
  let R_all : Fin K_all → Path := fun t => allList[t.1]'(hall_len.symm ▸ t.2)
  let iX0 : Fin mP → Fin K_all := fun i => ⟨i.1, by omega⟩
  let iG1 : Fin g1 → Fin K_all := fun j => ⟨mP + j.1, by omega⟩
  let iY0 : Fin mP → Fin K_all := fun i => ⟨mP + g1 + i.1, by omega⟩
  let iG2 : Fin g2 → Fin K_all := fun j => ⟨mP + g1 + mP + j.1, by omega⟩
  have hRa_X : ∀ i : Fin mP, R_all (iX0 i) = radX₀ i := fun i => by
    simp only [R_all, allList, iX0]
    rw [List.getElem_append_left (by simp; omega), List.getElem_append_left (by simp; omega),
        List.getElem_append_left (by simp)]; simp
  have hRa_G1 : ∀ j : Fin g1, R_all (iG1 j) = radG1 j := fun j => by
    simp only [R_all, allList, iG1]
    rw [List.getElem_append_left (by simp; omega), List.getElem_append_left (by simp),
        List.getElem_append_right (by simp)]; simp
  have hRa_Y : ∀ i : Fin mP, R_all (iY0 i) = radY₀ i := fun i => by
    simp only [R_all, allList, iY0]
    rw [List.getElem_append_left (by simp; omega), List.getElem_append_right (by simp)]
    simp
  have hRa_G2 : ∀ j : Fin g2, R_all (iG2 j) = radG2 j := fun j => by
    simp only [R_all, allList, iG2]
    rw [List.getElem_append_right (by simp; omega)]
    simp only [List.length_append, List.length_ofFn,
        List.getElem_ofFn]; congr 1; exact Fin.ext (by dsimp; have := j.2; omega)
  have hRa_disj : ∀ a b : Fin K_all, a ≠ b → Disjoint {v | v ∈ (R_all a).verts} {v | v ∈ (R_all
      b).verts} := fun a b hab =>
    hAll_disj ⟨a.1, hall_len.symm ▸ a.2⟩ ⟨b.1, hall_len.symm ▸ b.2⟩ (fun h => hab (Fin.ext
        (congrArg (fun x : Fin allList.length => x.1) h)))
  let Cori_g := T.orientedVerts hR (hN.grounded g) (hN.avoids_center g)
  have hCori_eq : (T.orientedCycle hR (hN.grounded g) (hN.avoids_center g)).verts = Cori_g :=
    T.orientedCycle_verts hR (hN.grounded g) (hN.avoids_center g)
  have hCori_g_nd : Cori_g.Nodup := hCori_eq ▸ (T.orientedCycle_isCycleIn hR (hN.grounded g)
      (hN.avoids_center g)).2.2.1
  have htr_sub : T.trackNodes rc.Γ_g ⊆ {w | w ∈ (C g).verts} := fun w hw =>
    T.trackNodes_fullTrace_subset hR (hN.grounded g) (hN.avoids_center g)
      (trackNodes_posTrace_subset T (T.fullTrace_isCycle hR (hN.grounded g) (hN.avoids_center g))
          (rc.hΓ_eq ▸ hw))
  have hsub3_cori : ∀ {a b c' : ℕ} {i0 i1 i2 : ℕ} (h0 : i0 < (Cori_g.rotate ext.rot_g).length)
      (h1 : i1 < (Cori_g.rotate ext.rot_g).length) (h2 : i2 < (Cori_g.rotate ext.rot_g).length),
      i0 < i1 → i1 < i2 → (Cori_g.rotate ext.rot_g)[i0]'h0 = a → (Cori_g.rotate
          ext.rot_g)[i1]'h1 = b →
      (Cori_g.rotate ext.rot_g)[i2]'h2 = c' → [a, b, c'].Sublist (Cori_g.rotate ext.rot_g) := by
    intro a b c' i0 i1 i2 h0 h1 h2 l01 l12 e0 e1 e2
    have h1d : ∀ {M : List ℕ} {x : ℕ} {k : ℕ} (hk : k < M.length), M[k]'hk = x →
        ∀ {tl : List ℕ}, tl.Sublist (M.drop (k + 1)) → (x ::
            tl).Sublist M := fun {M} {x} {k} hk hMx {tl} htl => by
      have hsp : M = M.take k ++ x :: M.drop (k + 1) := by
        rw [← hMx, ← List.drop_eq_getElem_cons hk, List.take_append_drop]
      rw [hsp]; exact (List.Sublist.cons_cons x htl).trans (List.sublist_append_right _ _)
    refine h1d h0 e0 (h1d (k := i1 - (i0 + 1)) (by rw [List.length_drop]; omega)
        (by rw [List.getElem_drop]; convert e1 using 2; omega) ?_)
    rw [List.drop_drop]; exact h1d (k := i2 - (i1 + 1)) (by rw [List.length_drop];
                                                            omega) (by rw [List.getElem_drop];
                                                                       convert e2 using 2;
                                                                       omega) (List.nil_sublist _)
  have hx0_Ω : ext.x0_v ∈ rc.Ω_g := ext.hx0_v ▸ ext.hbX0_Ω ⟨0, hmP_pos⟩
  have hix0 : L_Ω.idxOf ext.x0_v = 0 := by
    have hlt := List.idxOf_lt_length_iff.mpr hx0_Ω
    have h0 : L_Ω[0]'(by simp [L_Ω]; omega) = ext.x0_v := by
      simp only [L_Ω, List.getElem_rotate, Nat.zero_add, Nat.mod_eq_of_lt
          hlt]; exact List.getElem_idxOf hlt
    rw [← h0]; exact List.Nodup.idxOf_getElem hLΩ_nd 0 (by simp [L_Ω]; omega)
  have hLΩ_lt_of_K : ∀ {t₁ t₂ : Fin K_all} {v₁ v₂ : ℕ}, iX0 ⟨0, hmP_pos⟩ < t₁ → t₁ < t₂ →
      v₁ ∈ (R_all t₁).verts → v₁ ∈ rc.Ω_g → v₂ ∈ (R_all t₂).verts → v₂ ∈ rc.Ω_g →
      L_Ω.idxOf v₁ < L_Ω.idxOf v₂ := by
    intro t₁ t₂ v₁ v₂ ht01 ht12 hv1R hv1Ω hv2R hv2Ω
    obtain ⟨q0, _, hq0_hi, hq0_lt, hq0_eq⟩ := (ext.hcont_g (iX0 ⟨0, hmP_pos⟩) ext.x0_v).mp
      ⟨by change ext.x0_v ∈ (R_all (iX0 ⟨0, hmP_pos⟩)).verts; rw [hRa_X, ext.hx0_v]; exact
            List.getElem_mem _, htr_sub ((rc.hΩ_track _).mp hx0_Ω)⟩
    obtain ⟨q1, hq1_lo, hq1_hi, hq1_lt, hq1_eq⟩ := (ext.hcont_g t₁ v₁).mp ⟨hv1R, htr_sub
        ((rc.hΩ_track _).mp hv1Ω)⟩
    obtain ⟨q2, hq2_lo, _, hq2_lt, hq2_eq⟩ := (ext.hcont_g t₂ v₂).mp ⟨hv2R, htr_sub ((rc.hΩ_track
        _).mp hv2Ω)⟩
    have h3 := hsub3_cori hq0_lt hq1_lt hq2_lt (lt_of_le_of_lt hq0_hi (lt_of_lt_of_le (ext.hhi_g _
        _ ht01) hq1_lo))
      (lt_of_le_of_lt hq1_hi (lt_of_lt_of_le (ext.hhi_g _ _ ht12) hq2_lo)) hq0_eq hq1_eq hq2_eq
    have hcyc := cyclicSublist_of_subset hCori_g_nd ⟨ext.rot_g, h3⟩ rc.hΩ_cyc
      (by intro w hw; simp at hw; rcases hw with rfl | rfl | rfl; exact hx0_Ω; exact hv1Ω; exact
            hv2Ω)
    exact Wall.sublist_idxOf_lt (cyclicSublist_rotate_head rc.hΩ_nd hcyc).1 hLΩ_nd (i := 1) (j :=
        2) (by simp) (by simp) (by omega)
  -- Corners on `radX, radY`:
  have hx1_eq_rad : rc.emb.vEmb rect.x1 = (radX ⟨1,
      by omega⟩).verts[bx ⟨1, by omega⟩]'(Nat.lt_of_succ_lt (hbx _)) := by
    rw [rect.hx1, (ext.hst_orig ⟨1, by omega⟩).2.1, (ext.hcrop_P (sel ⟨1, by omega⟩)).2.2.2.2.2.1]
  have hxR_eq_rad : rc.emb.vEmb rect.xR = (radX ⟨8 * n - 2,
      by omega⟩).verts[bx ⟨8 * n - 2, by omega⟩]'(Nat.lt_of_succ_lt (hbx _)) := by
    rw [rect.hxR, (ext.hst_orig ⟨8 * n - 2, by omega⟩).2.1, (ext.hcrop_P (sel ⟨8 * n - 2,
        by omega⟩)).2.2.2.2.2.1]
  have hyR_eq_rad : rc.emb.vEmb rect.yR = (radY ⟨8 * n - 2,
      by omega⟩).verts[by_ ⟨8 * n - 2, by omega⟩]'(Nat.lt_of_succ_lt (hby _)) := by
    rw [rect.hyR, (ext.hst_orig ⟨8 * n - 2, by omega⟩).2.2, (ext.hcrop_P (sel ⟨8 * n - 2,
        by omega⟩)).2.2.2.2.2.2.1]
  have hy1_eq_rad : rc.emb.vEmb rect.y1 = (radY ⟨1,
      by omega⟩).verts[by_ ⟨1, by omega⟩]'(Nat.lt_of_succ_lt (hby _)) := by
    rw [rect.hy1, (ext.hst_orig ⟨1, by omega⟩).2.2, (ext.hcrop_P (sel ⟨1, by omega⟩)).2.2.2.2.2.2.1]
  have hx1_mem_R : rc.emb.vEmb rect.x1 ∈ (R_all (iX0 (sel ⟨1,
      by omega⟩))).verts := by rw [hRa_X, hx1_eq_rad]; exact List.getElem_mem _
  have hxR_mem_R : rc.emb.vEmb rect.xR ∈ (R_all (iX0 (sel ⟨8 * n - 2,
      by omega⟩))).verts := by rw [hRa_X, hxR_eq_rad]; exact List.getElem_mem _
  have hyR_mem_R : rc.emb.vEmb rect.yR ∈ (R_all (iY0 (sel ⟨8 * n - 2,
      by omega⟩))).verts := by rw [hRa_Y, hyR_eq_rad]; exact List.getElem_mem _
  have hy1_mem_R : rc.emb.vEmb rect.y1 ∈ (R_all (iY0 (sel ⟨1,
      by omega⟩))).verts := by rw [hRa_Y, hy1_eq_rad]; exact List.getElem_mem _
  have hx1_Ω : rc.emb.vEmb rect.x1 ∈ rc.Ω_g := hx1_eq_rad.symm ▸ ext.hbX0_Ω _
  have hxR_Ω : rc.emb.vEmb rect.xR ∈ rc.Ω_g := hxR_eq_rad.symm ▸ ext.hbX0_Ω _
  have hyR_Ω : rc.emb.vEmb rect.yR ∈ rc.Ω_g := hyR_eq_rad.symm ▸ ext.hbY0_Ω _
  have hy1_Ω : rc.emb.vEmb rect.y1 ∈ rc.Ω_g := hy1_eq_rad.symm ▸ ext.hbY0_Ω _
  have hsel_pos : ∀ k : Fin (8 * n), 1 ≤ k.1 → iX0 ⟨0, hmP_pos⟩ < iX0 (sel k) := fun k hk =>
    Fin.mk_lt_mk.mpr (by change 0 < (sel k).1; have hlt : (sel ⟨0, by omega⟩).1 < (sel k).1 :=
                           ext.hsel_mono (Fin.mk_lt_mk.mpr hk); omega)
  -- Inner path `rc.Ω_g` contacts land in `inX`/`inY`:
  have hbx_Ω_inX : ∀ k : Fin (8 * n), 2 ≤ k.1 → k.1 ≤ 8 * n - 3 →
      ∀ v ∈ ((radX k).subpath 0 (bx k)).verts, v ∈ rc.Ω_g → v ∈ rect.inX.map rc.emb.vEmb := by
    intro k hk1 hk2 v hv hvΩ
    have hvR : v ∈ (R_all (iX0 (sel k))).verts := by
      rw [hRa_X]; obtain ⟨q, _, _, hq, rfl⟩ := (Path.mem_subpath_verts_iff (Nat.zero_le _)
          (Nat.lt_of_succ_lt (hbx k)) v).mp hv; exact List.getElem_mem hq
    exact hLΩ_inX v hvΩ
      (hLΩ_lt_of_K (hsel_pos ⟨1, by omega⟩ le_rfl)
        (Fin.mk_lt_mk.mpr (by have hlt : (sel ⟨1, by omega⟩).1 < (sel k).1 := ext.hsel_mono
                                (Fin.mk_lt_mk.mpr (by omega)); omega))
        hx1_mem_R hx1_Ω hvR hvΩ)
      (hLΩ_lt_of_K (hsel_pos k (by omega))
        (Fin.mk_lt_mk.mpr (by have hlt : (sel k).1 < (sel ⟨8 * n - 2, by omega⟩).1 := ext.hsel_mono
                                (Fin.mk_lt_mk.mpr (by omega)); omega))
        hvR hvΩ hxR_mem_R hxR_Ω)
  have hby_Ω_inY : ∀ k : Fin (8 * n), 2 ≤ k.1 → k.1 ≤ 8 * n - 3 →
      ∀ v ∈ ((radY k).subpath 0 (by_ k)).verts, v ∈ rc.Ω_g → v ∈ rect.inY.map rc.emb.vEmb := by
    intro k hk1 hk2 v hv hvΩ
    have hvR : v ∈ (R_all (iY0 (sel k))).verts := by
      rw [hRa_Y]; obtain ⟨q, _, _, hq, rfl⟩ := (Path.mem_subpath_verts_iff (Nat.zero_le _)
          (Nat.lt_of_succ_lt (hby k)) v).mp hv; exact List.getElem_mem hq
    exact hLΩ_inY v hvΩ
      (hLΩ_lt_of_K (Fin.mk_lt_mk.mpr (by omega))
        (Fin.mk_lt_mk.mpr (by have hlt : (sel ⟨1, by omega⟩).1 < (sel k).1 := ext.hsel_mono
                                (Fin.mk_lt_mk.mpr (by omega)); omega))
        hy1_mem_R hy1_Ω hvR hvΩ)
      (hLΩ_lt_of_K (Fin.mk_lt_mk.mpr (by omega))
        (Fin.mk_lt_mk.mpr (by have hlt : (sel k).1 < (sel ⟨8 * n - 2, by omega⟩).1 := ext.hsel_mono
                                (Fin.mk_lt_mk.mpr (by omega)); omega))
        hvR hvΩ hyR_mem_R hyR_Ω)
  -- `fullRail` vertices equal `(P_paths (sel k)).verts` and meet `st.rails k` only at `bx/by_`:
  have hfull_verts : ∀ k : Fin (8 * n), ∀ v,
      v ∈ ((((radX k).subpath 0 (bx k)).append (rc.emb.pushPath (st.rails k))).append ((radY
          k).subpath 0 (by_ k)).reverse).verts ↔
      v ∈ (P_paths (sel k)).verts := by
    intro k v
    have hcr := ext.hcrop_P (sel k)
    have hP_len : bx k + by_ k + 1 < (P_paths (sel k)).verts.length := hcr.1
    have hpush_v : (rc.emb.pushPath (st.rails k)).verts = ((P_paths (sel k)).subpath (bx k)
        ((P_paths (sel k)).verts.length - 1 - by_ k)).verts := by
      rw [← hcr.2.2.2.2.2.2.2]; dsimp only [SocietyEmbed.pushPath, bx, by_]; rw [(ext.hst_orig k).1]
    have hpx_v : ∀ w, w ∈ ((radX k).subpath 0 (bx k)).verts ↔ ∃ q ≤ bx k, ∃ hq : q < (P_paths (sel
        k)).verts.length, (P_paths (sel k)).verts[q]'hq = w := by
      intro w; rw [Path.mem_subpath_verts_iff (Nat.zero_le _) (Nat.lt_of_succ_lt (hbx k))]
      constructor
      · rintro ⟨q, _, hq2, _, rfl⟩; obtain ⟨hqm, heq⟩ := hcr.2.1 q hq2; exact ⟨q, hq2, hqm, heq⟩
      · rintro ⟨q, hq2, _, rfl⟩; obtain ⟨_, heq⟩ := hcr.2.1 q hq2; exact ⟨q, Nat.zero_le q, hq2,
          by have := hbx k; omega, heq.symm⟩
    have hpy_v : ∀ w, w ∈ ((radY k).subpath 0 (by_ k)).verts ↔
        ∃ q ≤ by_ k, ∃ hq : (P_paths (sel k)).verts.length - 1 - q < (P_paths (sel k)).verts.length,
          (P_paths (sel k)).verts[(P_paths (sel k)).verts.length - 1 - q]'hq = w := by
      intro w; rw [Path.mem_subpath_verts_iff (Nat.zero_le _) (Nat.lt_of_succ_lt (hby k))]
      constructor
      · rintro ⟨q, _, hq2, _, rfl⟩; obtain ⟨hqm, heq⟩ := hcr.2.2.1 q hq2; exact ⟨q, hq2,
          by omega, heq⟩
      · rintro ⟨q, hq2, _, rfl⟩; obtain ⟨_, heq⟩ := hcr.2.2.1 q hq2; exact ⟨q, Nat.zero_le q, hq2,
          by have := hby k; omega, heq.symm⟩
    have hmem_app : v ∈ ((((radX k).subpath 0 (bx k)).append (rc.emb.pushPath (st.rails k))).append
        ((radY k).subpath 0 (by_ k)).reverse).verts ↔
        v ∈ ((radX k).subpath 0 (bx k)).verts ∨ v ∈ (rc.emb.pushPath (st.rails
            k)).verts ∨ v ∈ ((radY k).subpath 0 (by_ k)).verts := by
      simp only [Path.append, Path.reverse, List.mem_append]
      constructor
      · rintro ((h | h) | h)
        · exact Or.inl h
        · exact Or.inr (Or.inl (List.mem_of_mem_tail h))
        · exact Or.inr (Or.inr (List.mem_reverse.mp (List.mem_of_mem_tail h)))
      · rintro (h | h | h)
        · exact Or.inl (Or.inl h)
        · by_cases hf : v = (rc.emb.pushPath (st.rails k)).first
          · left; left; rw [hf]
            have hf' : (rc.emb.pushPath (st.rails k)).first = (radX
                k).verts[bx k]'(Nat.lt_of_succ_lt (hbx k)) := by
              have hf1 : (rc.emb.pushPath (st.rails k)).first = rc.emb.vEmb (st.rails k).first := by
                cases hvs : (st.rails k).verts with
                | nil => exact ((ext.hst_paths k).1 hvs).elim
                | cons x xs => simp [SocietyEmbed.pushPath, Path.first, hvs]
              rw [hf1, (ext.hst_orig k).2.1]; exact hcr.2.2.2.2.2.1
            rw [hf']; exact (Path.mem_subpath_verts_iff (Nat.zero_le _) (Nat.lt_of_succ_lt (hbx k))
                _).mpr ⟨bx k, Nat.zero_le _, le_rfl, Nat.lt_of_succ_lt (hbx k), rfl⟩
          · left; right
            cases hvs : (rc.emb.pushPath (st.rails k)).verts with
            | nil => rw [hvs] at h; exact (List.not_mem_nil h).elim
            | cons x xs =>
              rw [hvs] at h; simp only [List.tail_cons]
              exact (List.mem_cons.mp h).resolve_left fun hxv => hf (by simp [Path.first, hvs, hxv])
        · by_cases hl : v = (radY k).verts[by_ k]'(Nat.lt_of_succ_lt (hby k))
          · rw [hl]
            have hmem_m : (radY k).verts[by_ k]'(Nat.lt_of_succ_lt (hby k)) ∈ (rc.emb.pushPath
                (st.rails k)).verts := by
              rw [hpush_v]
              exact (Path.mem_subpath_verts_iff (by omega) (by omega) _).mpr ⟨(P_paths (sel
                  k)).verts.length - 1 - by_ k, by omega, le_rfl, by omega, (hcr.2.2.1 (by_ k)
                                                                       le_rfl).2⟩
            cases hvs : (rc.emb.pushPath (st.rails k)).verts with
            | nil => rw [hvs] at hmem_m; exact (List.not_mem_nil hmem_m).elim
            | cons x xs =>
              rw [hvs] at hmem_m
              rcases List.mem_cons.mp hmem_m with hxv | hxs
              · exfalso
                have hx_eq : x = (radX k).verts[bx k]'(Nat.lt_of_succ_lt (hbx k)) := by
                  have h1 : (rc.emb.pushPath (st.rails k)).first = x := by simp [Path.first, hvs]
                  have hf1 : (rc.emb.pushPath (st.rails k)).first = rc.emb.vEmb (st.rails
                      k).first := by
                    cases hst_v : (st.rails k).verts with
                    | nil => exact ((ext.hst_paths k).1 hst_v).elim
                    | cons a as => simp [SocietyEmbed.pushPath, Path.first, hst_v]
                  rw [← h1, hf1, (ext.hst_orig k).2.1]; exact hcr.2.2.2.2.2.1
                have hm1 : (radX k).verts[bx k]'(Nat.lt_of_succ_lt (hbx k)) ∈ (R_all (iX0 (sel
                    k))).verts := by
                  rw [hRa_X]; exact List.getElem_mem _
                have hm2 : (radX k).verts[bx k]'(Nat.lt_of_succ_lt (hbx k)) ∈ (R_all (iY0 (sel
                    k))).verts := by
                  rw [hRa_Y, ← hx_eq, ← hxv]; exact List.getElem_mem _
                exact Set.disjoint_left.mp (hRa_disj (iX0 (sel k)) (iY0 (sel k))
                    (by intro h; have := congrArg Fin.val h; dsimp [iX0, iY0] at this;
                        omega)) hm1 hm2
              · exact Or.inl (Or.inr (by simp [hxs]))
          · right
            have hr_mem : v ∈ ((radY k).subpath 0 (by_ k)).verts.reverse := List.mem_reverse.mpr h
            cases hvs : ((radY k).subpath 0 (by_ k)).verts.reverse with
            | nil => rw [hvs] at hr_mem; exact (List.not_mem_nil hr_mem).elim
            | cons x xs =>
              rw [hvs] at hr_mem; simp only [List.tail_cons]
              refine (List.mem_cons.mp hr_mem).resolve_left fun hxv => hl ?_
              have hx_eq : x = ((radY k).subpath 0 (by_ k)).last := by
                have h1 : ((radY k).subpath 0 (by_ k)).reverse.first = x := by simp [Path.reverse,
                                                                                 Path.first, hvs]
                rw [← h1]; exact Path.reverse_first (Path.subpath_isPathIn (hRadY₀_orth (sel
                    k)).1.1 (Nat.zero_le _) (Nat.lt_of_succ_lt (hby k))).1
              rw [hxv, hx_eq]; exact Path.subpath_last (Nat.zero_le _) (Nat.lt_of_succ_lt (hby k))
    rw [hmem_app, hpush_v, hpx_v, hpy_v, Path.mem_subpath_verts_iff (by omega) (by omega)]
    constructor
    · rintro (⟨q, _, hq, rfl⟩ | ⟨q, _, _, hq, rfl⟩ | ⟨q, _, hq, rfl⟩) <;> exact List.getElem_mem hq
    · intro hv; obtain ⟨q, hq, rfl⟩ := List.mem_iff_getElem.mp hv
      by_cases h1 : q ≤ bx k
      · exact Or.inl ⟨q, h1, hq, rfl⟩
      · by_cases h2 : q ≤ (P_paths (sel k)).verts.length - 1 - by_ k
        · exact Or.inr (Or.inl ⟨q, by omega, h2, hq, rfl⟩)
        · refine Or.inr (Or.inr ⟨(P_paths (sel k)).verts.length - 1 - q,
            by omega, by omega, ?_⟩); congr 1; omega
  have hbx_disj_self : ∀ k : Fin (8 * n), ∀ v ∈ ((radX k).subpath 0 (bx
      k)).verts, v ∈ (rc.emb.pushPath (st.rails k)).verts →
      v = (radX k).verts[bx k]'(Nat.lt_of_succ_lt (hbx k)) := by
    intro k v hv1 hv2
    have hcr := ext.hcrop_P (sel k)
    have hP_len : bx k + by_ k + 1 < (P_paths (sel k)).verts.length := hcr.1
    obtain ⟨q1, _, hq1_le, _, rfl⟩ := (Path.mem_subpath_verts_iff (Nat.zero_le _)
        (Nat.lt_of_succ_lt (hbx k)) v).mp hv1
    have hpush_v : (rc.emb.pushPath (st.rails k)).verts = ((P_paths (sel k)).subpath (bx k)
        ((P_paths (sel k)).verts.length - 1 - by_ k)).verts := by
      rw [← hcr.2.2.2.2.2.2.2]; dsimp only [SocietyEmbed.pushPath, bx, by_]; rw [(ext.hst_orig k).1]
    rw [hpush_v] at hv2
    obtain ⟨q2, hq2_lo, _, _, hq2_eq⟩ := (Path.mem_subpath_verts_iff (by omega) (by omega) _).mp hv2
    obtain ⟨_, hq1_eq⟩ := hcr.2.1 q1 hq1_le
    have hidx_eq : q1 = q2 := (List.Nodup.getElem_inj_iff (hL_path _ (hP_in_crop (sel
        k)).1).2.1).mp (hq1_eq.trans hq2_eq.symm)
    have : q1 = bx k := by omega
    congr 1
  have hby_disj_self : ∀ k : Fin (8 * n), ∀ v ∈ ((radY k).subpath 0 (by_
      k)).verts, v ∈ (rc.emb.pushPath (st.rails k)).verts →
      v = (radY k).verts[by_ k]'(Nat.lt_of_succ_lt (hby k)) := by
    intro k v hv1 hv2
    have hcr := ext.hcrop_P (sel k)
    have hP_len : bx k + by_ k + 1 < (P_paths (sel k)).verts.length := hcr.1
    obtain ⟨q1, _, hq1_le, _, rfl⟩ := (Path.mem_subpath_verts_iff (Nat.zero_le _)
        (Nat.lt_of_succ_lt (hby k)) v).mp hv1
    have hpush_v : (rc.emb.pushPath (st.rails k)).verts = ((P_paths (sel k)).subpath (bx k)
        ((P_paths (sel k)).verts.length - 1 - by_ k)).verts := by
      rw [← hcr.2.2.2.2.2.2.2]; dsimp only [SocietyEmbed.pushPath, bx, by_]; rw [(ext.hst_orig k).1]
    rw [hpush_v] at hv2
    obtain ⟨q2, _, hq2_hi, _, hq2_eq⟩ := (Path.mem_subpath_verts_iff (by omega) (by omega) _).mp hv2
    obtain ⟨_, hq1_eq⟩ := hcr.2.2.1 q1 hq1_le
    have hidx_eq : (P_paths (sel k)).verts.length - 1 - q1 = q2 := (List.Nodup.getElem_inj_iff
        (hL_path _ (hP_in_crop (sel k)).1).2.1).mp (hq1_eq.trans hq2_eq.symm)
    have : q1 = by_ k := by omega
    congr 1
  -- Bounding-path sides and `hbx_E`, `hby_E`, and extreme prefixes `tXR..tY1`:
  have hpush_in_P : ∀ (k : Fin (8 * n)) (v : ℕ), v ∈ (rc.emb.pushPath (st.rails
      k)).verts → v ∈ (P_paths (sel k)).verts := by
    intro k v hv
    have hm : v ∈ (rc.emb.pushPath (pullPath rc.vInv rc.eInv ((P_paths (sel k)).subpath (bx k)
        ((P_paths (sel k)).verts.length - 1 - by_ k)))).verts := by
      simp only [SocietyEmbed.pushPath] at hv ⊢; rwa [← (ext.hst_orig k).1]
    rw [(ext.hcrop_P (sel k)).2.2.2.2.2.2.2] at hm
    obtain ⟨q, _, _, hq, heq⟩ := (Path.mem_subpath_verts_iff (by have := (ext.hcrop_P (sel k)).1;
                                                                 omega) (by have := (ext.hcrop_P
                                                                              (sel k)).1; omega)
        _).mp hm
    exact heq ▸ List.getElem_mem hq
  have hsides_push : ∀ w ∈ [rect.x1] ++ [rect.xR] ++ rect.inR ++ [rect.yR] ++ [rect.y1] ++ rect.inL,
      rc.emb.vEmb w ∈ (rc.emb.pushPath (st.rails ⟨1, by omega⟩)).verts ∨
      rc.emb.vEmb w ∈ (rc.emb.pushPath (st.rails ⟨8 * n - 2, by omega⟩)).verts := by
    intro w hw
    have hf_m : ∀ k', (st.rails k').first ∈ (st.rails k').verts := fun k' => by
      have hp := List.length_pos_of_ne_nil (ext.hst_paths k').1
      unfold Path.first; rw [List.headD_eq_head?, List.head?_eq_getElem?, List.getElem?_eq_getElem
          hp]; exact List.getElem_mem hp
    have hl_m : ∀ k', (st.rails k').last ∈ (st.rails k').verts := fun k' => by
      have hp := List.length_pos_of_ne_nil (ext.hst_paths k').1
      unfold Path.last; rw [List.getLastD_eq_getLast?, List.getLast?_eq_getElem?,
          List.getElem?_eq_getElem (Nat.sub_lt hp Nat.zero_lt_one)]; exact List.getElem_mem _
    simp only [List.mem_append, List.mem_singleton] at hw
    rcases hw with ((((rfl | rfl) | hR') | rfl) | rfl) | hL'
    · exact Or.inl (List.mem_map_of_mem (rect.hx1 ▸ hf_m _))
    · exact Or.inr (List.mem_map_of_mem (rect.hxR ▸ hf_m _))
    · exact Or.inr (List.mem_map_of_mem ((Path.mem_inner_iff (ext.hst_paths _).2.1 (ext.hst_paths
        _).1 w).mp (rect.hR_sub w hR')).1)
    · exact Or.inr (List.mem_map_of_mem (rect.hyR ▸ hl_m _))
    · exact Or.inl (List.mem_map_of_mem (rect.hy1 ▸ hl_m _))
    · exact Or.inl (List.mem_map_of_mem ((Path.mem_inner_iff (ext.hst_paths _).2.1 (ext.hst_paths
        _).1 w).mp (rect.hL_sub w hL')).1)
  have hlt_off_sides_X : ∀ (k : Fin (8 * n)) (t : ℕ) (ht : t < bx k),
      ∀ u ∈ [rect.x1] ++ [rect.xR] ++ rect.inR ++ [rect.yR] ++ [rect.y1] ++ rect.inL,
      (radX k).verts[t]'(by have := hbx k; omega) ≠ rc.emb.vEmb u := by
    intro k t ht u hu heq
    have hmem_k : (radX k).verts[t]'(by have := hbx k; omega) ∈ (P_paths (sel k)).verts := by
      obtain ⟨hqm, hqe⟩ := (ext.hcrop_P (sel k)).2.1 t (le_of_lt
          ht); exact hqe ▸ List.getElem_mem hqm
    have hself : ∀ (k' : Fin (8 * n)), k' = k → rc.emb.vEmb u ∈ (rc.emb.pushPath (st.rails
        k')).verts → False := by
      intro k' hk' hup; subst hk'
      have h1 := hbx_disj_self k' ((radX k').verts[t]'(by have := hbx k'; omega))
        ((Path.mem_subpath_verts_iff (Nat.zero_le _) (Nat.lt_of_succ_lt (hbx k')) _).mpr ⟨t,
            Nat.zero_le t, le_of_lt ht, by have := hbx k'; omega, rfl⟩)
        (heq.symm ▸ hup)
      have := (List.Nodup.getElem_inj_iff (hRadX₀_orth (sel k')).1.1.2.1).mp h1; omega
    rcases hsides_push u hu with h1 | hR'
    · by_cases hk : k = ⟨1, by omega⟩
      · exact hself _ hk.symm h1
      · exact Set.disjoint_left.mp (hP_disj (sel k) (sel ⟨1, by omega⟩) (fun h => hk
          (ext.hsel_mono.injective h))) hmem_k (heq ▸ hpush_in_P _ _ h1)
    · by_cases hk : k = ⟨8 * n - 2, by omega⟩
      · exact hself _ hk.symm hR'
      · exact Set.disjoint_left.mp (hP_disj (sel k) (sel ⟨8 * n - 2, by omega⟩) (fun h => hk
          (ext.hsel_mono.injective h))) hmem_k (heq ▸ hpush_in_P _ _ hR')
  have hlt_off_sides_Y : ∀ (k : Fin (8 * n)) (t : ℕ) (ht : t < by_ k),
      ∀ u ∈ [rect.x1] ++ [rect.xR] ++ rect.inR ++ [rect.yR] ++ [rect.y1] ++ rect.inL,
      (radY k).verts[t]'(by have := hby k; omega) ≠ rc.emb.vEmb u := by
    intro k t ht u hu heq
    have hmem_k : (radY k).verts[t]'(by have := hby k; omega) ∈ (P_paths (sel k)).verts := by
      obtain ⟨hqm, hqe⟩ := (ext.hcrop_P (sel k)).2.2.1 t (le_of_lt ht)
      exact hqe ▸ List.getElem_mem (by have := (ext.hcrop_P (sel k)).1; omega)
    have hself : ∀ (k' : Fin (8 * n)), k' = k → rc.emb.vEmb u ∈ (rc.emb.pushPath (st.rails
        k')).verts → False := by
      intro k' hk' hup; subst hk'
      have h1 := hby_disj_self k' ((radY k').verts[t]'(by have := hby k'; omega))
        ((Path.mem_subpath_verts_iff (Nat.zero_le _) (Nat.lt_of_succ_lt (hby k')) _).mpr ⟨t,
            Nat.zero_le t, le_of_lt ht, by have := hby k'; omega, rfl⟩)
        (heq.symm ▸ hup)
      have := (List.Nodup.getElem_inj_iff (hRadY₀_orth (sel k')).1.1.2.1).mp h1; omega
    rcases hsides_push u hu with h1 | hR'
    · by_cases hk : k = ⟨1, by omega⟩
      · exact hself _ hk.symm h1
      · exact Set.disjoint_left.mp (hP_disj (sel k) (sel ⟨1, by omega⟩) (fun h => hk
          (ext.hsel_mono.injective h))) hmem_k (heq ▸ hpush_in_P _ _ h1)
    · by_cases hk : k = ⟨8 * n - 2, by omega⟩
      · exact hself _ hk.symm hR'
      · exact Set.disjoint_left.mp (hP_disj (sel k) (sel ⟨8 * n - 2, by omega⟩) (fun h => hk
          (ext.hsel_mono.injective h))) hmem_k (heq ▸ hpush_in_P _ _ hR')
  have hinX_V : ∀ v ∈ rect.inX.map rc.emb.vEmb, v ∈ rc.emb.vEmb '' rect.V_rect := fun v hv => by
    obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hv
    have hm' : some u ∈ rect.M_rect.faceLabs rect.f_rect := by rw [rect.hf_labs];
                                                               apply List.mem_map_of_mem; simp [hu]
    simp only [NodeMap.faceLabs, List.mem_map] at hm'; obtain ⟨z, _, hz⟩ := hm'; exact ⟨u,
        rect.hnodes_sub u ⟨z, hz⟩, rfl⟩
  have hinY_V : ∀ v ∈ rect.inY.map rc.emb.vEmb, v ∈ rc.emb.vEmb '' rect.V_rect := fun v hv => by
    obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hv
    have hm' : some u ∈ rect.M_rect.faceLabs rect.f_rect := by rw [rect.hf_labs];
                                                               apply List.mem_map_of_mem; simp [hu]
    simp only [NodeMap.faceLabs, List.mem_map] at hm'; obtain ⟨z, _, hz⟩ := hm'; exact ⟨u,
        rect.hnodes_sub u ⟨z, hz⟩, rfl⟩
  have hrad_noZ_X : ∀ (k : Fin (8 * n)) (t : ℕ) (ht : t ≤ bx k),
      (radX k).verts[t]'(by have := hbx k; omega) ∉ ext.Z_g.image rc.emb.vEmb := fun k =>
    rad_prefix_miss_Z1 T hR hCyl arcChoice hs hN (Fin.mk_lt_mk.mpr (by simp [Wall.lemma106L]; omega))
      (fun z hz => (hZ1_miss_rpen z hz).2) (hRadX₀_orth (sel k)) (Nat.lt_of_succ_lt (hbx
          k)) (ext.hbX0_Cg (sel k))
  have hrad_noZ_Y : ∀ (k : Fin (8 * n)) (t : ℕ) (ht : t ≤ by_ k),
      (radY k).verts[t]'(by have := hby k; omega) ∉ ext.Z_g.image rc.emb.vEmb := fun k =>
    rad_prefix_miss_Z1 T hR hCyl arcChoice hs hN (Fin.mk_lt_mk.mpr (by simp [Wall.lemma106L]; omega))
      (fun z hz => (hZ1_miss_rpen z hz).2) (hRadY₀_orth (sel k)) (Nat.lt_of_succ_lt (hby
          k)) (ext.hbY0_Cg (sel k))
  have hbx_E : ∀ k : Fin (8 * n), 2 ≤ k.1 → k.1 ≤ 8 * n - 3 →
      ∀ e ∈ ((radX k).subpath 0 (bx k)).edges, e ∈ (T.outerSubgraph arcChoice
          rc.Γ_g).edges ∨ e ∈ rc.emb.eEmb '' rect.E_rect := fun k hk1 hk2 =>
    rad_prefix_edges_in_mixed T hR hCyl arcChoice hs hN rc rect (hRadX₀_orth (sel
        k)) (Nat.lt_of_succ_lt (hbx k))
      (hrad_noZ_X k) (hlt_off_sides_X k) (fun t ht hvΩ => hinX_V _ (hbx_Ω_inX k hk1 hk2 _
        ((Path.mem_subpath_verts_iff (Nat.zero_le _) (Nat.lt_of_succ_lt (hbx k)) _).mpr ⟨t,
            Nat.zero_le t, le_of_lt ht, by have := hbx k; omega, rfl⟩) hvΩ))
  have hby_E : ∀ k : Fin (8 * n), 2 ≤ k.1 → k.1 ≤ 8 * n - 3 →
      ∀ e ∈ ((radY k).subpath 0 (by_ k)).edges, e ∈ (T.outerSubgraph arcChoice
          rc.Γ_g).edges ∨ e ∈ rc.emb.eEmb '' rect.E_rect := fun k hk1 hk2 =>
    rad_prefix_edges_in_mixed T hR hCyl arcChoice hs hN rc rect (hRadY₀_orth (sel
        k)) (Nat.lt_of_succ_lt (hby k))
      (hrad_noZ_Y k) (hlt_off_sides_Y k) (fun t ht hvΩ => hinY_V _ (hby_Ω_inY k hk1 hk2 _
        ((Path.mem_subpath_verts_iff (Nat.zero_le _) (Nat.lt_of_succ_lt (hby k)) _).mpr ⟨t,
            Nat.zero_le t, le_of_lt ht, by have := hby k; omega, rfl⟩) hvΩ))
  -- Gap radial contacts, guard avoidance of `rect`, and middle-path facts:
  have hG1_mem_inG1 : ∀ j : Fin g1, ∀ v ∈ (radG1
      j).verts, v ∈ rc.Ω_g → v ∈ inG1 := fun j v hvR hvΩ =>
    hLΩ_inG1 v hvΩ
      (hLΩ_lt_of_K (t₁ := iX0 (sel ⟨8 * n - 2, by omega⟩)) (t₂ := iG1 j)
        (hsel_pos ⟨8 * n - 2, by omega⟩ (by dsimp; omega))
        (Fin.mk_lt_mk.mpr (by have := (sel ⟨8 * n - 2, by omega⟩).2; omega))
        hxR_mem_R hxR_Ω (by rw [hRa_G1]; exact hvR) hvΩ)
      (hLΩ_lt_of_K (t₁ := iG1 j) (t₂ := iY0 (sel ⟨1, by omega⟩))
        (Fin.mk_lt_mk.mpr (by dsimp [iX0, iG1]; omega))
        (Fin.mk_lt_mk.mpr (by have := j.2; omega))
        (by rw [hRa_G1]; exact hvR) hvΩ hy1_mem_R hy1_Ω)
  have hG2_mem_inG2 : ∀ j : Fin g2, ∀ v ∈ (radG2
      j).verts, v ∈ rc.Ω_g → v ∈ inG2 := fun j v hvR hvΩ =>
    hLΩ_inG2 v hvΩ (Or.inl (hLΩ_lt_of_K (t₁ := iY0 (sel ⟨8 * n - 2, by omega⟩)) (t₂ := iG2 j)
      (Fin.mk_lt_mk.mpr (by dsimp [iX0, iY0]; omega))
      (Fin.mk_lt_mk.mpr (by have := (sel ⟨8 * n - 2, by omega⟩).2; omega)) hyR_mem_R hyR_Ω
      (by rw [hRa_G2]; exact hvR) hvΩ))
  have hrect_E_ends : ∀ e0 ∈ rect.E_rect, ∃ h : e0 < rc.S_g.graph.m,
      (rc.S_g.graph.edge ⟨e0, h⟩).1 ∈ rect.V_rect ∧ (rc.S_g.graph.edge ⟨e0,
          h⟩).2 ∈ rect.V_rect := by
    intro e0 he0
    obtain ⟨ci, hci, _⟩ := rect.hcells_cov e0 he0
    obtain ⟨hlt, _, h1, h2⟩ := rect.hcells_edges _ (List.getElem_mem ci.2) e0 hci
    have hV := (rect.hcells_props _ (List.getElem_mem ci.2)).2.2.1
    exact ⟨hlt, hV _ h1, hV _ h2⟩
  have hfull_miss_Z1 : ∀ k : Fin (8 * n), ∀ v ∈ (P_paths (sel
      k)).verts, v ∉ ext.Z_g.image rc.emb.vEmb := by
    intro k v hv; have hv' := (hfull_verts k v).mpr hv
    simp only [Path.append, Path.reverse, List.mem_append] at hv'
    rcases hv' with (h1 | h2) | h3
    · obtain ⟨q, _, hq2, _, rfl⟩ := (Path.mem_subpath_verts_iff (Nat.zero_le _) (Nat.lt_of_succ_lt
        (hbx k)) v).mp h1
      exact hrad_noZ_X k q hq2
    · obtain ⟨u, hu, rfl⟩ := List.mem_map.mp (List.mem_of_mem_tail h2)
      intro hmem
      obtain ⟨u', hu', heq⟩ := Finset.mem_image.mp hmem
      have hu_eq : u' = u := rc.emb.hv_inj (ext.hZg_props u' hu').1 (st.hV_sub (st.hrails_V k u
          hu)).1 heq
      exact (st.hV_sub (st.hrails_V k u hu)).2 (hu_eq ▸ hu')
    · obtain ⟨q, _, hq2, _, rfl⟩ := (Path.mem_subpath_verts_iff (Nat.zero_le _) (Nat.lt_of_succ_lt
        (hby k)) v).mp (List.mem_reverse.mp (List.mem_of_mem_tail h3))
      exact hrad_noZ_Y k q hq2
  have hmid_verts_or : ∀ m : Fin n, ∀ v ∈ (P_paths (sel ⟨3 * n + 4 + m.1, by omega⟩)).verts,
      v ∈ (T.outerSubgraph arcChoice rc.Γ_g).verts ∨ v ∈ rc.emb.vEmb '' rect.V_rect := by
    intro m v hv
    let km : Fin (8 * n) := ⟨3 * n + 4 + m.1, by omega⟩
    have hkm1 : 2 ≤ km.1 := by dsimp [km]; omega
    have hkm2 : km.1 ≤ 8 * n - 3 := by dsimp [km]; have := m.2; omega
    have hv' := (hfull_verts km v).mpr hv
    simp only [Path.append, Path.reverse, List.mem_append] at hv'
    have hpath_or : ∀ (P : Path), P.IsPathIn S.graph {w | w < S.graph.n} {e | e < S.graph.m} →
        (∀ e ∈ P.edges, e ∈ (T.outerSubgraph arcChoice rc.Γ_g).edges ∨ e ∈ rc.emb.eEmb ''
            rect.E_rect) →
        P.first ∈ (T.outerSubgraph arcChoice rc.Γ_g).verts →
        ∀ w ∈ P.verts, w ∈ (T.outerSubgraph arcChoice
            rc.Γ_g).verts ∨ w ∈ rc.emb.vEmb '' rect.V_rect := by
      intro P hP hPE hPf w hw
      obtain ⟨q, hq, rfl⟩ := List.mem_iff_getElem.mp hw
      by_cases hq0 : q = 0
      · subst hq0; left
        have h0 : P.verts[0]'hq = P.first := by unfold Path.first; rw [List.headD_eq_head?,
                                                  List.head?_eq_getElem?, List.getElem?_eq_getElem
                                                  hq]; rfl
        rwa [h0]
      · have he_lt : q - 1 < P.edges.length := by have := hP.2.2.1; omega
        obtain ⟨hem, _, hJ⟩ := hP.2.2.2.2 ⟨q - 1, he_lt⟩
        have hq1 : q - 1 + 1 = q := by omega
        rw [List.getD_eq_getElem _ _ (by omega : q - 1 < P.verts.length), hq1, List.getD_eq_getElem
            _ _ hq] at hJ
        rcases hPE _ (List.getElem_mem he_lt) with heO | ⟨e0, he0, he_eq⟩
        · left; obtain ⟨_, h1, h2⟩ := hO_sub.2 _ heO
          rcases hJ with ⟨_, h2'⟩ | ⟨h1', _⟩; exact h2' ▸ h2; exact h1' ▸ h1
        · right; obtain ⟨he0_lt, h1R, h2R⟩ := hrect_E_ends e0 he0
          have hends := rc.emb.he_ends e0 he0_lt
          have hfin : (⟨rc.emb.eEmb e0, rc.emb.he_lt e0 he0_lt⟩ : Fin
              S.graph.m) = ⟨P.edges[q - 1]'he_lt, hem⟩ := Fin.ext he_eq
          rw [hfin] at hends
          rcases hJ with ⟨_, h2'⟩ | ⟨h1', _⟩
          · exact ⟨_, h2R, (congrArg Prod.snd hends).symm.trans h2'⟩
          · exact ⟨_, h1R, (congrArg Prod.fst hends).symm.trans h1'⟩
    have hsites_O := hpart_g.2.2.2.2.2.2.1
    rcases hv' with (h1 | h2) | h3
    · exact hpath_or ((radX km).subpath 0 (bx km))
        (Path.subpath_isPathIn (hRadX₀_orth (sel km)).1.1 (Nat.zero_le _) (Nat.lt_of_succ_lt (hbx
            km)))
        (hbx_E km hkm1 hkm2)
        (by rw [Path.subpath_first (Nat.zero_le _) (Nat.lt_of_succ_lt (hbx km))]
            have hp := List.length_pos_of_ne_nil (hRadX₀_orth (sel km)).1.1.1
            have h0 : (radX km).verts[0]'hp = (radX km).first := by unfold Path.first;
                                                                    rw [List.headD_eq_head?,
                                                                      List.head?_eq_getElem?,
                                                                      List.getElem?_eq_getElem hp];
                                                                    rfl
            rw [h0]; exact hsites_O _ (hRadX₀_orth (sel km)).1.2.1) v h1
    · right; obtain ⟨u, hu, rfl⟩ := List.mem_map.mp (List.mem_of_mem_tail h2)
      exact ⟨u, rect.hrails_V km hkm1 hkm2 u hu, rfl⟩
    · exact hpath_or ((radY km).subpath 0 (by_ km))
        (Path.subpath_isPathIn (hRadY₀_orth (sel km)).1.1 (Nat.zero_le _) (Nat.lt_of_succ_lt (hby
            km)))
        (hby_E km hkm1 hkm2)
        (by rw [Path.subpath_first (Nat.zero_le _) (Nat.lt_of_succ_lt (hby km))]
            have hp := List.length_pos_of_ne_nil (hRadY₀_orth (sel km)).1.1.1
            have h0 : (radY km).verts[0]'hp = (radY km).first := by unfold Path.first;
                                                                    rw [List.headD_eq_head?,
                                                                      List.head?_eq_getElem?,
                                                                      List.getElem?_eq_getElem hp];
                                                                    rfl
            rw [h0]; exact hsites_O _ (hRadY₀_orth (sel km)).1.2.1) v (List.mem_reverse.mp
                (List.mem_of_mem_tail h3))
  exact ⟨{
    rect := rect, inG1 := inG1, inG2 := inG2, shift := shift, hrot := hrot
    hG1_mem_inG1 := hG1_mem_inG1, hG2_mem_inG2 := hG2_mem_inG2
    hZ1_card := hZ1_card, hZ1_sub := hZ1_sub, hZ1_miss_Og := hZ1_miss_Og
    hZ1_miss_rpen := hZ1_miss_rpen, hbx_Ω_inX := hbx_Ω_inX, hby_Ω_inY := hby_Ω_inY
    hfull_verts := hfull_verts, hbx_disj_self := hbx_disj_self, hby_disj_self := hby_disj_self
    hbx_E := hbx_E, hby_E := hby_E, hrad_noZ_X := hrad_noZ_X, hrad_noZ_Y := hrad_noZ_Y
    hfull_miss_Z1 := hfull_miss_Z1, hmid_verts_or := hmid_verts_or }, rfl⟩


/-- **The rectangle of a crosscap strip and the facts on its radial paths exist.** The planar
`cutDrawnStripToRect` cuts the strip to a rectangle, and `letterCross_rectPrep_of_rect` gives the
rest. -/
theorem letterCross_rectPrep {S : Society} {R : Rendition} (T : TracedMap S R)
    (hR : R.IsRendition S) (hCyl : R.IsCylindrical) (arcChoice : Fin R.cells.length → Bool)
    {s p n c : ℕ} (hn : 10 ≤ n) (hs : 0 < s) {C : Fin s → Cycle} (hN : T.IsNest hR C)
    (hc_room : c + wallBandStepD p * n < s)
    {mP g1 g2 kR : ℕ} (P_paths : Fin mP → Path) (radX₀ radY₀ : Fin mP → Path)
    (radG1 : Fin g1 → Path) (radG2 : Fin g2 → Path)
    (hRadX₀_orth : ∀ i : Fin mP, T.IsOrthogonal arcChoice hs
      (fun m => T.fullTrace hR (hN.grounded m) (hN.avoids_center m)) C (radX₀ i))
    (hRadY₀_orth : ∀ i : Fin mP, T.IsOrthogonal arcChoice hs
      (fun m => T.fullTrace hR (hN.grounded m) (hN.avoids_center m)) C (radY₀ i))
    (hAll_disj :
      let all : List Path := List.ofFn radX₀ ++ List.ofFn radG1 ++ List.ofFn radY₀ ++
        List.ofFn radG2
      ∀ a b : Fin all.length, a ≠ b → Disjoint {v | v ∈ all[a].verts} {v | v ∈ all[b].verts})
    (L_crop : List Path) (R_crop : Fin kR → Path)
    (hL_path : ∀ q ∈ L_crop, q.IsPathIn S.graph {v | v < S.graph.n} {e | e < S.graph.m})
    (hP_in_crop : ∀ i : Fin mP, P_paths i ∈ L_crop ∧
      ∃ a b : Fin kR, a ≠ b ∧ R_crop a = radX₀ i ∧ R_crop b = radY₀ i ∧
        (P_paths i).first = (radX₀ i).first ∧ (P_paths i).last = (radY₀ i).first)
    (hP_disj : ∀ i j : Fin mP, i ≠ j →
      Disjoint {v | v ∈ (P_paths i).verts} {v | v ∈ (P_paths j).verts})
    (ext : LetterCrossExtract T hR arcChoice hn hs hN hc_room P_paths radX₀ radY₀ radG1 radG2) :
    Nonempty (LetterCrossPrep T hR arcChoice hn hs hN hc_room P_paths radX₀ radY₀ radG1 radG2
      ext) := by
  obtain ⟨rect⟩ := cutDrawnStripToRect ext.rc.hS_g (bandStep_8n_ge4 hn) ext.st ext.hst_paths
    ext.hst_proper ext.hst_disj
  obtain ⟨prep, -⟩ := letterCross_rectPrep_of_rect T hR hCyl arcChoice hn hs hN hc_room P_paths
    radX₀ radY₀ radG1 radG2 hRadX₀_orth hRadY₀_orth hAll_disj L_crop R_crop hL_path hP_in_crop
    hP_disj ext rect
  exact ⟨prep⟩
end

end MinorDecomp
