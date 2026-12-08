module

public import MinorDecomp.Nest.Lemma107LetterCrop
import Mathlib.Data.List.GetD
import Mathlib.Data.List.OfFn
import Mathlib.Data.List.Rotate
import MinorDecomp.Wram.FastArithHook

/-!
# The rectangle of a crosscap strip and the split of `Ω_g`

Lemma 10.7 (`lem:band-step`) of M. Hajiaghayi and M. JafariRaviz, *Graph Minor
Decomposition in Almost-Linear Time* (version of November 27, 2026) keeps the part of each strip
between paths `1` and `8n - 2` (0-indexed), the rectangle. `cutDrawnStripToRect` cuts it from any
drawn strip. Its boundary reads `x1, inX, xR` on the `X` boundary, the inner vertices of path
`8n - 2`, then `yR, inY, y1` on the `Y` boundary, then the inner vertices of path `1`.

For a crosscap the `Y` boundary comes in the same order as `X` around `C_g`. So the cycle `Ω_g`,
turned to start at `x1`, reads `x1, inX, xR`, the first gap, `y1, inY` backwards, `yR`, the second
gap (`letterCross_rectGeometry`). This is the crosscap form of the planar rectangle geometry, where
`Y` comes backwards.
-/

namespace MinorDecomp

public section

/-- A run of a list is an infix of it. -/
theorem letter_subSlice_infix (l : List ℕ) (lo hi : ℕ) : Wall.subSlice l lo hi <:+: l :=
  List.infix_iff_prefix_suffix.mpr ⟨_, List.take_prefix _ _, List.drop_suffix _ _⟩

/-- **The split of `Ω_g` around the rectangle of a crosscap strip.** Turned to start at `x1`, the
cycle `Ω_g` is `x1, inX, xR`, the first gap `inG1`, `y1, inY` backwards, `yR`, the second gap
`inG2`. Each vertex of `Ω_g` strictly inside one of these runs lies in it. -/
theorem letterCross_rectGeometry {S : Society} {R : Rendition} (T : TracedMap S R)
    (hR : R.IsRendition S) (arcChoice : Fin R.cells.length → Bool)
    {s p n c : ℕ} (hn : 10 ≤ n) (hs : 0 < s) {C : Fin s → Cycle} (hN : T.IsNest hR C)
    (hc_room : c + wallBandStepD p * n < s)
    {mP g1 g2 : ℕ} {P_paths : Fin mP → Path} {radX₀ radY₀ : Fin mP → Path}
    {radG1 : Fin g1 → Path} {radG2 : Fin g2 → Path}
    (ext : LetterCrossExtract T hR arcChoice hn hs hN hc_room P_paths radX₀ radY₀ radG1 radG2)
    (rect : RetainedRectData ext.rc.S_g ext.Z_g (8 * n) (bandStep_8n_ge4 hn) ext.st) :
    let L_Ω := ext.rc.Ω_g.rotate (ext.rc.Ω_g.idxOf ext.x0_v)
    let A_rect := ([rect.x1] ++ rect.inX ++ [rect.xR]).map ext.rc.emb.vEmb
    let B_rect := ([rect.y1] ++ rect.inY.reverse ++ [rect.yR]).map ext.rc.emb.vEmb
    let a0 := L_Ω.idxOf (ext.rc.emb.vEmb rect.x1)
    let a1 := L_Ω.idxOf (ext.rc.emb.vEmb rect.xR)
    let b0 := L_Ω.idxOf (ext.rc.emb.vEmb rect.y1)
    let b1 := L_Ω.idxOf (ext.rc.emb.vEmb rect.yR)
    let inG1 := (L_Ω.drop (a0 + A_rect.length)).take (b0 - (a0 + A_rect.length))
    let inG2 := L_Ω.drop (b0 + B_rect.length) ++ L_Ω.take a0
    let shift := ext.rc.Ω_g.idxOf ext.x0_v + a0
    Wall.IsSegmentList ext.rc.S_g.sites ext.st.Y'.reverse ∧
    A_rect.Sublist ext.X_g ∧ B_rect.Sublist ext.Y_g ∧
    a0 ≤ a1 ∧ a1 < b0 ∧ b0 ≤ b1 ∧ b1 < L_Ω.length ∧
    ext.rc.Ω_g.rotate shift =
      [ext.rc.emb.vEmb rect.x1] ++ rect.inX.map ext.rc.emb.vEmb ++ [ext.rc.emb.vEmb rect.xR] ++
        inG1 ++ [ext.rc.emb.vEmb rect.y1] ++ rect.inY.reverse.map ext.rc.emb.vEmb ++
        [ext.rc.emb.vEmb rect.yR] ++ inG2 ∧
    (∀ v ∈ ext.rc.Ω_g, a0 < L_Ω.idxOf v → L_Ω.idxOf v < a1 →
      v ∈ rect.inX.map ext.rc.emb.vEmb) ∧
    (∀ v ∈ ext.rc.Ω_g, b0 < L_Ω.idxOf v → L_Ω.idxOf v < b1 →
      v ∈ rect.inY.map ext.rc.emb.vEmb) ∧
    (∀ v ∈ ext.rc.Ω_g, a1 < L_Ω.idxOf v → L_Ω.idxOf v < b0 → v ∈ inG1) ∧
    (∀ v ∈ ext.rc.Ω_g, (b1 < L_Ω.idxOf v ∨ L_Ω.idxOf v < a0) → v ∈ inG2) := by
  intro L_Ω A_rect B_rect a0 a1 b0 b1 inG1 inG2 shift
  have hLΩ_nd : L_Ω.Nodup := List.nodup_rotate.mpr ext.rc.hΩ_nd
  have hLΩ_mem : ∀ v, v ∈ L_Ω ↔ v ∈ ext.rc.Ω_g := fun _ => List.mem_rotate
  -- A segment of the society vertices of `S_g`, pushed to `S`, is a segment of `L_Ω`.
  have hseg_map : ∀ {S_l : List ℕ}, Wall.IsSegmentList ext.rc.S_g.sites S_l →
      Wall.IsSegmentList L_Ω (S_l.map ext.rc.emb.vEmb) := by
    intro S_l hS_l
    have h1 : Wall.IsSegmentList ext.rc.Ω_g (S_l.map ext.rc.emb.vEmb) := by
      obtain ⟨r, hr⟩ := hS_l
      refine ⟨r, ?_⟩
      have h := hr.map ext.rc.emb.vEmb
      rw [List.map_rotate, ext.rc.emb.hsites] at h
      exact h
    exact letterSeg_rotate h1 _
  -- The boundary `Y'` of the strip, read backwards, is a segment.
  have hY'_rev_sub : ext.st.Y'.reverse.Sublist (ext.Y_g.map ext.rc.vInv) := by
    have h := List.reverse_sublist.mpr ext.hY'_sub_Y
    rwa [List.reverse_reverse] at h
  have hY'_len : 3 ≤ ext.st.Y'.reverse.length := by
    have h := ext.st.hY'_sub.length_le
    simp only [List.length_reverse, List.length_ofFn] at h ⊢
    omega
  have hY'_seg_rev : Wall.IsSegmentList ext.rc.S_g.sites ext.st.Y'.reverse :=
    segment_forward_of_sublist_forward ext.rc.hS_g.2.1 ext.hY_seg hY'_rev_sub hY'_len
      (ext.st.hY'_seg.symm.imp_right (by rw [List.reverse_reverse]; exact id))
  have hx1_lt_xR : ext.st.X'.idxOf rect.x1 < ext.st.X'.idxOf rect.xR ∧
      ext.st.X'.idxOf rect.xR < ext.st.X'.length := by
    have h1 := Wall.sublist_idxOf_lt ext.st.hX'_sub ext.st.hX'_nd (i := 1) (j := 8 * n - 2)
      (by simp; omega) (by simp; omega) (by omega)
    simp only [List.getElem_ofFn, ← rect.hx1, ← rect.hxR] at h1
    exact ⟨h1, List.idxOf_lt_length_iff.mpr
      (ext.st.hX'_sub.subset (List.mem_ofFn.mpr ⟨⟨8 * n - 2, by omega⟩, rect.hxR.symm⟩))⟩
  have hyR_lt_y1 : ext.st.Y'.idxOf rect.yR < ext.st.Y'.idxOf rect.y1 ∧
      ext.st.Y'.idxOf rect.y1 < ext.st.Y'.length := by
    have h1 := Wall.sublist_idxOf_lt ext.st.hY'_sub ext.st.hY'_nd (i := 1) (j := 8 * n - 2)
      (by simp; omega) (by simp; omega) (by omega)
    have he1 : (List.ofFn fun i : Fin (8 * n) => (ext.st.rails i).last).reverse[1]'(by
        simp; omega) = rect.yR := by
      rw [List.getElem_reverse]; simp only [List.length_ofFn, List.getElem_ofFn]
      rw [show (⟨8 * n - 1 - 1, by omega⟩ : Fin (8 * n)) = ⟨8 * n - 2, by omega⟩ from
        Fin.ext (by dsimp; omega)]
      exact rect.hyR.symm
    have he2 : (List.ofFn fun i : Fin (8 * n) => (ext.st.rails i).last).reverse[8 * n - 2]'(by
        simp; omega) = rect.y1 := by
      rw [List.getElem_reverse]; simp only [List.length_ofFn, List.getElem_ofFn]
      rw [show (⟨8 * n - 1 - (8 * n - 2), by omega⟩ : Fin (8 * n)) = ⟨1, by omega⟩ from
        Fin.ext (by dsimp; omega)]
      exact rect.hy1.symm
    rw [he1, he2] at h1
    exact ⟨h1, List.idxOf_lt_length_iff.mpr (ext.st.hY'_sub.subset
      (List.mem_reverse.mpr (List.mem_ofFn.mpr ⟨⟨1, by omega⟩, rect.hy1.symm⟩)))⟩
  -- The two sides of the rectangle on the boundaries are segments of `S_g`.
  have hA_seg_sub : Wall.IsSegmentList ext.rc.S_g.sites ([rect.x1] ++ rect.inX ++ [rect.xR]) := by
    rw [← rect.hX_slice]
    exact letterSeg_of_infix ext.st.hX'_seg (letter_subSlice_infix _ _ _)
  have hA_sub_X' : ([rect.x1] ++ rect.inX ++ [rect.xR]).Sublist ext.st.X' := by
    rw [← rect.hX_slice]; exact (letter_subSlice_infix _ _ _).sublist
  have hBrev : ([rect.yR] ++ rect.inY ++ [rect.y1]).reverse =
      [rect.y1] ++ rect.inY.reverse ++ [rect.yR] := by simp
  have hB_seg_sub : Wall.IsSegmentList ext.rc.S_g.sites
      ([rect.y1] ++ rect.inY.reverse ++ [rect.yR]) := by
    rw [← hBrev, ← rect.hY_slice]
    exact letterSeg_of_infix hY'_seg_rev
      (List.reverse_infix.mpr (letter_subSlice_infix _ _ _))
  have hB_sub_Y' : ([rect.y1] ++ rect.inY.reverse ++ [rect.yR]).Sublist ext.st.Y'.reverse := by
    rw [← hBrev, ← rect.hY_slice]
    exact List.reverse_sublist.mpr (letter_subSlice_infix _ _ _).sublist
  have hXg_Ω : ∀ w ∈ ext.X_g, w ∈ ext.rc.Ω_g := fun w hw => by
    rw [ext.hXg_eq] at hw; exact (hLΩ_mem w).mp (List.mem_of_mem_take hw)
  have hYg_Ω : ∀ w ∈ ext.Y_g, w ∈ ext.rc.Ω_g := fun w hw => by
    rw [ext.hYg_eq] at hw; exact (hLΩ_mem w).mp (List.mem_of_mem_drop (List.mem_of_mem_take hw))
  have hmap_inv_emb : ∀ (S_g : List ℕ), (∀ w ∈ S_g, w ∈ ext.rc.Ω_g) →
      (S_g.map ext.rc.vInv).map ext.rc.emb.vEmb = S_g := by
    intro S_g hSΩ; rw [List.map_map]; apply List.ext_getElem (by simp)
    intro k hk1 hk2; simp only [List.getElem_map, Function.comp_apply]
    have hm : S_g[k]'hk2 ∈ ext.rc.S_g.sites.map ext.rc.emb.vEmb :=
      ext.rc.emb.hsites.symm ▸ hSΩ _ (List.getElem_mem hk2)
    obtain ⟨w, hw, hwe⟩ := List.mem_map.mp hm
    exact (ext.rc.hv_right _ ((ext.rc.emb.hv_img _).mpr ⟨w, ext.rc.hS_g.2.2 w hw, hwe⟩)).1
  have hA_sub_Xg : A_rect.Sublist ext.X_g :=
    hmap_inv_emb ext.X_g hXg_Ω ▸ (hA_sub_X'.trans ext.hX'_sub_X).map ext.rc.emb.vEmb
  have hB_sub_Yg : B_rect.Sublist ext.Y_g :=
    hmap_inv_emb ext.Y_g hYg_Ω ▸ (hB_sub_Y'.trans hY'_rev_sub).map ext.rc.emb.vEmb
  have hA_sub_LΩ : A_rect.Sublist L_Ω :=
    hA_sub_Xg.trans ((List.sublist_append_left _ _).trans ext.hXY_sub_LΩ)
  have hB_sub_LΩ : B_rect.Sublist L_Ω :=
    hB_sub_Yg.trans ((List.sublist_append_right _ _).trans ext.hXY_sub_LΩ)
  obtain ⟨ha0_le, ha1_lt, ha_len, hA_slice_eq⟩ :=
    segment_sublist_is_slice hLΩ_nd hA_sub_LΩ (hseg_map hA_seg_sub) (by simp [A_rect])
  obtain ⟨hb0_le, hb1_lt, hb_len, hB_slice_eq⟩ :=
    segment_sublist_is_slice hLΩ_nd hB_sub_LΩ (hseg_map hB_seg_sub) (by simp [B_rect])
  have hA0_eq : A_rect[0]'(by simp [A_rect]) = ext.rc.emb.vEmb rect.x1 := by simp [A_rect]
  have hAl_eq : A_rect[A_rect.length - 1]'(by simp [A_rect]) = ext.rc.emb.vEmb rect.xR := by
    simp only [A_rect, List.map_append, List.map_cons, List.map_nil]
    rw [List.getElem_append_right (by simp)]; simp
  have hB0_eq : B_rect[0]'(by simp [B_rect]) = ext.rc.emb.vEmb rect.y1 := by simp [B_rect]
  have hBl_eq : B_rect[B_rect.length - 1]'(by simp [B_rect]) = ext.rc.emb.vEmb rect.yR := by
    simp only [B_rect, List.map_append, List.map_cons, List.map_nil]
    rw [List.getElem_append_right (by simp)]; simp
  rw [hA0_eq, hAl_eq] at ha0_le ha_len; rw [hAl_eq] at ha1_lt; rw [hA0_eq] at hA_slice_eq
  rw [hB0_eq, hBl_eq] at hb0_le hb_len; rw [hBl_eq] at hb1_lt; rw [hB0_eq] at hB_slice_eq
  -- The `X` side ends before the `Y` side starts.
  have ha1_lt_b0 : a1 < b0 := by
    have h1 : ext.rc.emb.vEmb rect.xR ∈ ext.X_g := hA_sub_Xg.subset (by simp [A_rect])
    have h2 : ext.rc.emb.vEmb rect.y1 ∈ ext.Y_g := hB_sub_Yg.subset (by simp [B_rect])
    have hidx := ext.hidx_xy
    have hLdef : ext.rc.Ω_g.rotate (ext.rc.Ω_g.idxOf ext.x0_v) = L_Ω := rfl
    rw [ext.hXg_eq] at h1; rw [ext.hYg_eq] at h2
    rw [hLdef] at h1 h2 hidx
    obtain ⟨k1, hk1, hg1⟩ := List.mem_iff_getElem.mp h1
    obtain ⟨k2, hk2, hg2⟩ := List.mem_iff_getElem.mp h2
    simp only [List.length_take, Nat.lt_min, List.getElem_take] at hk1 hg1
    simp only [List.length_take, List.length_drop, Nat.lt_min, List.getElem_take,
      List.getElem_drop] at hk2 hg2
    have hia1 : a1 = k1 := by
      dsimp only [a1]; rw [← hg1]; exact List.Nodup.idxOf_getElem hLΩ_nd k1 hk1.2
    have hib0 : b0 = L_Ω.idxOf ((radY₀ ⟨0, ext.hmP_pos⟩).verts[ext.bY0 ⟨0, ext.hmP_pos⟩]'(
        Nat.lt_of_succ_lt (ext.hbY0 _))) + k2 := by
      dsimp only [b0]; rw [← hg2]; exact List.Nodup.idxOf_getElem hLΩ_nd _ (by have := hk2.2; omega)
    have hk1_le := hk1.1
    have hx := hidx.1
    omega
  obtain ⟨hLΩ_rot, hinG1_of_idx, hinG2_of_idx⟩ :=
    rotate_split_two_slices (L := L_Ω) (a0 := a0) (la := A_rect.length) (b0 := b0)
      (lb := B_rect.length) (by omega) (by omega)
  have hrot : ext.rc.Ω_g.rotate shift =
      [ext.rc.emb.vEmb rect.x1] ++ rect.inX.map ext.rc.emb.vEmb ++ [ext.rc.emb.vEmb rect.xR] ++
        inG1 ++ [ext.rc.emb.vEmb rect.y1] ++ rect.inY.reverse.map ext.rc.emb.vEmb ++
        [ext.rc.emb.vEmb rect.yR] ++ inG2 := by
    dsimp only [shift]
    rw [← List.rotate_rotate]; change L_Ω.rotate a0 = _
    rw [hLΩ_rot, hA_slice_eq, hB_slice_eq]
    simp [A_rect, B_rect, inG1, inG2, List.append_assoc]
  refine ⟨hY'_seg_rev, hA_sub_Xg, hB_sub_Yg, ha0_le, ha1_lt_b0, hb0_le, hb1_lt, hrot,
    ?_, ?_, ?_, ?_⟩
  · intro v hvΩ h1 h2
    have hlt : L_Ω.idxOf v - a0 < A_rect.length := by omega
    have hget' : ((L_Ω.drop a0).take A_rect.length)[L_Ω.idxOf v - a0]'(by
        rw [hA_slice_eq]; exact hlt) = v := by
      simp only [List.getElem_take, List.getElem_drop]
      convert List.getElem_idxOf (List.idxOf_lt_length_iff.mpr ((hLΩ_mem v).mpr hvΩ)) using 2
      omega
    have hvA : v ∈ A_rect := hA_slice_eq ▸ (hget' ▸ List.getElem_mem _)
    simp only [A_rect, List.map_append, List.map_cons, List.map_nil, List.mem_append,
      List.mem_singleton] at hvA
    rcases hvA with (rfl | hin) | rfl
    · omega
    · exact hin
    · omega
  · intro v hvΩ h1 h2
    have hlt : L_Ω.idxOf v - b0 < B_rect.length := by omega
    have hget' : ((L_Ω.drop b0).take B_rect.length)[L_Ω.idxOf v - b0]'(by
        rw [hB_slice_eq]; exact hlt) = v := by
      simp only [List.getElem_take, List.getElem_drop]
      convert List.getElem_idxOf (List.idxOf_lt_length_iff.mpr ((hLΩ_mem v).mpr hvΩ)) using 2
      omega
    have hvB : v ∈ B_rect := hB_slice_eq ▸ (hget' ▸ List.getElem_mem _)
    simp only [B_rect, List.map_append, List.map_cons, List.map_nil, List.mem_append,
      List.mem_singleton, List.map_reverse, List.mem_reverse] at hvB
    rcases hvB with (rfl | hin) | rfl
    · omega
    · exact hin
    · omega
  · intro v hvΩ h1 h2
    have hlt := List.idxOf_lt_length_iff.mpr ((hLΩ_mem v).mpr hvΩ)
    have h := hinG1_of_idx (L_Ω.idxOf v) hlt (by omega) h2
    rwa [List.getElem_idxOf hlt] at h
  · intro v hvΩ hor
    have hlt := List.idxOf_lt_length_iff.mpr ((hLΩ_mem v).mpr hvΩ)
    have h := hinG2_of_idx (L_Ω.idxOf v) hlt (by omega)
    rwa [List.getElem_idxOf hlt] at h

end

end MinorDecomp
