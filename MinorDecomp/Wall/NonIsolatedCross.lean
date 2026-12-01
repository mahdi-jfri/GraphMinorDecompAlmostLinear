module

public import MinorDecomp.Wall.JumpElim
public import MinorDecomp.Wall.BlockSubtrans
import MinorDecomp.Wall.NonIsolatedJump
import Mathlib.Data.List.GetD
import Mathlib.Data.List.OfFn

/-!
# Case 1 of `[GSW, Lemma 7.1]`: crossing pair from a non-isolated block

Routes the `CI_0`-jump extracted by `escape_has_strip_jump` (`NonIsolatedJump.lean`)
into a crossing pair `X1, X2 ⊆ CI_{15}` (`OrthTransData.non_isolated_block_cross`).
-/

namespace MinorDecomp

namespace Wall

/-! ## Routing a `CI_0`-jump across `pO b` to `(pO (b + 1))[xLo 15]` and `(pO (b - 1))[yHi 15]` -/

/-- Route from any vertex `u ∈ D.innerHVerts (b + 1) ∪ (ring0Arc b \ pO b)` inside
`D.innerHVerts (b + 1) ∪ (ring0Arc b \ pO b)` (avoiding `pO b` and inside `CI_0`) to `(D.pO (b + 1))[xLo 0]`. -/
private lemma route_to_xLo0_right {S : Society} {R : Rendition} {T : TracedMap S R}
    {hR : R.IsRendition S} {arcChoice : Fin R.cells.length → Bool}
    {s : ℕ} {hs : 0 < s} {C : Fin s → Cycle} {hN : T.IsNest hR C}
    {P : Transaction} {X Y : List ℕ} {w : ℕ}
    (D : OrthTransData T hR arcChoice hs hN P X Y w)
    {b : Fin w} (hb_lt : b.1 + 1 < w) {u : ℕ}
    (hu : u ∈ D.innerHVerts ⟨b.1 + 1, hb_lt⟩ ∨ (u ∈ D.ring0Arc ⟨b.1, by omega⟩ ∧ u ∉ (D.pO b).verts)) :
    let r0 : Fin s := ⟨0, hs⟩
    let bN : Fin w := ⟨b.1 + 1, hb_lt⟩
    let CI0 := T.closedInnerSubgraph arcChoice (T.fullTrace hR (hN.grounded r0) (hN.avoids_center r0)) (C r0)
    ∃ E : List ℕ, IsSimplePath S.graph.adj E ∧
      E.head? = some ((D.pO bN).verts[D.xLo bN r0]'(by have := D.hxy_ord bN r0; omega)) ∧
      E.getLast? = some u ∧
      (∀ x ∈ E, x < S.graph.n ∧ x ∈ CI0.verts ∧ x ∉ (D.pO b).verts ∧
        (x ∈ D.innerHVerts bN ∨ x ∈ D.innerHVerts b)) := by
  intro r0 bN CI0
  have hL2 : 2 ≤ (D.ringCyc r0).verts.length := by
    have h0 := D.hc_bounds r0 ⟨0, by have := D.hw_pos; omega⟩
    have h1 := D.hc_bounds r0 ⟨1, by have := D.hw_pos; omega⟩
    have hs01 := D.hc_strict r0 (show (⟨0, by have := D.hw_pos; omega⟩ : Fin (2 * w)) < ⟨1, by have := D.hw_pos; omega⟩ from Fin.mk_lt_mk.mpr (by omega))
    omega
  let ov := (D.ringCyc r0).verts.rotate (D.rot r0)
  have hov_nd : ov.Nodup := List.nodup_rotate.mpr (D.hringCyc_isCycle r0).2.2.1
  have hov_len : ov.length = (D.ringCyc r0).verts.length := by simp [ov]
  have hov_C0 : ∀ t (ht : t < ov.length), ov[t]'ht ∈ (C r0).verts := fun t ht =>
    (D.hringCyc_verts r0 _).mp (List.mem_rotate.mp (List.getElem_mem ht))
  have harc_sp : ∀ q : Fin (2 * w), IsSimplePath S.graph.adj (D.ring0Arc q) := fun q => by
    have hrc := D.hringCyc_isCycle r0
    have hb := D.hc_bounds r0 q
    refine ⟨List.ne_nil_of_length_pos (by simp [OrthTransData.ring0Arc]), ?_, ?_⟩
    · unfold OrthTransData.ring0Arc; rw [List.nodup_ofFn]; intro x y hxy
      have := (hov_nd.getElem_inj_iff).mp hxy; exact Fin.ext (by omega)
    · intro k hk; simp only [OrthTransData.ring0Arc, List.length_ofFn] at hk
      simp only [OrthTransData.ring0Arc, List.getElem_ofFn]
      have h1 := cycle_adj_rot_ni hrc hL2 (D.rot r0) (D.cLo r0 q + k)
      have hhi_lt : (if h : q.1 + 1 < 2 * w then D.cLo r0 ⟨q.1 + 1, h⟩ - 1 else (D.ringCyc r0).verts.length - 1) < (D.ringCyc r0).verts.length := by
        split_ifs with h
        · have := D.hc_strict r0 (show q < ⟨q.1 + 1, h⟩ from Fin.mk_lt_mk.mpr (by omega))
          have := D.hc_bounds r0 ⟨q.1 + 1, h⟩; omega
        · omega
      dsimp only [r0] at hk hhi_lt h1 ⊢
      have hm1 : (D.cLo ⟨0, hs⟩ q + k) % (D.ringCyc ⟨0, hs⟩).verts.length = D.cLo ⟨0, hs⟩ q + k := Nat.mod_eq_of_lt (by omega)
      have hm2 : (D.cLo ⟨0, hs⟩ q + k + 1) % (D.ringCyc ⟨0, hs⟩).verts.length = D.cLo ⟨0, hs⟩ q + (k + 1) := by
        rw [Nat.mod_eq_of_lt (by omega)]; omega
      simpa only [hm1, hm2] using h1
  let PinN := (pathSlice (D.pO bN) (D.xLo bN r0) (D.yHi bN r0)
    (by have := D.hxy_ord bN r0; omega) (D.hxy_ord bN r0).2.2.2.2).verts
  have hPinN_sp : IsSimplePath S.graph.adj PinN := by
    have hp := pathSlice_isPathIn (D.hpO_path bN).1 (by have := D.hxy_ord bN r0; omega : D.xLo bN r0 ≤ D.yHi bN r0) (D.hxy_ord bN r0).2.2.2.2
    exact ⟨hp.1, hp.2.1, fun k hk => path_adj_step_ni hp k hk⟩
  have hne_bNb : bN ≠ b := fun h => by have := congrArg Fin.val h; dsimp only [bN] at this; omega
  have hH_not_pOb : ∀ x ∈ D.innerHVerts bN, x < S.graph.n ∧ x ∈ CI0.verts ∧ x ∉ (D.pO b).verts := by
    intro x hx
    have hnot_C0_b : ∀ (q : Fin (2 * w)), q.1 ≠ b.1 → q.1 ≠ 2 * w - 1 - b.1 → ∀ y ∈ D.ring0Arc q, y ∉ (D.pO b).verts := by
      intro q h1 h2 y hy hyb
      unfold OrthTransData.ring0Arc at hy; simp only [List.mem_ofFn] at hy
      rcases hy with ⟨⟨d, hd⟩, rfl⟩
      rcases List.mem_iff_getElem.mp hyb with ⟨k, hk, hgk⟩
      have hlt_ov : D.cLo r0 q + d < ov.length := by
        rw [hov_len]; dsimp only [r0] at hd ⊢
        have := D.hc_bounds ⟨0, hs⟩ q
        split_ifs at hd with h
        · have := D.hc_strict ⟨0, hs⟩ (show q < ⟨q.1 + 1, h⟩ from Fin.mk_lt_mk.mpr (by omega))
          have := D.hc_bounds ⟨0, hs⟩ ⟨q.1 + 1, h⟩; omega
        · omega
      have hyC : ov[D.cLo r0 q + d]'hlt_ov ∈ (C r0).verts := hov_C0 _ hlt_ov
      have hbounds_q : ∀ q' : Fin (2 * w), q < q' → D.cLo r0 q + d < D.cLo r0 q' := fun q' hlt' => by
        have hq1 : q.1 + 1 < 2 * w := by have := q'.2; omega
        dsimp only [r0] at hd ⊢
        rw [dite_eq_left hq1] at hd
        have hle : D.cLo ⟨0, hs⟩ ⟨q.1 + 1, hq1⟩ ≤ D.cLo ⟨0, hs⟩ q' := by
          by_cases h : q.1 + 1 = q'.1
          · have : (⟨q.1 + 1, hq1⟩ : Fin (2 * w)) = q' := Fin.ext h; rw [this]
          · have := D.hc_strict ⟨0, hs⟩ (show (⟨q.1 + 1, hq1⟩ : Fin (2 * w)) < q' from Fin.mk_lt_mk.mpr (by omega))
            have := (D.hc_bounds ⟨0, hs⟩ ⟨q.1 + 1, hq1⟩).1; omega
        have hpos : D.cLo ⟨0, hs⟩ q < D.cLo ⟨0, hs⟩ ⟨q.1 + 1, hq1⟩ := by
          have := D.hc_strict ⟨0, hs⟩ (show q < ⟨q.1 + 1, hq1⟩ from Fin.mk_lt_mk.mpr (by omega))
          have := (D.hc_bounds ⟨0, hs⟩ q).1; omega
        dsimp only [Fin.val_cast] at *; omega
      rcases (D.hxy_mem_C b r0 k hk).mp (hgk ▸ hyC) with hX | hY
      · obtain ⟨t', ht1, ht2, _, heq⟩ := (D.hc_mem_X r0 b _).mp ⟨k, hX.1, hX.2, hk, hgk⟩
        have hteq := (hov_nd.getElem_inj_iff).mp heq
        rcases lt_or_gt_of_ne h1 with hlt | hgt
        · have := hbounds_q ⟨b.1, by omega⟩ (Fin.mk_lt_mk.mpr hlt); dsimp only [r0, Fin.val_cast] at *; omega
        · have := D.hc_strict r0 (show (⟨b.1, by omega⟩ : Fin (2 * w)) < q from Fin.mk_lt_mk.mpr hgt); dsimp only [r0, Fin.val_cast] at *; omega
      · obtain ⟨t', ht1, ht2, _, heq⟩ := (D.hc_mem_Y r0 b _).mp ⟨k, hY.1, hY.2, hk, hgk⟩
        have hteq := (hov_nd.getElem_inj_iff).mp heq
        rcases lt_or_gt_of_ne h2 with hlt | hgt
        · have := hbounds_q ⟨2 * w - 1 - b.1, by omega⟩ (Fin.mk_lt_mk.mpr hlt); dsimp only [r0, Fin.val_cast] at *; omega
        · have := D.hc_strict r0 (show (⟨2 * w - 1 - b.1, by omega⟩ : Fin (2 * w)) < q from Fin.mk_lt_mk.mpr hgt); dsimp only [r0, Fin.val_cast] at *; omega
    rcases hx with hPin | hX | hY
    · rcases (pathSlice_verts_mem _ _ x).mp hPin with ⟨k, h1, h2, hk, rfl⟩
      exact ⟨(D.hpO_path bN).1.2.2.2.1 _ (List.getElem_mem hk), D.hxy_closedInner bN r0 k hk ⟨h1, h2⟩,
             Set.disjoint_left.mp (D.hpO_disj bN b hne_bNb) (List.getElem_mem hk)⟩
    · have hxC : x ∈ (C r0).verts := by
        unfold OrthTransData.ring0Arc at hX; simp only [List.mem_ofFn] at hX
        rcases hX with ⟨⟨d, _⟩, rfl⟩; exact hov_C0 _ _
      exact ⟨(hN.grounded r0).1.2.2.2.2.1 x hxC, Or.inr hxC, hnot_C0_b _ (by dsimp only [bN]; omega) (by dsimp only [bN]; omega) x hX⟩
    · have hxC : x ∈ (C r0).verts := by
        unfold OrthTransData.ring0Arc at hY; simp only [List.mem_ofFn] at hY
        rcases hY with ⟨⟨d, _⟩, rfl⟩; exact hov_C0 _ _
      exact ⟨(hN.grounded r0).1.2.2.2.2.1 x hxC, Or.inr hxC, hnot_C0_b _ (by dsimp only [bN]; omega) (by dsimp only [bN]; omega) x hY⟩
  have hx0_Pin : (D.pO bN).verts[D.xLo bN r0]'(by have := D.hxy_ord bN r0; omega) ∈ PinN :=
    (pathSlice_verts_mem _ _ _).mpr ⟨D.xLo bN r0, le_rfl, by have := D.hxy_ord bN r0; omega, by have := D.hxy_ord bN r0; omega, rfl⟩
  have hy0_Pin : (D.pO bN).verts[D.yHi bN r0]'(D.hxy_ord bN r0).2.2.2.2 ∈ PinN :=
    (pathSlice_verts_mem _ _ _).mpr ⟨D.yHi bN r0, by have := D.hxy_ord bN r0; omega, le_rfl, (D.hxy_ord bN r0).2.2.2.2, rfl⟩
  have hx0_arc : (D.pO bN).verts[D.xLo bN r0]'(by have := D.hxy_ord bN r0; omega) ∈ D.ring0Arc ⟨bN.1, by omega⟩ := by
    obtain ⟨t, ht1, ht2, htlt, heq⟩ := (D.hc_mem_X r0 bN _).mp ⟨D.xLo bN r0, le_rfl, (D.hxy_ord bN r0).1, by have := D.hxy_ord bN r0; omega, rfl⟩
    unfold OrthTransData.ring0Arc; simp only [List.mem_ofFn]
    have hhi : D.cHi r0 ⟨bN.1, by omega⟩ ≤ (if h : bN.1 + 1 < 2 * w then D.cLo r0 ⟨bN.1 + 1, h⟩ - 1 else (D.ringCyc r0).verts.length - 1) := by
      split_ifs with h
      · have := D.hc_strict r0 (show (⟨bN.1, by omega⟩ : Fin (2 * w)) < ⟨bN.1 + 1, h⟩ from Fin.mk_lt_mk.mpr (by omega)); omega
      · have := D.hc_bounds r0 ⟨bN.1, by omega⟩; omega
    dsimp only [r0] at hhi ht1 ht2 heq ⊢
    refine ⟨⟨t - D.cLo ⟨0, hs⟩ ⟨bN.1, by omega⟩, by omega⟩, ?_⟩
    simpa only [Fin.val_cast, Nat.add_sub_cancel' ht1] using heq
  have hy0_arc : (D.pO bN).verts[D.yHi bN r0]'(D.hxy_ord bN r0).2.2.2.2 ∈ D.ring0Arc ⟨2 * w - 1 - bN.1, by omega⟩ := by
    obtain ⟨t, ht1, ht2, htlt, heq⟩ := (D.hc_mem_Y r0 bN _).mp ⟨D.yHi bN r0, (D.hxy_ord bN r0).2.2.2.1, le_rfl, (D.hxy_ord bN r0).2.2.2.2, rfl⟩
    unfold OrthTransData.ring0Arc; simp only [List.mem_ofFn]
    have hhi : D.cHi r0 ⟨2 * w - 1 - bN.1, by omega⟩ ≤ (if h : 2 * w - 1 - bN.1 + 1 < 2 * w then D.cLo r0 ⟨2 * w - 1 - bN.1 + 1, h⟩ - 1 else (D.ringCyc r0).verts.length - 1) := by
      split_ifs with h
      · have := D.hc_strict r0 (show (⟨2 * w - 1 - bN.1, by omega⟩ : Fin (2 * w)) < ⟨2 * w - 1 - bN.1 + 1, h⟩ from Fin.mk_lt_mk.mpr (by omega)); omega
      · have := D.hc_bounds r0 ⟨2 * w - 1 - bN.1, by omega⟩; omega
    dsimp only [r0] at hhi ht1 ht2 heq ⊢
    refine ⟨⟨t - D.cLo ⟨0, hs⟩ ⟨2 * w - 1 - bN.1, by omega⟩, by omega⟩, ?_⟩
    simpa only [Fin.val_cast, Nat.add_sub_cancel' ht1] using heq
  rcases hu with huN | ⟨huArcB, huNotB⟩
  · rcases huN with hPin | hX | hY
    · obtain ⟨E, hEp, hEh, hEt, hEsub⟩ := simplePath_subpath_between hPinN_sp hx0_Pin hPin
      exact ⟨E, hEp, hEh, hEt, fun x hx =>
        let h := hH_not_pOb x (Or.inl (hEsub x hx))
        ⟨h.1, h.2.1, h.2.2, Or.inl (Or.inl (hEsub x hx))⟩⟩
    · obtain ⟨E, hEp, hEh, hEt, hEsub⟩ := simplePath_subpath_between (harc_sp ⟨bN.1, by omega⟩) hx0_arc hX
      exact ⟨E, hEp, hEh, hEt, fun x hx =>
        let h := hH_not_pOb x (Or.inr (Or.inl (hEsub x hx)))
        ⟨h.1, h.2.1, h.2.2, Or.inl (Or.inr (Or.inl (hEsub x hx)))⟩⟩
    · -- Splice `PinN` (`xLo 0 → yHi 0`) with `ring0Arc (2w - 1 - bN)` (`yHi 0 → u`) and shortcut!
      obtain ⟨E1, hE1p, hE1h, hE1t, hE1sub⟩ := simplePath_subpath_between hPinN_sp hx0_Pin hy0_Pin
      obtain ⟨E2, hE2p, hE2h, hE2t, hE2sub⟩ := simplePath_subpath_between (harc_sp ⟨2 * w - 1 - bN.1, by omega⟩) hy0_arc hY
      cases hE2eq : E2 with
      | nil => exact (hE2p.1 hE2eq).elim
      | cons e0 es =>
        rw [hE2eq] at hE2p hE2h hE2t hE2sub
        have he0 : e0 = (D.pO bN).verts[D.yHi bN r0]'(D.hxy_ord bN r0).2.2.2.2 := Option.some.inj hE2h; subst he0
        have hE1l : E1[E1.length - 1]'(by have := List.length_pos_of_ne_nil hE1p.1; omega) = (D.pO bN).verts[D.yHi bN r0]'(D.hxy_ord bN r0).2.2.2.2 := by
          rw [List.getLast?_eq_getLast_of_ne_nil hE1p.1, List.getLast_eq_getElem] at hE1t; exact Option.some.inj hE1t
        have hcat_adj : ∀ k (hk : k + 1 < (E1 ++ es).length), S.graph.adj.Adj ((E1 ++ es)[k]'(by omega)) ((E1 ++ es)[k + 1]'hk) := by
          intro k hk; simp only [List.length_append] at hk
          by_cases h1 : k + 1 < E1.length
          · rw [List.getElem_append_left (by omega), List.getElem_append_left h1]; exact hE1p.2.2 k h1
          · by_cases h2 : k + 1 = E1.length
            · rw [List.getElem_append_left (by omega), List.getElem_append_right (by omega)]
              have hk1 : E1[k]'(by omega) = (D.pO bN).verts[D.yHi bN r0]'(D.hxy_ord bN r0).2.2.2.2 := by rw [← hE1l]; congr 1; omega
              have h0 : k + 1 - E1.length = 0 := by omega
              rw [hk1]; simp only [h0]; exact hE2p.2.2 0 (by simp; omega)
            · rw [List.getElem_append_right (by omega), List.getElem_append_right (by omega)]
              have hidx : k + 1 - E1.length = (k - E1.length) + 1 := by omega
              have hst := hE2p.2.2 (k - E1.length + 1) (by simp; omega)
              simp only [List.getElem_cons_succ] at hst; simpa only [hidx] using hst
        obtain ⟨E, hEp, hEh, hEt, hEsub, _⟩ := shortcut_walk_list (E1 ++ es) (List.append_ne_nil_of_left_ne_nil hE1p.1 _) hcat_adj
        have hEt' : E.getLast? = some u := hEt.trans (by
          cases es with
          | nil => rw [List.append_nil, hE1t]; simpa using hE2t
          | cons b bs => rw [List.getLast?_append_of_ne_nil _ (List.cons_ne_nil b bs)]; simpa using hE2t)
        refine ⟨E, hEp, hEh.trans (by rw [List.head?_append_of_ne_nil _ hE1p.1]; exact hE1h), hEt', fun x hx => ?_⟩
        rcases List.mem_append.mp (hEsub x hx) with h1 | h2
        · let h := hH_not_pOb x (Or.inl (hE1sub x h1)); exact ⟨h.1, h.2.1, h.2.2, Or.inl (Or.inl (hE1sub x h1))⟩
        · let h := hH_not_pOb x (Or.inr (Or.inr (hE2sub x (List.mem_cons_of_mem _ h2))))
          exact ⟨h.1, h.2.1, h.2.2, Or.inl (Or.inr (Or.inr (hE2sub x (List.mem_cons_of_mem _ h2))))⟩
  · -- `u ∈ D.ring0Arc b \ (D.pO b).verts`: `u = ov[t_u]` with `cHi b < t_u < cLo bN`!
    -- Walk backward along `C r0` from `t_x0 ∈ [cLo bN .. cHi bN]` down to `t_u`!
    unfold OrthTransData.ring0Arc at huArcB; simp only [List.mem_ofFn] at huArcB
    rcases huArcB with ⟨⟨d, hd⟩, hgd⟩
    have hq1 : b.1 + 1 < 2 * w := by omega
    rw [dite_eq_left hq1] at hd
    let t_u := D.cLo r0 ⟨b.1, by omega⟩ + d
    have hposN : D.cLo r0 ⟨b.1, by omega⟩ < D.cLo r0 ⟨bN.1, by omega⟩ := by
      have := D.hc_strict r0 (show (⟨b.1, by omega⟩ : Fin (2 * w)) < ⟨bN.1, by omega⟩ from Fin.mk_lt_mk.mpr (by dsimp only [bN]; omega))
      have := (D.hc_bounds r0 ⟨b.1, by omega⟩).1; omega
    have ht_u_ltN : t_u < D.cLo r0 ⟨bN.1, by omega⟩ := by
      dsimp only [t_u, bN, r0, Fin.val_cast] at hd hposN ⊢; omega
    have ht_u_lt : t_u < ov.length := by
      have := D.hc_bounds r0 ⟨bN.1, by omega⟩; rw [hov_len]; omega
    have hgt_u : ov[t_u]'ht_u_lt = u := hgd
    have ht_u_gt : D.cHi r0 ⟨b.1, by omega⟩ < t_u := by
      by_contra hle
      obtain ⟨k, _, _, hk, hgk⟩ := (D.hc_mem_X r0 b _).mpr ⟨t_u, by dsimp only [t_u]; omega, by omega, ht_u_lt, hgt_u⟩
      exact huNotB (hgk ▸ List.getElem_mem hk)
    obtain ⟨t_x0, htx1, htx2, htx_lt, hgtx⟩ := (D.hc_mem_X r0 bN _).mp
      ⟨D.xLo bN r0, le_rfl, (D.hxy_ord bN r0).1, by have := D.hxy_ord bN r0; omega, rfl⟩
    have htx_lt' : t_x0 < (D.ringCyc r0).verts.length := by rw [← hov_len]; exact htx_lt
    let E_fwd : List ℕ := List.ofFn fun j : Fin (t_x0 - t_u + 1) => ov[t_u + j.1]'(by omega)
    have hEf_p : IsSimplePath S.graph.adj E_fwd := by
      refine ⟨List.ne_nil_of_length_pos (by simp [E_fwd]), ?_, ?_⟩
      · unfold E_fwd; rw [List.nodup_ofFn]; intro x y hxy
        have := (hov_nd.getElem_inj_iff).mp hxy; exact Fin.ext (by omega)
      · intro k hk; simp only [E_fwd, List.length_ofFn] at hk; simp only [E_fwd, List.getElem_ofFn]
        have h1 := cycle_adj_rot_ni (D.hringCyc_isCycle r0) hL2 (D.rot r0) (t_u + k)
        have hm1 : (t_u + k) % (D.ringCyc r0).verts.length = t_u + k := Nat.mod_eq_of_lt (by omega)
        have hm2 : (t_u + k + 1) % (D.ringCyc r0).verts.length = t_u + (k + 1) := by rw [Nat.mod_eq_of_lt (by omega)]; omega
        simpa only [hm1, hm2] using h1
    have hEf_h : E_fwd.head? = some u := by
      rw [List.head?_eq_some_head hEf_p.1, List.head_eq_getElem_zero]; simp [E_fwd, hgt_u]
    have hEf_t : E_fwd.getLast? = some ((D.pO bN).verts[D.xLo bN r0]'(by have := D.hxy_ord bN r0; omega)) := by
      rw [List.getLast?_eq_getLast_of_ne_nil hEf_p.1, List.getLast_eq_getElem]
      simp only [E_fwd, List.length_ofFn, List.getElem_ofFn]
      have : t_u + (t_x0 - t_u + 1 - 1) = t_x0 := by omega
      simpa only [this] using congrArg some hgtx
    refine ⟨E_fwd.reverse, isSimplePath_reverse_ni hEf_p, by rw [List.head?_reverse, hEf_t],
      by rw [List.getLast?_reverse, hEf_h], fun x hx => ?_⟩
    have hx' := List.mem_reverse.mp hx
    simp only [E_fwd, List.mem_ofFn] at hx'
    rcases hx' with ⟨j, rfl⟩
    have hxC := hov_C0 (t_u + j.1) (by omega)
    have hnot_pOb : ov[t_u + j.1]'(by omega) ∉ (D.pO b).verts := by
      intro hmem
      rcases List.mem_iff_getElem.mp hmem with ⟨k, hk, hgk⟩
      rcases (D.hxy_mem_C b r0 k hk).mp (hgk ▸ hxC) with hX | hY
      · obtain ⟨t', _, ht2', _, heq⟩ := (D.hc_mem_X r0 b _).mp ⟨k, hX.1, hX.2, hk, hgk⟩
        have := (hov_nd.getElem_inj_iff).mp heq; omega
      · obtain ⟨t', ht1', _, _, heq⟩ := (D.hc_mem_Y r0 b _).mp ⟨k, hY.1, hY.2, hk, hgk⟩
        have := (hov_nd.getElem_inj_iff).mp heq
        have := D.hc_strict r0 (show (⟨bN.1, by omega⟩ : Fin (2 * w)) < ⟨2 * w - 1 - b.1, by omega⟩ from
          Fin.mk_lt_mk.mpr (by dsimp only [bN]; omega)); omega
    refine ⟨(hN.grounded r0).1.2.2.2.2.1 _ hxC, Or.inr hxC, hnot_pOb, ?_⟩
    by_cases hltN : t_u + j.1 < D.cLo r0 ⟨bN.1, by omega⟩
    · right; right; left
      unfold OrthTransData.ring0Arc; simp only [List.mem_ofFn]
      refine ⟨⟨t_u + j.1 - D.cLo ⟨0, hs⟩ ⟨b.1, by omega⟩, by rw [dite_eq_left hq1]; dsimp only [t_u, bN, r0] at hltN hposN ⊢; omega⟩, ?_⟩
      dsimp only [ov, r0]
      simp only [Fin.val_cast, Nat.add_sub_cancel' (show D.cLo ⟨0, hs⟩ ⟨b.1, by omega⟩ ≤ t_u + j.1 by dsimp only [t_u, r0]; omega)]
    · left; right; left
      unfold OrthTransData.ring0Arc; simp only [List.mem_ofFn]
      have hhiN : D.cHi r0 ⟨bN.1, by omega⟩ ≤ (if h : bN.1 + 1 < 2 * w then D.cLo r0 ⟨bN.1 + 1, h⟩ - 1 else (D.ringCyc r0).verts.length - 1) := by
        split_ifs with h
        · have := D.hc_strict r0 (show (⟨bN.1, by omega⟩ : Fin (2 * w)) < ⟨bN.1 + 1, h⟩ from Fin.mk_lt_mk.mpr (by omega)); omega
        · have := D.hc_bounds r0 ⟨bN.1, by omega⟩; omega
      refine ⟨⟨t_u + j.1 - D.cLo ⟨0, hs⟩ ⟨bN.1, by omega⟩, by dsimp only [r0] at hhiN htx1 htx2 ⊢; omega⟩, ?_⟩
      dsimp only [ov, r0]
      simp only [Fin.val_cast, Nat.add_sub_cancel' (show D.cLo ⟨0, hs⟩ ⟨bN.1, by omega⟩ ≤ t_u + j.1 by dsimp only [r0] at hltN ⊢; omega)]

/-- Route from any vertex `v ∈ D.innerHVerts (b - 1) ∪ (ring0Arc (2w - 1 - b) \ pO b)` inside
`D.innerHVerts (b - 1) ∪ (ring0Arc (2w - 1 - b) \ pO b)` (avoiding `pO b` and inside `CI_0`) to `(D.pO (b - 1))[yHi 0]`. -/
private lemma route_to_yHi0_left {S : Society} {R : Rendition} {T : TracedMap S R}
    {hR : R.IsRendition S} {arcChoice : Fin R.cells.length → Bool}
    {s : ℕ} {hs : 0 < s} {C : Fin s → Cycle} {hN : T.IsNest hR C}
    {P : Transaction} {X Y : List ℕ} {w : ℕ}
    (D : OrthTransData T hR arcChoice hs hN P X Y w)
    {b : Fin w} (hb_pos : 0 < b.1) {v : ℕ}
    (hv : v ∈ D.innerHVerts ⟨b.1 - 1, by omega⟩ ∨ (v ∈ D.ring0Arc ⟨2 * w - 1 - b.1, by omega⟩ ∧ v ∉ (D.pO b).verts)) :
    let r0 : Fin s := ⟨0, hs⟩
    let bP : Fin w := ⟨b.1 - 1, by omega⟩
    let CI0 := T.closedInnerSubgraph arcChoice (T.fullTrace hR (hN.grounded r0) (hN.avoids_center r0)) (C r0)
    ∃ E : List ℕ, IsSimplePath S.graph.adj E ∧
      E.head? = some v ∧
      E.getLast? = some ((D.pO bP).verts[D.yHi bP r0]'(D.hxy_ord bP r0).2.2.2.2) ∧
      (∀ x ∈ E, x < S.graph.n ∧ x ∈ CI0.verts ∧ x ∉ (D.pO b).verts ∧
        (x ∈ D.innerHVerts bP ∨ x ∈ D.innerHVerts b)) := by
  intro r0 bP CI0
  have hL2 : 2 ≤ (D.ringCyc r0).verts.length := by
    have h0 := D.hc_bounds r0 ⟨0, by have := D.hw_pos; omega⟩
    have h1 := D.hc_bounds r0 ⟨1, by have := D.hw_pos; omega⟩
    have hs01 := D.hc_strict r0 (show (⟨0, by have := D.hw_pos; omega⟩ : Fin (2 * w)) < ⟨1, by have := D.hw_pos; omega⟩ from Fin.mk_lt_mk.mpr (by omega))
    omega
  let ov := (D.ringCyc r0).verts.rotate (D.rot r0)
  have hov_nd : ov.Nodup := List.nodup_rotate.mpr (D.hringCyc_isCycle r0).2.2.1
  have hov_len : ov.length = (D.ringCyc r0).verts.length := by simp [ov]
  have hov_C0 : ∀ t (ht : t < ov.length), ov[t]'ht ∈ (C r0).verts := fun t ht =>
    (D.hringCyc_verts r0 _).mp (List.mem_rotate.mp (List.getElem_mem ht))
  have harc_sp : ∀ q : Fin (2 * w), IsSimplePath S.graph.adj (D.ring0Arc q) := fun q => by
    have hrc := D.hringCyc_isCycle r0
    have hb := D.hc_bounds r0 q
    refine ⟨List.ne_nil_of_length_pos (by simp [OrthTransData.ring0Arc]), ?_, ?_⟩
    · unfold OrthTransData.ring0Arc; rw [List.nodup_ofFn]; intro x y hxy
      have := (hov_nd.getElem_inj_iff).mp hxy; exact Fin.ext (by omega)
    · intro k hk; simp only [OrthTransData.ring0Arc, List.length_ofFn] at hk
      simp only [OrthTransData.ring0Arc, List.getElem_ofFn]
      have h1 := cycle_adj_rot_ni hrc hL2 (D.rot r0) (D.cLo r0 q + k)
      have hhi_lt : (if h : q.1 + 1 < 2 * w then D.cLo r0 ⟨q.1 + 1, h⟩ - 1 else (D.ringCyc r0).verts.length - 1) < (D.ringCyc r0).verts.length := by
        split_ifs with h
        · have := D.hc_strict r0 (show q < ⟨q.1 + 1, h⟩ from Fin.mk_lt_mk.mpr (by omega))
          have := D.hc_bounds r0 ⟨q.1 + 1, h⟩; omega
        · omega
      dsimp only [r0] at hk hhi_lt h1 ⊢
      have hm1 : (D.cLo ⟨0, hs⟩ q + k) % (D.ringCyc ⟨0, hs⟩).verts.length = D.cLo ⟨0, hs⟩ q + k := Nat.mod_eq_of_lt (by omega)
      have hm2 : (D.cLo ⟨0, hs⟩ q + k + 1) % (D.ringCyc ⟨0, hs⟩).verts.length = D.cLo ⟨0, hs⟩ q + (k + 1) := by
        rw [Nat.mod_eq_of_lt (by omega)]; omega
      simpa only [hm1, hm2] using h1
  let PinP := (pathSlice (D.pO bP) (D.xLo bP r0) (D.yHi bP r0)
    (by have := D.hxy_ord bP r0; omega) (D.hxy_ord bP r0).2.2.2.2).verts
  have hPinP_sp : IsSimplePath S.graph.adj PinP := by
    have hp := pathSlice_isPathIn (D.hpO_path bP).1 (by have := D.hxy_ord bP r0; omega : D.xLo bP r0 ≤ D.yHi bP r0) (D.hxy_ord bP r0).2.2.2.2
    exact ⟨hp.1, hp.2.1, fun k hk => path_adj_step_ni hp k hk⟩
  have hne_bPb : bP ≠ b := fun h => by have := congrArg Fin.val h; dsimp only [bP] at this; omega
  have hH_not_pOb : ∀ x ∈ D.innerHVerts bP, x < S.graph.n ∧ x ∈ CI0.verts ∧ x ∉ (D.pO b).verts := by
    intro x hx
    have hnot_C0_b : ∀ (q : Fin (2 * w)), q.1 ≠ b.1 → q.1 ≠ 2 * w - 1 - b.1 → ∀ y ∈ D.ring0Arc q, y ∉ (D.pO b).verts := by
      intro q h1 h2 y hy hyb
      unfold OrthTransData.ring0Arc at hy; simp only [List.mem_ofFn] at hy
      rcases hy with ⟨⟨d, hd⟩, rfl⟩
      rcases List.mem_iff_getElem.mp hyb with ⟨k, hk, hgk⟩
      have hlt_ov : D.cLo r0 q + d < ov.length := by
        rw [hov_len]; dsimp only [r0] at hd ⊢
        have := D.hc_bounds ⟨0, hs⟩ q
        split_ifs at hd with h
        · have := D.hc_strict ⟨0, hs⟩ (show q < ⟨q.1 + 1, h⟩ from Fin.mk_lt_mk.mpr (by omega))
          have := D.hc_bounds ⟨0, hs⟩ ⟨q.1 + 1, h⟩; omega
        · omega
      have hyC : ov[D.cLo r0 q + d]'hlt_ov ∈ (C r0).verts := hov_C0 _ hlt_ov
      have hbounds_q : ∀ q' : Fin (2 * w), q < q' → D.cLo r0 q + d < D.cLo r0 q' := fun q' hlt' => by
        have hq1 : q.1 + 1 < 2 * w := by have := q'.2; omega
        dsimp only [r0] at hd ⊢
        rw [dite_eq_left hq1] at hd
        have hle : D.cLo ⟨0, hs⟩ ⟨q.1 + 1, hq1⟩ ≤ D.cLo ⟨0, hs⟩ q' := by
          by_cases h : q.1 + 1 = q'.1
          · have : (⟨q.1 + 1, hq1⟩ : Fin (2 * w)) = q' := Fin.ext h; rw [this]
          · have := D.hc_strict ⟨0, hs⟩ (show (⟨q.1 + 1, hq1⟩ : Fin (2 * w)) < q' from Fin.mk_lt_mk.mpr (by omega))
            have := (D.hc_bounds ⟨0, hs⟩ ⟨q.1 + 1, hq1⟩).1; omega
        have hpos : D.cLo ⟨0, hs⟩ q < D.cLo ⟨0, hs⟩ ⟨q.1 + 1, hq1⟩ := by
          have := D.hc_strict ⟨0, hs⟩ (show q < ⟨q.1 + 1, hq1⟩ from Fin.mk_lt_mk.mpr (by omega))
          have := (D.hc_bounds ⟨0, hs⟩ q).1; omega
        dsimp only [Fin.val_cast] at *; omega
      rcases (D.hxy_mem_C b r0 k hk).mp (hgk ▸ hyC) with hX | hY
      · obtain ⟨t', ht1, ht2, _, heq⟩ := (D.hc_mem_X r0 b _).mp ⟨k, hX.1, hX.2, hk, hgk⟩
        have hteq := (hov_nd.getElem_inj_iff).mp heq
        rcases lt_or_gt_of_ne h1 with hlt | hgt
        · have := hbounds_q ⟨b.1, by omega⟩ (Fin.mk_lt_mk.mpr hlt); dsimp only [r0, Fin.val_cast] at *; omega
        · have := D.hc_strict r0 (show (⟨b.1, by omega⟩ : Fin (2 * w)) < q from Fin.mk_lt_mk.mpr hgt); dsimp only [r0, Fin.val_cast] at *; omega
      · obtain ⟨t', ht1, ht2, _, heq⟩ := (D.hc_mem_Y r0 b _).mp ⟨k, hY.1, hY.2, hk, hgk⟩
        have hteq := (hov_nd.getElem_inj_iff).mp heq
        rcases lt_or_gt_of_ne h2 with hlt | hgt
        · have := hbounds_q ⟨2 * w - 1 - b.1, by omega⟩ (Fin.mk_lt_mk.mpr hlt); dsimp only [r0, Fin.val_cast] at *; omega
        · have := D.hc_strict r0 (show (⟨2 * w - 1 - b.1, by omega⟩ : Fin (2 * w)) < q from Fin.mk_lt_mk.mpr hgt); dsimp only [r0, Fin.val_cast] at *; omega
    rcases hx with hPin | hX | hY
    · rcases (pathSlice_verts_mem _ _ x).mp hPin with ⟨k, h1, h2, hk, rfl⟩
      exact ⟨(D.hpO_path bP).1.2.2.2.1 _ (List.getElem_mem hk), D.hxy_closedInner bP r0 k hk ⟨h1, h2⟩,
             Set.disjoint_left.mp (D.hpO_disj bP b hne_bPb) (List.getElem_mem hk)⟩
    · have hxC : x ∈ (C r0).verts := by
        unfold OrthTransData.ring0Arc at hX; simp only [List.mem_ofFn] at hX
        rcases hX with ⟨⟨d, _⟩, rfl⟩; exact hov_C0 _ _
      exact ⟨(hN.grounded r0).1.2.2.2.2.1 x hxC, Or.inr hxC, hnot_C0_b _ (by dsimp only [bP]; omega) (by dsimp only [bP]; omega) x hX⟩
    · have hxC : x ∈ (C r0).verts := by
        unfold OrthTransData.ring0Arc at hY; simp only [List.mem_ofFn] at hY
        rcases hY with ⟨⟨d, _⟩, rfl⟩; exact hov_C0 _ _
      exact ⟨(hN.grounded r0).1.2.2.2.2.1 x hxC, Or.inr hxC, hnot_C0_b _ (by dsimp only [bP]; omega) (by dsimp only [bP]; omega) x hY⟩
  have hx0_Pin : (D.pO bP).verts[D.xLo bP r0]'(by have := D.hxy_ord bP r0; omega) ∈ PinP :=
    (pathSlice_verts_mem _ _ _).mpr ⟨D.xLo bP r0, le_rfl, by have := D.hxy_ord bP r0; omega, by have := D.hxy_ord bP r0; omega, rfl⟩
  have hy0_Pin : (D.pO bP).verts[D.yHi bP r0]'(D.hxy_ord bP r0).2.2.2.2 ∈ PinP :=
    (pathSlice_verts_mem _ _ _).mpr ⟨D.yHi bP r0, by have := D.hxy_ord bP r0; omega, le_rfl, (D.hxy_ord bP r0).2.2.2.2, rfl⟩
  have hx0_arc : (D.pO bP).verts[D.xLo bP r0]'(by have := D.hxy_ord bP r0; omega) ∈ D.ring0Arc ⟨bP.1, by omega⟩ := by
    obtain ⟨t, ht1, ht2, htlt, heq⟩ := (D.hc_mem_X r0 bP _).mp ⟨D.xLo bP r0, le_rfl, (D.hxy_ord bP r0).1, by have := D.hxy_ord bP r0; omega, rfl⟩
    unfold OrthTransData.ring0Arc; simp only [List.mem_ofFn]
    have hhi : D.cHi r0 ⟨bP.1, by omega⟩ ≤ (if h : bP.1 + 1 < 2 * w then D.cLo r0 ⟨bP.1 + 1, h⟩ - 1 else (D.ringCyc r0).verts.length - 1) := by
      split_ifs with h
      · have := D.hc_strict r0 (show (⟨bP.1, by omega⟩ : Fin (2 * w)) < ⟨bP.1 + 1, h⟩ from Fin.mk_lt_mk.mpr (by omega)); omega
      · have := D.hc_bounds r0 ⟨bP.1, by omega⟩; omega
    dsimp only [r0] at hhi ht1 ht2 heq ⊢
    refine ⟨⟨t - D.cLo ⟨0, hs⟩ ⟨bP.1, by omega⟩, by omega⟩, ?_⟩
    simpa only [Fin.val_cast, Nat.add_sub_cancel' ht1] using heq
  have hy0_arc : (D.pO bP).verts[D.yHi bP r0]'(D.hxy_ord bP r0).2.2.2.2 ∈ D.ring0Arc ⟨2 * w - 1 - bP.1, by omega⟩ := by
    obtain ⟨t, ht1, ht2, htlt, heq⟩ := (D.hc_mem_Y r0 bP _).mp ⟨D.yHi bP r0, (D.hxy_ord bP r0).2.2.2.1, le_rfl, (D.hxy_ord bP r0).2.2.2.2, rfl⟩
    unfold OrthTransData.ring0Arc; simp only [List.mem_ofFn]
    have hhi : D.cHi r0 ⟨2 * w - 1 - bP.1, by omega⟩ ≤ (if h : 2 * w - 1 - bP.1 + 1 < 2 * w then D.cLo r0 ⟨2 * w - 1 - bP.1 + 1, h⟩ - 1 else (D.ringCyc r0).verts.length - 1) := by
      split_ifs with h
      · have := D.hc_strict r0 (show (⟨2 * w - 1 - bP.1, by omega⟩ : Fin (2 * w)) < ⟨2 * w - 1 - bP.1 + 1, h⟩ from Fin.mk_lt_mk.mpr (by omega)); omega
      · have := D.hc_bounds r0 ⟨2 * w - 1 - bP.1, by omega⟩; omega
    dsimp only [r0] at hhi ht1 ht2 heq ⊢
    refine ⟨⟨t - D.cLo ⟨0, hs⟩ ⟨2 * w - 1 - bP.1, by omega⟩, by omega⟩, ?_⟩
    simpa only [Fin.val_cast, Nat.add_sub_cancel' ht1] using heq
  rcases hv with hvP | ⟨hvArcB, hvNotB⟩
  · rcases hvP with hPin | hX | hY
    · obtain ⟨E, hEp, hEh, hEt, hEsub⟩ := simplePath_subpath_between hPinP_sp hPin hy0_Pin
      exact ⟨E, hEp, hEh, hEt, fun x hx =>
        let h := hH_not_pOb x (Or.inl (hEsub x hx))
        ⟨h.1, h.2.1, h.2.2, Or.inl (Or.inl (hEsub x hx))⟩⟩
    · obtain ⟨E1, hE1p, hE1h, hE1t, hE1sub⟩ := simplePath_subpath_between (harc_sp ⟨bP.1, by omega⟩) hX hx0_arc
      obtain ⟨E2, hE2p, hE2h, hE2t, hE2sub⟩ := simplePath_subpath_between hPinP_sp hx0_Pin hy0_Pin
      cases hE2eq : E2 with
      | nil => exact (hE2p.1 hE2eq).elim
      | cons e0 es =>
        rw [hE2eq] at hE2p hE2h hE2t hE2sub
        have he0 : e0 = (D.pO bP).verts[D.xLo bP r0]'(by have := D.hxy_ord bP r0; omega) := Option.some.inj hE2h; subst he0
        have hE1l : E1[E1.length - 1]'(by have := List.length_pos_of_ne_nil hE1p.1; omega) = (D.pO bP).verts[D.xLo bP r0]'(by have := D.hxy_ord bP r0; omega) := by
          rw [List.getLast?_eq_getLast_of_ne_nil hE1p.1, List.getLast_eq_getElem] at hE1t; exact Option.some.inj hE1t
        have hcat_adj : ∀ k (hk : k + 1 < (E1 ++ es).length), S.graph.adj.Adj ((E1 ++ es)[k]'(by omega)) ((E1 ++ es)[k + 1]'hk) := by
          intro k hk; simp only [List.length_append] at hk
          by_cases h1 : k + 1 < E1.length
          · rw [List.getElem_append_left (by omega), List.getElem_append_left h1]; exact hE1p.2.2 k h1
          · by_cases h2 : k + 1 = E1.length
            · rw [List.getElem_append_left (by omega), List.getElem_append_right (by omega)]
              have hk1 : E1[k]'(by omega) = (D.pO bP).verts[D.xLo bP r0]'(by have := D.hxy_ord bP r0; omega) := by rw [← hE1l]; congr 1; omega
              have h0 : k + 1 - E1.length = 0 := by omega
              rw [hk1]; simp only [h0]; exact hE2p.2.2 0 (by simp; omega)
            · rw [List.getElem_append_right (by omega), List.getElem_append_right (by omega)]
              have hidx : k + 1 - E1.length = (k - E1.length) + 1 := by omega
              have hst := hE2p.2.2 (k - E1.length + 1) (by simp; omega)
              simp only [List.getElem_cons_succ] at hst; simpa only [hidx] using hst
        obtain ⟨E, hEp, hEh, hEt, hEsub, _⟩ := shortcut_walk_list (E1 ++ es) (List.append_ne_nil_of_left_ne_nil hE1p.1 _) hcat_adj
        have hEt' : E.getLast? = some ((D.pO bP).verts[D.yHi bP r0]'(D.hxy_ord bP r0).2.2.2.2) := hEt.trans (by
          cases es with
          | nil => rw [List.append_nil, hE1t]; simpa using hE2t
          | cons b bs => rw [List.getLast?_append_of_ne_nil _ (List.cons_ne_nil b bs)]; simpa using hE2t)
        refine ⟨E, hEp, hEh.trans (by rw [List.head?_append_of_ne_nil _ hE1p.1]; exact hE1h), hEt', fun x hx => ?_⟩
        rcases List.mem_append.mp (hEsub x hx) with h1 | h2
        · let h := hH_not_pOb x (Or.inr (Or.inl (hE1sub x h1))); exact ⟨h.1, h.2.1, h.2.2, Or.inl (Or.inr (Or.inl (hE1sub x h1)))⟩
        · let h := hH_not_pOb x (Or.inl (hE2sub x (List.mem_cons_of_mem _ h2)))
          exact ⟨h.1, h.2.1, h.2.2, Or.inl (Or.inl (hE2sub x (List.mem_cons_of_mem _ h2)))⟩
    · obtain ⟨E, hEp, hEh, hEt, hEsub⟩ := simplePath_subpath_between (harc_sp ⟨2 * w - 1 - bP.1, by omega⟩) hY hy0_arc
      exact ⟨E, hEp, hEh, hEt, fun x hx =>
        let h := hH_not_pOb x (Or.inr (Or.inr (hEsub x hx)))
        ⟨h.1, h.2.1, h.2.2, Or.inl (Or.inr (Or.inr (hEsub x hx)))⟩⟩
  · -- `v ∈ ring0Arc (2w - 1 - b) \ pO b`: walk forward along `C r0` from `t_v` to `t_y0 ∈ [cLo (2w - 1 - bP) .. cHi (2w - 1 - bP)]`!
    unfold OrthTransData.ring0Arc at hvArcB; simp only [List.mem_ofFn] at hvArcB
    rcases hvArcB with ⟨⟨d, hd⟩, hgd⟩
    have hq1 : 2 * w - 1 - b.1 + 1 < 2 * w := by omega
    rw [dite_eq_left hq1] at hd
    let t_v := D.cLo r0 ⟨2 * w - 1 - b.1, by omega⟩ + d
    have hqP_eq : (⟨2 * w - 1 - b.1 + 1, hq1⟩ : Fin (2 * w)) = ⟨2 * w - 1 - bP.1, by omega⟩ :=
      Fin.ext (by dsimp only [bP]; omega)
    have hposP : D.cLo r0 ⟨2 * w - 1 - b.1, by omega⟩ < D.cLo r0 ⟨2 * w - 1 - bP.1, by omega⟩ := by
      have := D.hc_strict r0 (show (⟨2 * w - 1 - b.1, by omega⟩ : Fin (2 * w)) < ⟨2 * w - 1 - bP.1, by omega⟩ from
        Fin.mk_lt_mk.mpr (by dsimp only [bP]; omega))
      have := (D.hc_bounds r0 ⟨2 * w - 1 - b.1, by omega⟩).1; omega
    have ht_v_ltP : t_v < D.cLo r0 ⟨2 * w - 1 - bP.1, by omega⟩ := by
      rw [hqP_eq] at hd; dsimp only [t_v, r0, Fin.val_cast] at hd hposP ⊢; omega
    have ht_v_lt : t_v < ov.length := by
      have := D.hc_bounds r0 ⟨2 * w - 1 - bP.1, by omega⟩; rw [hov_len]; omega
    have hgt_v : ov[t_v]'ht_v_lt = v := hgd
    have ht_v_gt : D.cHi r0 ⟨2 * w - 1 - b.1, by omega⟩ < t_v := by
      by_contra hle
      obtain ⟨k, _, _, hk, hgk⟩ := (D.hc_mem_Y r0 b _).mpr ⟨t_v, by dsimp only [t_v]; omega, by omega, ht_v_lt, hgt_v⟩
      exact hvNotB (hgk ▸ List.getElem_mem hk)
    obtain ⟨t_y0, hty1, hty2, hty_lt, hgty⟩ := (D.hc_mem_Y r0 bP _).mp
      ⟨D.yHi bP r0, (D.hxy_ord bP r0).2.2.2.1, le_rfl, (D.hxy_ord bP r0).2.2.2.2, rfl⟩
    have hty_lt' : t_y0 < (D.ringCyc r0).verts.length := by rw [← hov_len]; exact hty_lt
    let E : List ℕ := List.ofFn fun j : Fin (t_y0 - t_v + 1) => ov[t_v + j.1]'(by omega)
    have hEp : IsSimplePath S.graph.adj E := by
      refine ⟨List.ne_nil_of_length_pos (by simp [E]), ?_, ?_⟩
      · unfold E; rw [List.nodup_ofFn]; intro x y hxy
        have := (hov_nd.getElem_inj_iff).mp hxy; exact Fin.ext (by omega)
      · intro k hk; simp only [E, List.length_ofFn] at hk; simp only [E, List.getElem_ofFn]
        have h1 := cycle_adj_rot_ni (D.hringCyc_isCycle r0) hL2 (D.rot r0) (t_v + k)
        have hm1 : (t_v + k) % (D.ringCyc r0).verts.length = t_v + k := Nat.mod_eq_of_lt (by omega)
        have hm2 : (t_v + k + 1) % (D.ringCyc r0).verts.length = t_v + (k + 1) := by rw [Nat.mod_eq_of_lt (by omega)]; omega
        simpa only [hm1, hm2] using h1
    refine ⟨E, hEp,
      by rw [List.head?_eq_some_head hEp.1, List.head_eq_getElem_zero]; simp [E, hgt_v],
      by rw [List.getLast?_eq_getLast_of_ne_nil hEp.1, List.getLast_eq_getElem]; simp only [E, List.length_ofFn, List.getElem_ofFn]
         have : t_v + (t_y0 - t_v + 1 - 1) = t_y0 := by omega
         simpa only [this] using congrArg some hgty,
      fun x hx => ?_⟩
    simp only [E, List.mem_ofFn] at hx; rcases hx with ⟨j, rfl⟩
    have hxC := hov_C0 (t_v + j.1) (by omega)
    have hnot_pOb : ov[t_v + j.1]'(by omega) ∉ (D.pO b).verts := by
      intro hmem
      rcases List.mem_iff_getElem.mp hmem with ⟨k, hk, hgk⟩
      rcases (D.hxy_mem_C b r0 k hk).mp (hgk ▸ hxC) with hX | hY
      · obtain ⟨t', _, ht2', _, heq⟩ := (D.hc_mem_X r0 b _).mp ⟨k, hX.1, hX.2, hk, hgk⟩
        have := (hov_nd.getElem_inj_iff).mp heq
        have := D.hc_strict r0 (show (⟨b.1, by omega⟩ : Fin (2 * w)) < ⟨2 * w - 1 - b.1, by omega⟩ from Fin.mk_lt_mk.mpr (by omega)); omega
      · obtain ⟨t', _, ht2', _, heq⟩ := (D.hc_mem_Y r0 b _).mp ⟨k, hY.1, hY.2, hk, hgk⟩
        have := (hov_nd.getElem_inj_iff).mp heq; omega
    refine ⟨(hN.grounded r0).1.2.2.2.2.1 _ hxC, Or.inr hxC, hnot_pOb, ?_⟩
    by_cases hltP : t_v + j.1 < D.cLo r0 ⟨2 * w - 1 - bP.1, by omega⟩
    · right; right; right
      unfold OrthTransData.ring0Arc; simp only [List.mem_ofFn]
      refine ⟨⟨t_v + j.1 - D.cLo ⟨0, hs⟩ ⟨2 * w - 1 - b.1, by omega⟩, by rw [dite_eq_left hq1, hqP_eq]; dsimp only [t_v, r0] at hltP hposP ⊢; omega⟩, ?_⟩
      dsimp only [ov, r0]
      simp only [Fin.val_cast, Nat.add_sub_cancel' (show D.cLo ⟨0, hs⟩ ⟨2 * w - 1 - b.1, by omega⟩ ≤ t_v + j.1 by dsimp only [t_v, r0]; omega)]
    · left; right; right
      unfold OrthTransData.ring0Arc; simp only [List.mem_ofFn]
      have hhiP : D.cHi r0 ⟨2 * w - 1 - bP.1, by omega⟩ ≤
          (if h : 2 * w - 1 - bP.1 + 1 < 2 * w then D.cLo r0 ⟨2 * w - 1 - bP.1 + 1, h⟩ - 1 else (D.ringCyc r0).verts.length - 1) := by
        split_ifs with h
        · have := D.hc_strict r0 (show (⟨2 * w - 1 - bP.1, by omega⟩ : Fin (2 * w)) < ⟨2 * w - 1 - bP.1 + 1, h⟩ from Fin.mk_lt_mk.mpr (by omega)); omega
        · have := D.hc_bounds r0 ⟨2 * w - 1 - bP.1, by omega⟩; omega
      refine ⟨⟨t_v + j.1 - D.cLo ⟨0, hs⟩ ⟨2 * w - 1 - bP.1, by omega⟩, by dsimp only [r0] at hhiP hty1 hty2 ⊢; omega⟩, ?_⟩
      dsimp only [ov, r0]
      simp only [Fin.val_cast, Nat.add_sub_cancel' (show D.cLo ⟨0, hs⟩ ⟨2 * w - 1 - bP.1, by omega⟩ ≤ t_v + j.1 by dsimp only [r0] at hltP ⊢; omega)]

/-! ## Public main theorem of Case 1: `non_isolated_block_cross` -/

public section

/-- **Case 1 of `[GSW, Lemma 7.1]`:**
If a clean block `[sk .. sk + w' + 39]` avoiding `𝒴` (`L = sk + 20`, `R = sk + 20 + w' - 1`,
`w' ≥ 2`, `16 ≤ s`) has its inner subtransaction `Q` **not** isolated in `deleteVertsSociety S Z`,
then there exist `topL < topR` and `botL < botR` inside `[L - 1 .. R + 1]` and two vertex-disjoint
simple paths `X1, X2 ⊆ CI_{15}` linking `(pO topL)[xLo 15] ↔ (pO botR)[yHi 15]` and
`(pO topR)[xLo 15] ↔ (pO botL)[yHi 15]`, together with the `CI_0`-jump `J` certifying that every
vertex of `X1 ∪ X2` lies in `(⋃_{col ∈ [L-1..R+1]} (pO col ∪ innerHVerts col)) ∪ pathInner J`. -/
theorem OrthTransData.non_isolated_block_cross {S : Society} {R : Rendition} {T : TracedMap S R}
    (hS : S.IsValid) {hR : R.IsRendition S} (hCyl : R.IsCylindrical)
    {arcChoice : Fin R.cells.length → Bool}
    {s : ℕ} {hs : 0 < s} (hs16 : 16 ≤ s) {C : Fin s → Cycle} {hN : T.IsNest hR C}
    {P : Transaction} {X Y : List ℕ} {w : ℕ}
    (hP : IsPlanarWithSegments S P X Y)
    (D : OrthTransData T hR arcChoice hs hN P X Y w)
    {Z : Finset ℕ} {𝒴 : Finset (Fin w)}
    (hpO_noZ : ∀ i : Fin w, i ∉ 𝒴 → ∀ v ∈ (D.pO i).verts, v ∉ Z)
    (hno_jumps : ∀ (J : List ℕ) (i₁ i₂ : Fin w),
      IsSimplePath S.graph.adj J → 2 ≤ J.length →
      (∀ v ∈ J, v ∈ (T.closedInnerSubgraph arcChoice
        (T.fullTrace hR (hN.grounded ⟨0, hs⟩) (hN.avoids_center ⟨0, hs⟩)) (C ⟨0, hs⟩)).verts ∧ v ∉ Z) →
      (∀ v ∈ pathInner J, ∀ j : Fin w, v ∉ D.innerHVerts j) →
      (∃ u ∈ D.innerHVerts i₁, J.head? = some u) →
      (∃ v ∈ D.innerHVerts i₂, J.getLast? = some v) →
      SeqIndep i₁ i₂ →
      i₁ ∈ 𝒴 ∧ i₂ ∈ 𝒴)
    {sk w' : ℕ} (hw' : 2 ≤ w') (hsk_hi : sk + w' + 40 ≤ w)
    (hclean : ∀ d : ℕ, d < w' + 40 → ∀ hlt : sk + d < w, (⟨sk + d, hlt⟩ : Fin w) ∉ 𝒴)
    {Q : Transaction}
    (hQ_len : Q.paths.length = w')
    (hQ_props : ∀ t : Fin Q.paths.length,
      Q.paths[t].verts = (D.pO ⟨sk + 20 + t.1, by omega⟩).verts ∧
      Q.paths[t].first = D.xs ⟨sk + 20 + t.1, by omega⟩ ∧
      Q.paths[t].last = D.ys ⟨sk + 20 + t.1, by omega⟩)
    (hQ_planar : IsPlanarWithSegments (deleteVertsSociety S Z) Q
      (D.subBankX ⟨sk + 20, by omega⟩ ⟨sk + 20 + w' - 1, by omega⟩)
      (D.subBankY ⟨sk + 20, by omega⟩ ⟨sk + 20 + w' - 1, by omega⟩))
    (hnotIso : ¬ IsIsolatedTransaction (deleteVertsSociety S Z) Q
      (D.subBankX ⟨sk + 20, by omega⟩ ⟨sk + 20 + w' - 1, by omega⟩)
      (D.subBankY ⟨sk + 20, by omega⟩ ⟨sk + 20 + w' - 1, by omega⟩)) :
    let r0 : Fin s := ⟨0, hs⟩
    let r15 : Fin s := ⟨15, by omega⟩
    let CI0 := T.closedInnerSubgraph arcChoice (T.fullTrace hR (hN.grounded r0) (hN.avoids_center r0)) (C r0)
    let CI15 := T.closedInnerSubgraph arcChoice (T.fullTrace hR (hN.grounded r15) (hN.avoids_center r15)) (C r15)
    ∃ (topL topR botL botR : Fin w) (X1 X2 J : List ℕ) (j₁ j₂ : Fin w),
      sk + 19 ≤ topL.1 ∧ topL < topR ∧ topR.1 ≤ sk + 20 + w' ∧
      sk + 19 ≤ botL.1 ∧ botL < botR ∧ botR.1 ≤ sk + 20 + w' ∧
      IsSimplePath S.graph.adj X1 ∧ (∀ v ∈ X1, v < S.graph.n) ∧ (∀ v ∈ X1, v ∈ CI15.verts) ∧
      IsSimplePath S.graph.adj X2 ∧ (∀ v ∈ X2, v < S.graph.n) ∧ (∀ v ∈ X2, v ∈ CI15.verts) ∧
      (∀ v ∈ X1, v ∉ X2) ∧
      X1.head? = some ((D.pO topL).verts[D.xLo topL r15]'(by have := D.hxy_ord topL r15; omega)) ∧
      X1.getLast? = some ((D.pO botR).verts[D.yHi botR r15]'(D.hxy_ord botR r15).2.2.2.2) ∧
      X2.head? = some ((D.pO topR).verts[D.xLo topR r15]'(by have := D.hxy_ord topR r15; omega)) ∧
      X2.getLast? = some ((D.pO botL).verts[D.yHi botL r15]'(D.hxy_ord botL r15).2.2.2.2) ∧
      IsSimplePath S.graph.adj J ∧ 2 ≤ J.length ∧
      (∀ v ∈ J, v ∈ CI0.verts ∧ v ∉ Z) ∧
      (∀ v ∈ pathInner J, ∀ j : Fin w, v ∉ D.innerHVerts j) ∧
      sk + 19 ≤ j₁.1 ∧ j₁.1 ≤ sk + 20 + w' ∧
      sk + 19 ≤ j₂.1 ∧ j₂.1 ≤ sk + 20 + w' ∧
      (∃ u ∈ D.innerHVerts j₁, J.head? = some u) ∧
      (∃ v ∈ D.innerHVerts j₂, J.getLast? = some v) ∧
      (∀ v, (v ∈ X1 ∨ v ∈ X2) →
        (∃ col : Fin w, sk + 19 ≤ col.1 ∧ col.1 ≤ sk + 20 + w' ∧
          (v ∈ (D.pO col).verts ∨ v ∈ D.innerHVerts col)) ∨
        v ∈ pathInner J) := by
  classical
  intro r0 r15 CI0 CI15
  let SZ := deleteVertsSociety S Z
  let L : Fin w := ⟨sk + 20, by omega⟩
  let Rf : Fin w := ⟨sk + 20 + w' - 1, by omega⟩
  let XQ := D.subBankX L Rf
  let YQ := D.subBankY L Rf
  have hLR : L.1 < Rf.1 := by dsimp only [L, Rf]; omega
  -- Step 1: Extract a `Z`-avoiding simple path `W0` from `u ∈ stripInnerCore Q XQ YQ` to `v ∈ S.sites \ (XQ ∪ YQ)`.
  have hSZ_valid : SZ.IsValid := deleteVertsSociety_isValid hS Z
  have hSZ_adj_S : ∀ x y, SZ.graph.adj.Adj x y → S.graph.adj.Adj x y ∧ x ∉ Z ∧ y ∉ Z := by
    intro x y ⟨hne, e, he, hjo⟩
    simp only [SZ, deleteVertsSociety, deleteVertsGraph, List.mem_filter, Bool.not_eq_true',
      Bool.or_eq_false_iff, decide_eq_false_iff_not] at he
    refine ⟨⟨hne, e, he.1, hjo⟩, ?_⟩
    rcases hjo with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact ⟨h1 ▸ he.2.1, h2 ▸ he.2.2⟩
    · exact ⟨h2 ▸ he.2.2, h1 ▸ he.2.1⟩
  have hSZ_edge_S : ∀ (j : Fin SZ.graph.m) (x y : ℕ), Joins (SZ.graph.edge j) x y →
      x ≠ y → S.graph.adj.Adj x y ∧ x ∉ Z ∧ y ∉ Z := fun j x y hjo hne =>
    hSZ_adj_S x y ⟨hne, SZ.graph.edge j, List.getElem_mem j.2, hjo⟩
  have hW0_ex : ∃ (W0 : List ℕ) (u v : ℕ),
      IsSimplePath S.graph.adj W0 ∧ 2 ≤ W0.length ∧
      W0.head? = some u ∧ W0.getLast? = some v ∧
      u ∈ stripInnerCore Q XQ YQ ∧ v ∈ S.sites ∧ v ∉ XQ ∧ v ∉ YQ ∧
      (∀ x ∈ W0, x < S.graph.n ∧ x ∉ Z) ∧
      (∀ x ∈ pathInner W0, x ∉ (stripBaseH SZ Q).verts) := by
    by_contra hnoW0
    apply hnotIso
    refine isIsolatedTransaction_of_bridges_stay_in_H' hSZ_valid hQ_planar ?_ ?_
    · intro B ⟨hBh, u, ⟨huB, huH⟩, huCore⟩ v ⟨hvB, hvH⟩
      by_contra hvNotH'
      have hvS : v ∈ S.sites ∧ v ∉ XQ ∧ v ∉ YQ := by
        rcases hvH with hvP | hvS
        · exact (hvNotH' (Or.inl hvP)).elim
        · exact ⟨hvS, fun h => hvNotH' (Or.inr (Or.inl h)), fun h => hvNotH' (Or.inr (Or.inr h))⟩
      have huv_ne : u ≠ v := fun h => hvNotH' (h ▸ huCore.1)
      rcases hBh with ⟨e, he, _, _, _, rfl⟩ | ⟨c, hc_lt, hc_notH, _, rfl⟩
      · simp only [chordBridge, Set.mem_insert_iff, Set.mem_singleton_iff] at huB hvB
        have hjo : Joins (SZ.graph.edge ⟨e, he⟩) u v := by
          rcases huB with rfl | rfl <;> rcases hvB with rfl | rfl
          · exact (huv_ne rfl).elim
          · exact Or.inl ⟨rfl, rfl⟩
          · exact Or.inr ⟨rfl, rfl⟩
          · exact (huv_ne rfl).elim
        obtain ⟨hadj, huZ, hvZ⟩ := hSZ_edge_S ⟨e, he⟩ u v hjo huv_ne
        have hu_lt : u < S.graph.n := (stripBaseH_isSubgraphOf hSZ_valid hQ_planar.1).1 u huH
        refine hnoW0 ⟨[u, v], u, v, ⟨List.cons_ne_nil _ _, List.nodup_cons.mpr ⟨by simp [huv_ne], List.nodup_singleton _⟩, fun k hk => by
          have hk0 : k = 0 := by simp at hk; exact hk
          subst hk0; exact hadj⟩,
          by simp, rfl, rfl, huCore, hvS.1, hvS.2.1, hvS.2.2,
          fun x hx => by
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
            rcases hx with h | h
            · exact h ▸ ⟨hu_lt, huZ⟩
            · exact h ▸ ⟨hS.2.2 v hvS.1, hvZ⟩,
          fun x hx => by simp [pathInner] at hx⟩
      · have hu_att : ∃ (j : Fin SZ.graph.m) (u' : ℕ), SameOffComp SZ.graph (stripBaseH SZ Q) c u' ∧ Joins (SZ.graph.edge j) u' u := by
          exact huB.elim (fun hsc => ((sameOffComp_lt_and_notMem hc_lt hc_notH hsc).2 huH).elim) (fun ⟨_, h⟩ => h)
        have hv_att : ∃ (j : Fin SZ.graph.m) (v' : ℕ), SameOffComp SZ.graph (stripBaseH SZ Q) c v' ∧ Joins (SZ.graph.edge j) v' v := by
          exact hvB.elim (fun hsc => ((sameOffComp_lt_and_notMem hc_lt hc_notH hsc).2 hvH).elim) (fun ⟨_, h⟩ => h)
        obtain ⟨ju, u', hcu', hju⟩ := hu_att
        obtain ⟨jv, v', hcv', hjv⟩ := hv_att
        have hu'_info := sameOffComp_lt_and_notMem hc_lt hc_notH hcu'
        have hv'_info := sameOffComp_lt_and_notMem hc_lt hc_notH hcv'
        have hoff_walk : ∀ x y, SameOffComp SZ.graph (stripBaseH SZ Q) x y →
            x < S.graph.n → x ∉ (stripBaseH SZ Q).verts →
            ∃ M : List ℕ, M ≠ [] ∧ M.head? = some x ∧ M.getLast? = some y ∧
              (∀ z ∈ M, z < S.graph.n ∧ z ∉ (stripBaseH SZ Q).verts) ∧
              (∀ k (hk : k + 1 < M.length), S.graph.adj.Adj (M[k]'(by omega)) (M[k + 1]'hk) ∧
                M[k]'(by omega) ∉ Z ∧ M[k + 1]'hk ∉ Z) := by
          intro x y hxy
          induction hxy with
          | refl =>
            intro hx_lt hx_not
            exact ⟨[x], List.cons_ne_nil _ _, rfl, rfl, fun z hz => by simp at hz; subst hz; exact ⟨hx_lt, hx_not⟩, fun _ h => by simp at h⟩
          | @tail y z _ hyz ih =>
            intro hx_lt hx_not
            obtain ⟨M, hMne, hMh, hMt, hMsub, hMst⟩ := ih hx_lt hx_not
            obtain ⟨hadj, hyZ, hzZ⟩ := hSZ_adj_S y z hyz.2.2.2.2
            have hMlast : M[M.length - 1]'(by have := List.length_pos_of_ne_nil hMne; omega) = y := by
              rw [List.getLast?_eq_getLast_of_ne_nil hMne, List.getLast_eq_getElem] at hMt; exact Option.some.inj hMt
            refine ⟨M ++ [z], List.append_ne_nil_of_left_ne_nil hMne _,
              by rw [List.head?_append_of_ne_nil _ hMne]; exact hMh, by simp,
              fun w hw => (List.mem_append.mp hw).elim (hMsub w) (fun h => by simp at h; subst h; exact ⟨hyz.2.1, hyz.2.2.2.1⟩),
              fun k hk => ?_⟩
            simp only [List.length_append, List.length_singleton] at hk
            by_cases h1 : k + 1 < M.length
            · rw [List.getElem_append_left (by omega), List.getElem_append_left h1]; exact hMst k h1
            · rw [List.getElem_append_left (by omega), List.getElem_append_right (by omega)]
              have h0 : k + 1 - M.length = 0 := by omega
              have hMk : M[k]'(by omega) = y := by rw [← hMlast]; congr 1; omega
              rw [hMk]; simp only [h0, List.getElem_singleton]; exact ⟨hadj, hyZ, hzZ⟩
        obtain ⟨M, hMne, hMh, hMt, hMsub, hMst⟩ := hoff_walk u' v' (sameOffComp_trans (sameOffComp_symm hcu') hcv') hu'_info.1 hu'_info.2
        obtain ⟨hadj_u, hu'Z, huZ⟩ := hSZ_edge_S ju u' u hju (fun h => hu'_info.2 (h ▸ huH))
        obtain ⟨hadj_v, hv'Z, hvZ⟩ := hSZ_edge_S jv v' v hjv (fun h => hv'_info.2 (h ▸ hvH))
        have hM_noZ : ∀ z ∈ M, z ∉ Z := fun z hz => by
          rcases List.mem_iff_getElem.mp hz with ⟨i, hi, rfl⟩
          by_cases hlen1 : M.length = 1
          · have hi0 : i = 0 := by omega
            have h0 : M[0]'(by omega) = u' := by
              rw [List.head?_eq_some_head hMne, List.head_eq_getElem_zero] at hMh; exact Option.some.inj hMh
            simpa [hi0, h0] using hu'Z
          · by_cases hl : i + 1 < M.length
            · exact (hMst i hl).2.1
            · have := (hMst (i - 1) (by omega)).2.2
              have h1 : i - 1 + 1 = i := by omega
              simpa only [h1] using this
        let W_raw := [u] ++ M ++ [v]
        have hW_raw_adj : ∀ k (hk : k + 1 < W_raw.length), S.graph.adj.Adj (W_raw[k]'(by omega)) (W_raw[k + 1]'hk) := by
          intro k hk
          simp only [W_raw, List.cons_append, List.nil_append, List.length_cons, List.length_nil, List.length_append] at hk ⊢
          cases k with
          | zero =>
            simp only [List.getElem_cons_zero, List.getElem_cons_succ, List.getElem_append_left (List.length_pos_of_ne_nil hMne)]
            have h0 : M[0]'(List.length_pos_of_ne_nil hMne) = u' := by
              rw [List.head?_eq_some_head hMne, List.head_eq_getElem_zero] at hMh; exact Option.some.inj hMh
            rw [h0]; exact hadj_u.symm
          | succ k' =>
            simp only [List.getElem_cons_succ]
            by_cases h1 : k' + 1 < M.length
            · rw [List.getElem_append_left (by omega), List.getElem_append_left h1]; exact (hMst k' h1).1
            · rw [List.getElem_append_left (by omega), List.getElem_append_right (by omega)]
              have h0 : k' + 1 - M.length = 0 := by omega
              have hMl : M[k']'(by omega) = v' := by
                rw [List.getLast?_eq_getLast_of_ne_nil hMne, List.getLast_eq_getElem] at hMt
                rw [← Option.some.inj hMt]; congr 1; omega
              rw [hMl]; simp only [h0, List.getElem_singleton]; exact hadj_v
        obtain ⟨W0, hW0p, hW0h, hW0t, hW0sub, _⟩ := shortcut_walk_list W_raw (by simp [W_raw]) hW_raw_adj
        have hW0h' : W0.head? = some u := hW0h.trans (by simp [W_raw])
        have hW0t' : W0.getLast? = some v := hW0t.trans (by
          dsimp only [W_raw]; rw [List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _)]; rfl)
        have hW0_len2 : 2 ≤ W0.length := by
          by_contra hlt2
          have hl1 : W0.length = 1 := by have := List.length_pos_of_ne_nil hW0p.1; omega
          cases W0 with
          | nil => exact hW0p.1 rfl
          | cons a rest =>
            cases rest with
            | nil => simp at hW0h' hW0t'; exact huv_ne (hW0h'.symm.trans hW0t')
            | cons _ _ => simp at hl1
        have hu_lt : u < S.graph.n := (stripBaseH_isSubgraphOf hSZ_valid hQ_planar.1).1 u huH
        refine hnoW0 ⟨W0, u, v, hW0p, hW0_len2, hW0h', hW0t', huCore, hvS.1, hvS.2.1, hvS.2.2,
          fun x hx => by
            have hxR := hW0sub x hx; simp only [W_raw, List.mem_append, List.mem_singleton] at hxR
            rcases hxR with (hx1 | hM) | hx2
            · exact hx1 ▸ ⟨hu_lt, huZ⟩
            · exact ⟨(hMsub x hM).1, hM_noZ x hM⟩
            · exact hx2 ▸ ⟨hS.2.2 v hvS.1, hvZ⟩,
          fun x hx => by
            obtain ⟨hxW, hxu, hxv⟩ := (mem_pathInner_iff_ni hW0p.2.1 hW0h' hW0t' x).mp hx
            have hxR := hW0sub x hxW; simp only [W_raw, List.mem_append, List.mem_singleton] at hxR
            rcases hxR with (rfl | hM) | rfl
            · exact (hxu rfl).elim
            · exact (hMsub x hM).2
            · exact (hxv rfl).elim⟩
    · intro j u v hjo huCore hvH
      by_contra hvNotH'
      have hvS : v ∈ S.sites ∧ v ∉ XQ ∧ v ∉ YQ := by
        rcases hvH with hvP | hvS
        · exact (hvNotH' (Or.inl hvP)).elim
        · exact ⟨hvS, fun h => hvNotH' (Or.inr (Or.inl h)), fun h => hvNotH' (Or.inr (Or.inr h))⟩
      have huv_ne : u ≠ v := fun h => hvNotH' (h ▸ huCore.1)
      obtain ⟨hadj, huZ, hvZ⟩ := hSZ_edge_S j u v hjo huv_ne
      have hu_lt : u < S.graph.n := by
        rcases huCore.1 with ⟨p, hpm, hup⟩ | (huX | huY)
        · exact (hQ_planar.1.1 p hpm).1.2.2.2.1 u hup
        · exact hS.2.2 u (isSegmentList_subset hQ_planar.2.2.1 u huX)
        · exact hS.2.2 u (isSegmentList_subset hQ_planar.2.2.2.1 u huY)
      refine hnoW0 ⟨[u, v], u, v, ⟨List.cons_ne_nil _ _, List.nodup_cons.mpr ⟨by simp [huv_ne], List.nodup_singleton _⟩, fun k hk => by
        have hk0 : k = 0 := by simp at hk; exact hk
        subst hk0; exact hadj⟩,
        by simp, rfl, rfl, huCore, hvS.1, hvS.2.1, hvS.2.2,
        fun x hx => by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
          rcases hx with h | h
          · exact h ▸ ⟨hu_lt, huZ⟩
          · exact h ▸ ⟨hS.2.2 v hvS.1, hvZ⟩,
        fun x hx => by simp [pathInner] at hx⟩
  -- Step 2: Extend `W0` to a `Z`-avoiding proper `S`-path `W_ext`!
  rcases hW0_ex with ⟨W0, u, v, hW0p, hW0len, hW0h, hW0t, huCore, hvS, hvNotX, hvNotY, hW0_ltZ, hW0_in⟩
  have hQ_bd : ∀ x, x ∈ boundaryPathsVerts Q ↔ x ∈ (D.pO L).verts ∨ x ∈ (D.pO Rf).verts := by
    intro x; unfold boundaryPathsVerts
    have hQne : Q.paths ≠ [] := List.ne_nil_of_length_pos (by omega)
    have hhd : Q.paths.head? = some (Q.paths[0]'(by omega)) := by rw [List.head?_eq_some_head hQne, List.head_eq_getElem_zero]
    have htl : Q.paths.getLast? = some (Q.paths[Q.paths.length - 1]'(by omega)) := by rw [List.getLast?_eq_getLast_of_ne_nil hQne, List.getLast_eq_getElem]
    simp only [Set.mem_ofPred_eq, hhd, htl, Option.mem_def, Option.some.injEq, exists_eq_left']
    have h0 := (hQ_props ⟨0, by omega⟩).1; simp only [Fin.getElem_fin] at h0
    have hl := (hQ_props ⟨Q.paths.length - 1, by omega⟩).1; simp only [Fin.getElem_fin] at hl
    rw [h0, hl]
    have h1 : (⟨sk + 20 + 0, by omega⟩ : Fin w) = L := Fin.ext (by dsimp only [L])
    have h2 : (⟨sk + 20 + (Q.paths.length - 1), by omega⟩ : Fin w) = Rf := Fin.ext (by dsimp only [Rf]; omega)
    rw [h1, h2]
  have hmiss_v : ∀ i : Fin w, L.1 ≤ i.1 → i.1 ≤ Rf.1 → v ∉ (D.pO i).verts := by
    intro i hi1 hi2 hvP
    by_cases hf : v = (D.pO i).first
    · rw [D.hpO_first] at hf; subst hf
      have h1 := D.xs_idxOf_strictMono hS hP
      exact hvNotX ((mem_subSlice_iff (le_of_lt (h1 hLR)) (List.idxOf_lt_length_iff.mpr (D.xs_mem_X Rf)) _).mpr
        ⟨X.idxOf (D.xs i),
         (by by_cases h : L.1 = i.1
             · exact le_of_eq (congrArg (List.idxOf · X) (congrArg D.xs (Fin.ext h)))
             · exact le_of_lt (h1 (Fin.lt_def.mpr (by omega)))),
         (by by_cases h : i.1 = Rf.1
             · exact le_of_eq (congrArg (List.idxOf · X) (congrArg D.xs (Fin.ext h)))
             · exact le_of_lt (h1 (Fin.lt_def.mpr (by omega)))),
         List.idxOf_lt_length_iff.mpr (D.xs_mem_X i), List.getElem_idxOf _⟩)
    · by_cases hl : v = (D.pO i).last
      · rw [D.hpO_last] at hl; subst hl
        have h1 := D.ys_idxOf_strictAnti hS hP
        exact hvNotY ((mem_subSlice_iff (le_of_lt (h1 hLR)) (List.idxOf_lt_length_iff.mpr (D.ys_mem_Y L)) _).mpr
          ⟨Y.idxOf (D.ys i),
           (by by_cases h : i.1 = Rf.1
               · exact le_of_eq (congrArg (List.idxOf · Y) (congrArg D.ys (Fin.ext h)).symm)
               · exact le_of_lt (h1 (Fin.lt_def.mpr (by omega)))),
           (by by_cases h : L.1 = i.1
               · exact le_of_eq (congrArg (List.idxOf · Y) (congrArg D.ys (Fin.ext h)).symm)
               · exact le_of_lt (h1 (Fin.lt_def.mpr (by omega)))),
           List.idxOf_lt_length_iff.mpr (D.ys_mem_Y i), List.getElem_idxOf _⟩)
      · rcases List.mem_iff_getElem.mp hvP with ⟨k, hk, rfl⟩
        have hk0 : 0 < k := Nat.pos_of_ne_zero fun h => hf (by rw [← path_verts_zero_ni (D.hpO_path i).1.1]; congr 1)
        have hkl : k + 1 < (D.pO i).verts.length := by
          by_contra hge; apply hl; rw [← path_verts_last_ni (D.hpO_path i).1.1]; congr 1; omega
        have hin : (D.pO i).verts[k]'hk ∈ (D.pO i).inner := by
          unfold Path.inner; rw [List.mem_iff_getElem]
          refine ⟨k - 1, by rw [List.length_dropLast, List.length_tail]; omega, ?_⟩
          rw [List.getElem_dropLast, List.getElem_tail]; congr 1; omega
        exact (D.hpO_path i).2 _ hin hvS
  have hW0_disj_LR : ∀ x ∈ W0, x ∉ (D.pO L).verts ∧ x ∉ (D.pO Rf).verts := by
    intro x hx
    by_cases hxu : x = u
    · subst x; exact ⟨fun h => huCore.2 ((hQ_bd u).mpr (Or.inl h)), fun h => huCore.2 ((hQ_bd u).mpr (Or.inr h))⟩
    · by_cases hxv : x = v
      · subst x; exact ⟨hmiss_v L le_rfl (le_of_lt hLR), hmiss_v Rf (le_of_lt hLR) le_rfl⟩
      · have hnotH := hW0_in x ((mem_pathInner_iff_ni hW0p.2.1 hW0h hW0t x).mpr ⟨hx, hxu, hxv⟩)
        refine ⟨fun h => hnotH (Or.inl ⟨Q.paths[0]'(by omega), List.getElem_mem _, ?_⟩),
                fun h => hnotH (Or.inl ⟨Q.paths[Q.paths.length - 1]'(by omega), List.getElem_mem _, ?_⟩)⟩
        · have h0 := (hQ_props ⟨0, by omega⟩).1; simp only [Fin.getElem_fin] at h0; rw [h0]; simpa [L] using h
        · have hl := (hQ_props ⟨Q.paths.length - 1, by omega⟩).1; simp only [Fin.getElem_fin] at hl; rw [hl]
          have : (⟨sk + 20 + (Q.paths.length - 1), by omega⟩ : Fin w) = Rf := Fin.ext (by dsimp only [Rf]; omega)
          rwa [this]
  have hW_ext_ex : ∃ (W_ext : Path),
      W_ext.IsPathIn S.graph {x | x < S.graph.n} {e | e < S.graph.m} ∧
      (∀ x ∈ W_ext.inner, x ∉ S.sites) ∧
      (∀ x ∈ W_ext.verts, x ∉ Z) ∧
      (∀ x ∈ W_ext.verts, x ∉ (D.pO L).verts ∧ x ∉ (D.pO Rf).verts) ∧
      (W_ext.first ∈ XQ ∨ W_ext.first ∈ YQ) ∧
      W_ext.first ≠ D.xs L ∧ W_ext.first ≠ D.xs Rf ∧ W_ext.first ≠ D.ys L ∧ W_ext.first ≠ D.ys Rf ∧
      W_ext.last = v := by
    have hlist_to_ext : ∀ (W : List ℕ) (a : ℕ),
        IsSimplePath S.graph.adj W → W.head? = some a → W.getLast? = some v →
        (∀ x ∈ W, x < S.graph.n ∧ x ∉ Z) →
        (∀ x ∈ W, x ∉ (D.pO L).verts ∧ x ∉ (D.pO Rf).verts) →
        (∀ x ∈ pathInner W, x ∉ S.sites) →
        (a ∈ XQ ∨ a ∈ YQ) → a ≠ D.xs L → a ≠ D.xs Rf → a ≠ D.ys L → a ≠ D.ys Rf →
        ∃ W_ext : Path,
          W_ext.IsPathIn S.graph {x | x < S.graph.n} {e | e < S.graph.m} ∧
          (∀ x ∈ W_ext.inner, x ∉ S.sites) ∧
          (∀ x ∈ W_ext.verts, x ∉ Z) ∧
          (∀ x ∈ W_ext.verts, x ∉ (D.pO L).verts ∧ x ∉ (D.pO Rf).verts) ∧
          (W_ext.first ∈ XQ ∨ W_ext.first ∈ YQ) ∧
          W_ext.first ≠ D.xs L ∧ W_ext.first ≠ D.xs Rf ∧ W_ext.first ≠ D.ys L ∧ W_ext.first ≠ D.ys Rf ∧
          W_ext.last = v := by
      intro W a hWp' hWh hWt hWlt hWdisj hWin haXY h1 h2 h3 h4
      obtain ⟨W_ext, hWep, hWev, _⟩ := list_to_path_in hWp'.1 hWp'.2.1 (fun x hx => (hWlt x hx).1)
        (fun _ => True) (fun k hk => by
          obtain ⟨_, e, he, hjo⟩ := hWp'.2.2 k hk
          rcases List.mem_iff_getElem.mp he with ⟨idx, hidx, hge⟩
          exact ⟨⟨idx, hidx⟩, trivial, by rw [show S.graph.edge ⟨idx, hidx⟩ = e from hge]; exact hjo⟩)
      have hWf : W_ext.first = a := by
        rw [← path_verts_zero_ni hWep.1]
        have h0 := List.head?_eq_some_head hWp'.1; rw [hWh, List.head_eq_getElem_zero] at h0
        simpa [hWev] using Option.some.inj h0.symm
      have hWl : W_ext.last = v := by
        rw [← path_verts_last_ni hWep.1]
        have h0 := List.getLast?_eq_getLast_of_ne_nil hWp'.1; rw [hWt, List.getLast_eq_getElem] at h0
        simpa [hWev] using Option.some.inj h0.symm
      exact ⟨W_ext, hWep, fun x hx => hWin x (by simpa [Path.inner, pathInner, hWev] using hx),
        fun x hx => (hWlt x (hWev ▸ hx)).2, fun x hx => hWdisj x (hWev ▸ hx),
        hWf ▸ haXY, hWf ▸ h1, hWf ▸ h2, hWf ▸ h3, hWf ▸ h4, hWl⟩
    by_cases hu_bank : u ∈ XQ ∨ u ∈ YQ
    · exact hlist_to_ext W0 u hW0p hW0h hW0t hW0_ltZ hW0_disj_LR
        (fun x hx hxS => hW0_in x hx (Or.inr hxS)) hu_bank
        (fun h => huCore.2 ((hQ_bd u).mpr (Or.inl (h ▸ D.hpO_first L ▸ path_first_mem_ni (D.hpO_path L).1.1))))
        (fun h => huCore.2 ((hQ_bd u).mpr (Or.inr (h ▸ D.hpO_first Rf ▸ path_first_mem_ni (D.hpO_path Rf).1.1))))
        (fun h => huCore.2 ((hQ_bd u).mpr (Or.inl (h ▸ D.hpO_last L ▸ path_last_mem_ni (D.hpO_path L).1.1))))
        (fun h => huCore.2 ((hQ_bd u).mpr (Or.inr (h ▸ D.hpO_last Rf ▸ path_last_mem_ni (D.hpO_path Rf).1.1))))
    · -- `u ∉ XQ ∪ YQ`, so `u ∈ (D.pO i).inner` for some `L < i < Rf`!
      have huP : ∃ p ∈ Q.paths, u ∈ p.verts := by
        exact huCore.1.elim id (fun h => (hu_bank h).elim)
      rcases huP with ⟨p, hpm, hup⟩
      rcases List.mem_iff_getElem.mp hpm with ⟨t, ht, rfl⟩
      let i : Fin w := ⟨sk + 20 + t, by omega⟩
      have hi_verts : (Q.paths[t]'ht).verts = (D.pO i).verts := (hQ_props ⟨t, ht⟩).1
      rw [hi_verts] at hup
      have hi_gtL : L.1 < i.1 := by
        by_contra hle; have heq : i = L := Fin.ext (by dsimp only [i, L] at *; omega)
        exact huCore.2 ((hQ_bd u).mpr (Or.inl (heq ▸ hup)))
      have hi_ltR : i.1 < Rf.1 := by
        by_contra hge; have heq : i = Rf := Fin.ext (by dsimp only [i, Rf] at *; omega)
        exact huCore.2 ((hQ_bd u).mpr (Or.inr (heq ▸ hup)))
      have hxs_i_XQ : D.xs i ∈ XQ := by
        have h1 := D.xs_idxOf_strictMono hS hP
        exact (mem_subSlice_iff (le_of_lt (h1 hLR)) (List.idxOf_lt_length_iff.mpr (D.xs_mem_X Rf)) _).mpr
          ⟨X.idxOf (D.xs i), le_of_lt (h1 (Fin.mk_lt_mk.mpr hi_gtL)),
           le_of_lt (h1 (Fin.mk_lt_mk.mpr hi_ltR)), List.idxOf_lt_length_iff.mpr (D.xs_mem_X i), List.getElem_idxOf _⟩
      have hys_i_YQ : D.ys i ∈ YQ := by
        have h1 := D.ys_idxOf_strictAnti hS hP
        exact (mem_subSlice_iff (le_of_lt (h1 hLR)) (List.idxOf_lt_length_iff.mpr (D.ys_mem_Y L)) _).mpr
          ⟨Y.idxOf (D.ys i), le_of_lt (h1 (Fin.mk_lt_mk.mpr hi_ltR)),
           le_of_lt (h1 (Fin.mk_lt_mk.mpr hi_gtL)), List.idxOf_lt_length_iff.mpr (D.ys_mem_Y i), List.getElem_idxOf _⟩
      have hu_ne_first : u ≠ (D.pO i).first := fun h => hu_bank (Or.inl (h ▸ D.hpO_first i ▸ hxs_i_XQ))
      have hu_ne_last : u ≠ (D.pO i).last := fun h => hu_bank (Or.inr (h ▸ D.hpO_last i ▸ hys_i_YQ))
      rcases List.mem_iff_getElem.mp hup with ⟨ku, hku, hgu⟩
      have hku_lt_last : ku < (D.pO i).verts.length - 1 := by
        by_contra hge; apply hu_ne_last; rw [← hgu, ← path_verts_last_ni (D.hpO_path i).1.1]; congr 1; omega
      let Pref := (pathSlice (D.pO i) 0 ku (Nat.zero_le _) hku).verts
      have hPp_in := pathSlice_isPathIn (D.hpO_path i).1 (Nat.zero_le _) hku
      have hPp : IsSimplePath S.graph.adj Pref := ⟨hPp_in.1, hPp_in.2.1, fun k hk => path_adj_step_ni hPp_in k hk⟩
      have hPh : Pref.head? = some (D.xs i) := by
        rw [List.head?_eq_some_head hPp.1, List.head_eq_getElem_zero]
        simp only [Pref, pathSlice_getElem, Nat.add_zero]
        rw [path_verts_zero_ni (D.hpO_path i).1.1, D.hpO_first i]
      have hPt : Pref.getLast? = some u := by
        rw [List.getLast?_eq_getLast_of_ne_nil hPp.1, List.getLast_eq_getElem]
        simp only [Pref, pathSlice_length, pathSlice_getElem, Nat.zero_add, Nat.sub_zero, Nat.add_sub_cancel]
        exact congrArg some hgu
      have hPsub : ∀ x ∈ Pref, x ∈ (D.pO i).verts := fun x hx => by
        rcases (pathSlice_verts_mem _ _ x).mp hx with ⟨m, _, _, hm, rfl⟩; exact List.getElem_mem hm
      have hinter : ∀ x ∈ Pref, x ∈ W0 → x = u := by
        intro x hxP hxW
        by_contra hxu
        by_cases hxv : x = v
        · subst x; exact hmiss_v i (by omega) (by omega) (hPsub v hxP)
        · exact hW0_in x ((mem_pathInner_iff_ni hW0p.2.1 hW0h hW0t x).mpr ⟨hxW, hxu, hxv⟩)
            (Or.inl ⟨Q.paths[t]'ht, List.getElem_mem ht, hi_verts.symm ▸ hPsub x hxP⟩)
      obtain ⟨hSp, hSh, hSt, hSm⟩ := simplePath_splice_ni hPp hW0p hPt hW0h hinter
      have hi_clean : i ∉ 𝒴 := by
        have hi_eq : (⟨sk + (20 + t), by omega⟩ : Fin w) = i := Fin.ext (by dsimp only [i]; omega)
        exact hi_eq ▸ hclean (20 + t) (by omega) (by omega)
      have hne_iL : i ≠ L := fun h => by have := congrArg Fin.val h; omega
      have hne_iR : i ≠ Rf := fun h => by have := congrArg Fin.val h; omega
      have hu_not_site : u ∉ S.sites := by
        have hku0 : 0 < ku := Nat.pos_of_ne_zero fun h => hu_ne_first (by rw [← hgu, ← path_verts_zero_ni (D.hpO_path i).1.1]; congr 1)
        have hin : (D.pO i).verts[ku]'hku ∈ (D.pO i).inner := by
          unfold Path.inner; rw [List.mem_iff_getElem]
          refine ⟨ku - 1, by rw [List.length_dropLast, List.length_tail]; omega, ?_⟩
          rw [List.getElem_dropLast, List.getElem_tail]; congr 1; omega
        exact hgu ▸ (D.hpO_path i).2 _ hin
      refine hlist_to_ext (Pref ++ W0.tail) (D.xs i) hSp (hSh.trans hPh) (hSt.trans hW0t)
        (fun x hx => by
          rcases (hSm x).mp hx with hP' | hW'
          · exact ⟨(D.hpO_path i).1.2.2.2.1 x (hPsub x hP'), hpO_noZ i hi_clean x (hPsub x hP')⟩
          · exact hW0_ltZ x hW')
        (fun x hx => by
          rcases (hSm x).mp hx with hP' | hW'
          · exact ⟨Set.disjoint_left.mp (D.hpO_disj i L hne_iL) (hPsub x hP'),
                   Set.disjoint_left.mp (D.hpO_disj i Rf hne_iR) (hPsub x hP')⟩
          · exact hW0_disj_LR x hW')
        (fun x hx hxS => by
          obtain ⟨hxM, hxf, hxl⟩ := (mem_pathInner_iff_ni hSp.2.1 (hSh.trans hPh) (hSt.trans hW0t) x).mp hx
          rcases (hSm x).mp hxM with hP' | hW'
          · rcases (pathSlice_verts_mem _ _ x).mp hP' with ⟨m, _, hm2, hm, rfl⟩
            have hm0 : 0 < m := Nat.pos_of_ne_zero fun h => hxf (by subst h; rw [path_verts_zero_ni (D.hpO_path i).1.1, D.hpO_first i])
            have hin : (D.pO i).verts[m]'hm ∈ (D.pO i).inner := by
              unfold Path.inner; rw [List.mem_iff_getElem]
              refine ⟨m - 1, by rw [List.length_dropLast, List.length_tail]; omega, ?_⟩
              rw [List.getElem_dropLast, List.getElem_tail]; congr 1; omega
            exact (D.hpO_path i).2 _ hin hxS
          · by_cases hxu : x = u
            · exact hu_not_site (hxu ▸ hxS)
            · exact hW0_in x ((mem_pathInner_iff_ni hW0p.2.1 hW0h hW0t x).mpr ⟨hW', hxu, hxl⟩) (Or.inr hxS))
        (Or.inl hxs_i_XQ)
        (fun h => hne_iL ((D.xs_idxOf_strictMono hS hP).injective (by rw [h])))
        (fun h => hne_iR ((D.xs_idxOf_strictMono hS hP).injective (by rw [h])))
        (fun heq => Set.disjoint_left.mp hP.2.2.2.2.1 (D.xs_mem_X i) (heq ▸ D.ys_mem_Y L))
        (fun heq => Set.disjoint_left.mp hP.2.2.2.2.1 (D.xs_mem_X i) (heq ▸ D.ys_mem_Y Rf))
  -- Step 3: Apply `escape_has_strip_jump` to get `J` from `InnerSide D L Rf` to `OuterSide D L Rf`!
  rcases hW_ext_ex with ⟨W_ext, hWep, hWe_in, hWe_noZ, hWe_disj, haXY, ha1, ha2, ha3, ha4, hWe_l⟩
  obtain ⟨J, hJp, hJlen, hJCI, hJin, ⟨uJ, huJ_in, hJh⟩, ⟨vJ, hvJ_out, hJt⟩⟩ :=
    escape_has_strip_jump hS hCyl (by omega) hP D (L := L) (Rf := Rf)
      (by dsimp only [L]; omega) hLR (by dsimp only [Rf]; omega)
      ⟨hWep, hWe_in⟩ hWe_noZ hWe_disj haXY ⟨ha1, ha2, ha3, ha4⟩ (hWe_l ▸ hvS) (hWe_l ▸ ⟨hvNotX, hvNotY⟩)
  -- Extract indices `j₁ ∈ [L .. Rf]` (`∉ 𝒴`!) and `j₂` (`≤ L` or `≥ Rf`)!
  have hj1_ex : ∃ j₁ : Fin w, L.1 ≤ j₁.1 ∧ j₁.1 ≤ Rf.1 ∧ uJ ∈ D.innerHVerts j₁ := by
    rcases huJ_in with ⟨j, h1, h2, hj⟩ | ⟨hX, _⟩ | ⟨hY, _⟩
    · exact ⟨j, by omega, by omega, hj⟩
    · exact ⟨L, le_rfl, le_of_lt hLR, Or.inr (Or.inl hX)⟩
    · exact ⟨Rf, le_of_lt hLR, le_rfl, Or.inr (Or.inr hY)⟩
  have hj2_ex : ∃ j₂ : Fin w, (j₂.1 ≤ L.1 ∨ Rf.1 ≤ j₂.1) ∧ vJ ∈ D.innerHVerts j₂ := by
    rcases hvJ_out with ⟨j, h1, hj⟩ | ⟨hY, _⟩ | ⟨hX, _⟩
    · exact ⟨j, by omega, hj⟩
    · exact ⟨L, Or.inl le_rfl, Or.inr (Or.inr hY)⟩
    · exact ⟨Rf, Or.inr le_rfl, Or.inr (Or.inl hX)⟩
  obtain ⟨j₁, hj1_lo, hj1_hi, huJ_H1⟩ := hj1_ex
  obtain ⟨j₂, hj2_out, hvJ_H2⟩ := hj2_ex
  have hj1_clean : j₁ ∉ 𝒴 := by
    have hlo : sk + 20 ≤ j₁.1 := hj1_lo
    have hhi : j₁.1 ≤ sk + 20 + w' - 1 := hj1_hi
    have h := hclean (j₁.1 - sk) (by omega) (by omega)
    have heq : (⟨sk + (j₁.1 - sk), by omega⟩ : Fin w) = j₁ := Fin.ext (by dsimp; omega)
    exact heq ▸ h
  have hnot_indep : ¬ SeqIndep j₁ j₂ := fun hind =>
    hj1_clean (hno_jumps J j₁ j₂ hJp hJlen (fun x hx => ⟨(hJCI x hx).1, (hJCI x hx).2.1⟩)
      hJin ⟨uJ, huJ_H1, hJh⟩ ⟨vJ, hvJ_H2, hJt⟩ hind).1
  have hdist1 : j₁.1 ≤ j₂.1 + 1 ∧ j₂.1 ≤ j₁.1 + 1 := by
    unfold SeqIndep at hnot_indep; omega
  -- Step 4: Route across `b = L` (if `j₂ ≤ L`) or `b = Rf` (if `Rf ≤ j₂`), then extend from `C 0` to `C 15`!
  have hbuild_cross : ∀ (b : Fin w) (J' : List ℕ) (ja jb : Fin w) (u' v' : ℕ)
      (hb_LR : b = L ∨ b = Rf),
      IsSimplePath S.graph.adj J' → 2 ≤ J'.length →
      (∀ x ∈ J', x ∈ CI0.verts ∧ x ∉ Z ∧ x ∉ (D.pO b).verts) →
      (∀ x ∈ pathInner J', ∀ j : Fin w, x ∉ D.innerHVerts j) →
      sk + 19 ≤ ja.1 → ja.1 ≤ sk + 20 + w' →
      sk + 19 ≤ jb.1 → jb.1 ≤ sk + 20 + w' →
      J'.head? = some u' → J'.getLast? = some v' →
      u' ∈ D.innerHVerts ja → v' ∈ D.innerHVerts jb →
      (u' ∈ D.innerHVerts ⟨b.1 + 1, by rcases hb_LR with rfl | rfl <;> dsimp only [L, Rf] <;> omega⟩ ∨
        (u' ∈ D.ring0Arc ⟨b.1, by omega⟩ ∧ u' ∉ (D.pO b).verts)) →
      (v' ∈ D.innerHVerts ⟨b.1 - 1, by rcases hb_LR with rfl | rfl <;> dsimp only [L, Rf] <;> omega⟩ ∨
        (v' ∈ D.ring0Arc ⟨2 * w - 1 - b.1, by omega⟩ ∧ v' ∉ (D.pO b).verts)) →
      ∃ (topL topR botL botR : Fin w) (X1 X2 J_out : List ℕ) (o₁ o₂ : Fin w),
        sk + 19 ≤ topL.1 ∧ topL < topR ∧ topR.1 ≤ sk + 20 + w' ∧
        sk + 19 ≤ botL.1 ∧ botL < botR ∧ botR.1 ≤ sk + 20 + w' ∧
        IsSimplePath S.graph.adj X1 ∧ (∀ v ∈ X1, v < S.graph.n) ∧ (∀ v ∈ X1, v ∈ CI15.verts) ∧
        IsSimplePath S.graph.adj X2 ∧ (∀ v ∈ X2, v < S.graph.n) ∧ (∀ v ∈ X2, v ∈ CI15.verts) ∧
        (∀ v ∈ X1, v ∉ X2) ∧
        X1.head? = some ((D.pO topL).verts[D.xLo topL r15]'(by have := D.hxy_ord topL r15; omega)) ∧
        X1.getLast? = some ((D.pO botR).verts[D.yHi botR r15]'(D.hxy_ord botR r15).2.2.2.2) ∧
        X2.head? = some ((D.pO topR).verts[D.xLo topR r15]'(by have := D.hxy_ord topR r15; omega)) ∧
        X2.getLast? = some ((D.pO botL).verts[D.yHi botL r15]'(D.hxy_ord botL r15).2.2.2.2) ∧
        IsSimplePath S.graph.adj J_out ∧ 2 ≤ J_out.length ∧
        (∀ v ∈ J_out, v ∈ CI0.verts ∧ v ∉ Z) ∧
        (∀ v ∈ pathInner J_out, ∀ j : Fin w, v ∉ D.innerHVerts j) ∧
        sk + 19 ≤ o₁.1 ∧ o₁.1 ≤ sk + 20 + w' ∧
        sk + 19 ≤ o₂.1 ∧ o₂.1 ≤ sk + 20 + w' ∧
        (∃ u ∈ D.innerHVerts o₁, J_out.head? = some u) ∧
        (∃ v ∈ D.innerHVerts o₂, J_out.getLast? = some v) ∧
        (∀ v, (v ∈ X1 ∨ v ∈ X2) →
          (∃ col : Fin w, sk + 19 ≤ col.1 ∧ col.1 ≤ sk + 20 + w' ∧
            (v ∈ (D.pO col).verts ∨ v ∈ D.innerHVerts col)) ∨
          v ∈ pathInner J_out) := by
    intro b J' ja jb u' v' hb_LR hJ'p hJ'len hJ'CI hJ'in hja1 hja2 hjb1 hjb2 hJ'h hJ't hu'ja hv'jb hu'R hv'L
    have hb_rng : sk + 20 ≤ b.1 ∧ b.1 ≤ sk + 20 + w' - 1 := by
      rcases hb_LR with rfl | rfl <;> dsimp only [L, Rf] <;> omega
    let bP : Fin w := ⟨b.1 - 1, by omega⟩
    let bN : Fin w := ⟨b.1 + 1, by omega⟩
    obtain ⟨E1, hE1p, hE1h, hE1t, hE1sub⟩ := route_to_xLo0_right D (b := b) (by omega) hu'R
    obtain ⟨E2, hE2p, hE2h, hE2t, hE2sub⟩ := route_to_yHi0_left D (b := b) (by omega) hv'L
    -- Concatenate `E1 ++ J'.tail ++ E2.tail` and shortcut to a simple path `X2_0` inside `CI0 \ pO b`!
    have hcat2 : ∀ (P1 P2 : List ℕ) (a m c : ℕ),
        IsSimplePath S.graph.adj P1 → IsSimplePath S.graph.adj P2 →
        P1.head? = some a → P1.getLast? = some m → P2.head? = some m → P2.getLast? = some c →
        ∃ Q : List ℕ, IsSimplePath S.graph.adj Q ∧ Q.head? = some a ∧ Q.getLast? = some c ∧
          ∀ x ∈ Q, x ∈ P1 ∨ x ∈ P2 := by
      intro P1 P2 a m c h1p h2p h1h h1t h2h h2t
      cases h2eq : P2 with
      | nil => exact (h2p.1 h2eq).elim
      | cons p0 ps =>
        rw [h2eq] at h2p h2h h2t
        have hp0 : p0 = m := Option.some.inj h2h; subst p0
        have h1l : P1[P1.length - 1]'(by have := List.length_pos_of_ne_nil h1p.1; omega) = m := by
          rw [List.getLast?_eq_getLast_of_ne_nil h1p.1, List.getLast_eq_getElem] at h1t; exact Option.some.inj h1t
        have hadj : ∀ k (hk : k + 1 < (P1 ++ ps).length), S.graph.adj.Adj ((P1 ++ ps)[k]'(by omega)) ((P1 ++ ps)[k + 1]'hk) := by
          intro k hk; simp only [List.length_append] at hk
          by_cases h1 : k + 1 < P1.length
          · rw [List.getElem_append_left (by omega), List.getElem_append_left h1]; exact h1p.2.2 k h1
          · by_cases h2 : k + 1 = P1.length
            · rw [List.getElem_append_left (by omega), List.getElem_append_right (by omega)]
              have hk1 : P1[k]'(by omega) = m := by rw [← h1l]; congr 1; omega
              have h0 : k + 1 - P1.length = 0 := by omega
              rw [hk1]; simp only [h0]; exact h2p.2.2 0 (by simp; omega)
            · rw [List.getElem_append_right (by omega), List.getElem_append_right (by omega)]
              have hidx : k + 1 - P1.length = (k - P1.length) + 1 := by omega
              have hst := h2p.2.2 (k - P1.length + 1) (by simp; omega)
              simp only [List.getElem_cons_succ] at hst; simpa only [hidx] using hst
        obtain ⟨Q, hQp, hQh, hQt, hQsub, _⟩ := shortcut_walk_list (P1 ++ ps) (List.append_ne_nil_of_left_ne_nil h1p.1 _) hadj
        exact ⟨Q, hQp, hQh.trans (by rw [List.head?_append_of_ne_nil _ h1p.1]; exact h1h),
          hQt.trans (by
            cases ps with
            | nil => rw [List.append_nil, h1t]; simpa using h2t
            | cons b bs => rw [List.getLast?_append_of_ne_nil _ (List.cons_ne_nil b bs)]; simpa using h2t),
          fun x hx => (List.mem_append.mp (hQsub x hx)).elim Or.inl (fun h => Or.inr (List.mem_cons_of_mem _ h))⟩
    obtain ⟨M12, hM12p, hM12h, hM12t, hM12sub⟩ := hcat2 E1 J' _ u' v' hE1p hJ'p hE1h hE1t hJ'h hJ't
    obtain ⟨X2_0, hX20p, hX20h, hX20t, hX20sub⟩ := hcat2 M12 E2 _ v' _ hM12p hE2p hM12h hM12t hE2h hE2t
    -- Extend `X2_0` at head by `(D.pO bN)[xLo 15 .. xLo 0]` and at tail by `(D.pO bP)[yHi 0 .. yHi 15]`!
    have h0_15 : r0 < r15 := Fin.mk_lt_mk.mpr (by omega)
    have hCI0_sub_CI15 : ∀ x ∈ CI0.verts, x ∈ CI15.verts := fun x hx => by
      have hmono := (hN.fullTrace_inner_mono arcChoice (le_of_lt h0_15)).1
      rcases hx with hI | hC
      · exact Or.inl (hmono hI)
      · have hnotO := Set.disjoint_left.mp (T.lemma_10_3_part1 hR hCyl arcChoice hN h0_15).1 (Or.inr hC)
        have hpart15 := T.inner_outer_partition hR hCyl arcChoice
          (T.fullTrace_isCycle hR (hN.grounded r15) (hN.avoids_center r15)) (hN.separates r15)
        have hx_u : x ∈ (T.innerSubgraph arcChoice (T.fullTrace hR (hN.grounded r15) (hN.avoids_center r15))).verts ∪
            (T.outerSubgraph arcChoice (T.fullTrace hR (hN.grounded r15) (hN.avoids_center r15))).verts := by
          rw [hpart15.2.2.2.1]; exact (hN.grounded r0).1.2.2.2.2.1 x hC
        exact hx_u.elim Or.inl (fun hO15 => (hnotO (Or.inl hO15)).elim)
    let TopExt := (pathSlice (D.pO bN) (D.xLo bN r15) (D.xLo bN r0)
      (by have := D.hxy_ring_ord bN h0_15; have := D.hxy_ord bN r15; omega)
      (by have := D.hxy_ord bN r0; omega)).verts
    let BotExt := (pathSlice (D.pO bP) (D.yHi bP r0) (D.yHi bP r15)
      (by have := D.hxy_ring_ord bP h0_15; have := D.hxy_ord bP r15; omega)
      (D.hxy_ord bP r15).2.2.2.2).verts
    have hTop_in := pathSlice_isPathIn (D.hpO_path bN).1
      (by have := D.hxy_ring_ord bN h0_15; have := D.hxy_ord bN r15; omega : D.xLo bN r15 ≤ D.xLo bN r0)
      (by have := D.hxy_ord bN r0; omega)
    have hBot_in := pathSlice_isPathIn (D.hpO_path bP).1
      (by have := D.hxy_ring_ord bP h0_15; have := D.hxy_ord bP r15; omega : D.yHi bP r0 ≤ D.yHi bP r15)
      (D.hxy_ord bP r15).2.2.2.2
    have hTop_p : IsSimplePath S.graph.adj TopExt := ⟨hTop_in.1, hTop_in.2.1, fun k hk => path_adj_step_ni hTop_in k hk⟩
    have hBot_p : IsSimplePath S.graph.adj BotExt := ⟨hBot_in.1, hBot_in.2.1, fun k hk => path_adj_step_ni hBot_in k hk⟩
    have hTop_h : TopExt.head? = some ((D.pO bN).verts[D.xLo bN r15]'(by have := D.hxy_ord bN r15; omega)) := by
      rw [List.head?_eq_some_head hTop_p.1, List.head_eq_getElem_zero]; simp [TopExt, pathSlice_getElem]
    have hTop_t : TopExt.getLast? = some ((D.pO bN).verts[D.xLo bN r0]'(by have := D.hxy_ord bN r0; omega)) := by
      rw [List.getLast?_eq_getLast_of_ne_nil hTop_p.1, List.getLast_eq_getElem]
      simp only [TopExt, pathSlice_length, pathSlice_getElem]; congr 2; have := D.hxy_ring_ord bN h0_15; have := D.hxy_ord bN r15; omega
    have hBot_h : BotExt.head? = some ((D.pO bP).verts[D.yHi bP r0]'(D.hxy_ord bP r0).2.2.2.2) := by
      rw [List.head?_eq_some_head hBot_p.1, List.head_eq_getElem_zero]; simp [BotExt, pathSlice_getElem]
    have hBot_t : BotExt.getLast? = some ((D.pO bP).verts[D.yHi bP r15]'(D.hxy_ord bP r15).2.2.2.2) := by
      rw [List.getLast?_eq_getLast_of_ne_nil hBot_p.1, List.getLast_eq_getElem]
      simp only [BotExt, pathSlice_length, pathSlice_getElem]; congr 2; have := D.hxy_ring_ord bP h0_15; have := D.hxy_ord bP r15; omega
    obtain ⟨X2a, hX2ap, hX2ah, hX2at, hX2asub⟩ := hcat2 TopExt X2_0 _ _ _ hTop_p hX20p hTop_h hTop_t hX20h hX20t
    obtain ⟨X2, hX2p, hX2h, hX2t, hX2sub⟩ := hcat2 X2a BotExt _ _ _ hX2ap hBot_p hX2ah hX2at hBot_h hBot_t
    let X1 := (pathSlice (D.pO b) (D.xLo b r15) (D.yHi b r15)
      (by have := D.hxy_ord b r15; omega) (D.hxy_ord b r15).2.2.2.2).verts
    have hX1_in := pathSlice_isPathIn (D.hpO_path b).1
      (by have := D.hxy_ord b r15; omega : D.xLo b r15 ≤ D.yHi b r15) (D.hxy_ord b r15).2.2.2.2
    have hX1p : IsSimplePath S.graph.adj X1 := ⟨hX1_in.1, hX1_in.2.1, fun k hk => path_adj_step_ni hX1_in k hk⟩
    have hX1_sub_pOb : ∀ x ∈ X1, x ∈ (D.pO b).verts := fun x hx => by
      rcases (pathSlice_verts_mem _ _ x).mp hx with ⟨m, _, _, hm, rfl⟩; exact List.getElem_mem hm
    have hX1_CI15 : ∀ x ∈ X1, x ∈ CI15.verts := fun x hx => by
      rcases (pathSlice_verts_mem _ _ x).mp hx with ⟨m, h1, h2, hm, rfl⟩; exact D.hxy_closedInner b r15 m hm ⟨h1, h2⟩
    have hX1_lt : ∀ x ∈ X1, x < S.graph.n := fun x hx => (D.hpO_path b).1.2.2.2.1 x (hX1_sub_pOb x hx)
    have hX2_props : ∀ x ∈ X2, x < S.graph.n ∧ x ∈ CI15.verts ∧ x ∉ (D.pO b).verts ∧
        ((∃ col : Fin w, sk + 19 ≤ col.1 ∧ col.1 ≤ sk + 20 + w' ∧ (x ∈ (D.pO col).verts ∨ x ∈ D.innerHVerts col)) ∨
          x ∈ pathInner J') := by
      intro x hx
      have hne_Nb : bN ≠ b := fun h => by have := congrArg Fin.val h; dsimp only [bN] at this; omega
      have hne_Pb : bP ≠ b := fun h => by have := congrArg Fin.val h; dsimp only [bP] at this; omega
      rcases hX2sub x hx with hx2a | hxBot
      · rcases hX2asub x hx2a with hxTop | hx20
        · rcases (pathSlice_verts_mem _ _ x).mp hxTop with ⟨m, h1, h2, hm, rfl⟩
          have ho15 := D.hxy_ord bN r15; have hord := D.hxy_ring_ord bN h0_15; have ho0 := D.hxy_ord bN r0
          exact ⟨(D.hpO_path bN).1.2.2.2.1 _ (List.getElem_mem hm),
            D.hxy_closedInner bN r15 m hm ⟨h1, by omega⟩,
            Set.disjoint_left.mp (D.hpO_disj bN b hne_Nb) (List.getElem_mem hm),
            Or.inl ⟨bN, by dsimp only [bN]; omega, by dsimp only [bN]; omega, Or.inl (List.getElem_mem hm)⟩⟩
        · rcases hX20sub x hx20 with hxM12 | hxE2
          · rcases hM12sub x hxM12 with hxE1 | hxJ'
            · obtain ⟨h1, h2, h3, h4⟩ := hE1sub x hxE1
              refine ⟨h1, hCI0_sub_CI15 x h2, h3, Or.inl ?_⟩
              rcases h4 with hN' | hb'
              · exact ⟨bN, by dsimp only [bN]; omega, by dsimp only [bN]; omega, Or.inr hN'⟩
              · exact ⟨b, by omega, by omega, Or.inr hb'⟩
            · obtain ⟨hCIx, _, hnotb⟩ := hJ'CI x hxJ'
              have hx_lt : x < S.graph.n := by
                rcases hCIx with hI | hC
                · exact (T.inner_outer_partition hR hCyl arcChoice
                    (T.fullTrace_isCycle hR (hN.grounded r0) (hN.avoids_center r0)) (hN.separates r0)).1.1 x hI
                · exact (hN.grounded r0).1.2.2.2.2.1 x hC
              refine ⟨hx_lt, hCI0_sub_CI15 x hCIx, hnotb, ?_⟩
              by_cases hxu : x = u'
              · exact Or.inl ⟨ja, hja1, hja2, Or.inr (hxu ▸ hu'ja)⟩
              · by_cases hxv : x = v'
                · exact Or.inl ⟨jb, hjb1, hjb2, Or.inr (hxv ▸ hv'jb)⟩
                · exact Or.inr ((mem_pathInner_iff_ni hJ'p.2.1 hJ'h hJ't x).mpr ⟨hxJ', hxu, hxv⟩)
          · obtain ⟨h1, h2, h3, h4⟩ := hE2sub x hxE2
            refine ⟨h1, hCI0_sub_CI15 x h2, h3, Or.inl ?_⟩
            rcases h4 with hP' | hb'
            · exact ⟨bP, by dsimp only [bP]; omega, by dsimp only [bP]; omega, Or.inr hP'⟩
            · exact ⟨b, by omega, by omega, Or.inr hb'⟩
      · rcases (pathSlice_verts_mem _ _ x).mp hxBot with ⟨m, h1, h2, hm, rfl⟩
        have ho15 := D.hxy_ord bP r15; have hord := D.hxy_ring_ord bP h0_15; have ho0 := D.hxy_ord bP r0
        exact ⟨(D.hpO_path bP).1.2.2.2.1 _ (List.getElem_mem hm),
          D.hxy_closedInner bP r15 m hm ⟨by omega, h2⟩,
          Set.disjoint_left.mp (D.hpO_disj bP b hne_Pb) (List.getElem_mem hm),
          Or.inl ⟨bP, by dsimp only [bP]; omega, by dsimp only [bP]; omega, Or.inl (List.getElem_mem hm)⟩⟩
    refine ⟨b, bN, bP, b, X1, X2, J', ja, jb,
      by omega, Fin.mk_lt_mk.mpr (by omega), by dsimp only [bN]; omega,
      by dsimp only [bP]; omega, Fin.mk_lt_mk.mpr (by omega), by omega,
      hX1p, hX1_lt, hX1_CI15,
      hX2p, fun x hx => (hX2_props x hx).1, fun x hx => (hX2_props x hx).2.1,
      fun x hx1 hx2 => (hX2_props x hx2).2.2.1 (hX1_sub_pOb x hx1),
      by rw [List.head?_eq_some_head hX1p.1, List.head_eq_getElem_zero]; simp [X1, pathSlice_getElem],
      by rw [List.getLast?_eq_getLast_of_ne_nil hX1p.1, List.getLast_eq_getElem]
         simp only [X1, pathSlice_length, pathSlice_getElem]; congr 2; have := D.hxy_ord b r15; omega,
      hX2h, hX2t,
      hJ'p, hJ'len, fun x hx => ⟨(hJ'CI x hx).1, (hJ'CI x hx).2.1⟩, hJ'in,
      hja1, hja2, hjb1, hjb2, ⟨u', hu'ja, hJ'h⟩, ⟨v', hv'jb, hJ't⟩, fun x hx => ?_⟩
    rcases hx with hx1 | hx2
    · exact Or.inl ⟨b, by omega, by omega, Or.inl (hX1_sub_pOb x hx1)⟩
    · exact (hX2_props x hx2).2.2.2
  -- Pairwise disjointness of `D.innerHVerts`, factored once for both branches.
  have hdisj_inner : ∀ (a b : Fin w), a ≠ b → ∀ x ∈ D.innerHVerts a, x ∉ D.innerHVerts b := by
    intro a b hne x ha hb
    let ov := (D.ringCyc r0).verts.rotate (D.rot r0)
    have hov_nd : ov.Nodup := List.nodup_rotate.mpr (D.hringCyc_isCycle r0).2.2.1
    have harc_disj : ∀ (q₁ q₂ : Fin (2 * w)), q₁ ≠ q₂ → ∀ y ∈ D.ring0Arc q₁, y ∉ D.ring0Arc q₂ := by
      intro q₁ q₂ hne_q y h1 h2
      unfold OrthTransData.ring0Arc at h1 h2; simp only [List.mem_ofFn] at h1 h2
      rcases h1 with ⟨⟨d1, hd1⟩, rfl⟩; rcases h2 with ⟨⟨d2, hd2⟩, heq⟩
      have hteq := (hov_nd.getElem_inj_iff).mp heq.symm
      rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne_q) with hlt | hlt
      · have hq1 : q₁.1 + 1 < 2 * w := by have := q₂.2; omega
        rw [dite_eq_left hq1] at hd1
        have hle : D.cLo ⟨0, hs⟩ ⟨q₁.1 + 1, hq1⟩ ≤ D.cLo ⟨0, hs⟩ q₂ := by
          by_cases h : q₁.1 + 1 = q₂.1
          · have : (⟨q₁.1 + 1, hq1⟩ : Fin (2 * w)) = q₂ := Fin.ext h; rw [this]
          · have := D.hc_strict ⟨0, hs⟩ (show (⟨q₁.1 + 1, hq1⟩ : Fin (2 * w)) < q₂ from Fin.mk_lt_mk.mpr (by omega))
            have := (D.hc_bounds ⟨0, hs⟩ ⟨q₁.1 + 1, hq1⟩).1; omega
        have hpos : D.cLo ⟨0, hs⟩ q₁ < D.cLo ⟨0, hs⟩ ⟨q₁.1 + 1, hq1⟩ := by
          have := D.hc_strict ⟨0, hs⟩ (show q₁ < ⟨q₁.1 + 1, hq1⟩ from Fin.mk_lt_mk.mpr (by omega))
          have := (D.hc_bounds ⟨0, hs⟩ q₁).1; omega
        dsimp only [r0, Fin.val_cast] at *; omega
      · have hq2 : q₂.1 + 1 < 2 * w := by have := q₁.2; omega
        rw [dite_eq_left hq2] at hd2
        have hle : D.cLo ⟨0, hs⟩ ⟨q₂.1 + 1, hq2⟩ ≤ D.cLo ⟨0, hs⟩ q₁ := by
          by_cases h : q₂.1 + 1 = q₁.1
          · have : (⟨q₂.1 + 1, hq2⟩ : Fin (2 * w)) = q₁ := Fin.ext h; rw [this]
          · have := D.hc_strict ⟨0, hs⟩ (show (⟨q₂.1 + 1, hq2⟩ : Fin (2 * w)) < q₁ from Fin.mk_lt_mk.mpr (by omega))
            have := (D.hc_bounds ⟨0, hs⟩ ⟨q₂.1 + 1, hq2⟩).1; omega
        have hpos : D.cLo ⟨0, hs⟩ q₂ < D.cLo ⟨0, hs⟩ ⟨q₂.1 + 1, hq2⟩ := by
          have := D.hc_strict ⟨0, hs⟩ (show q₂ < ⟨q₂.1 + 1, hq2⟩ from Fin.mk_lt_mk.mpr (by omega))
          have := (D.hc_bounds ⟨0, hs⟩ q₂).1; omega
        dsimp only [r0, Fin.val_cast] at *; omega
    have harc_C0 : ∀ (q : Fin (2 * w)) (y : ℕ), y ∈ D.ring0Arc q → y ∈ (C r0).verts := fun q y hy => by
      unfold OrthTransData.ring0Arc at hy; simp only [List.mem_ofFn] at hy
      rcases hy with ⟨⟨d, _⟩, rfl⟩; exact (D.hringCyc_verts r0 _).mp (List.mem_rotate.mp (List.getElem_mem _))
    have hPin_C0 : ∀ (i : Fin w) (y : ℕ), y ∈ (pathSlice (D.pO i) (D.xLo i r0) (D.yHi i r0)
        (by have := D.hxy_ord i r0; omega) (D.hxy_ord i r0).2.2.2.2).verts → y ∈ (C r0).verts →
        y ∈ D.ring0Arc ⟨i.1, by omega⟩ ∨ y ∈ D.ring0Arc ⟨2 * w - 1 - i.1, by omega⟩ := by
      intro i y hyP hyC
      rcases (pathSlice_verts_mem _ _ y).mp hyP with ⟨k, _, _, hk, rfl⟩
      rcases (D.hxy_mem_C i r0 k hk).mp hyC with hX | hY
      · left; obtain ⟨t, ht1, ht2, _, heq⟩ := (D.hc_mem_X r0 i _).mp ⟨k, hX.1, hX.2, hk, rfl⟩
        unfold OrthTransData.ring0Arc; simp only [List.mem_ofFn]
        have hhi : D.cHi r0 ⟨i.1, by omega⟩ ≤ (if h : i.1 + 1 < 2 * w then D.cLo r0 ⟨i.1 + 1, h⟩ - 1 else (D.ringCyc r0).verts.length - 1) := by
          split_ifs with h
          · have := D.hc_strict r0 (show (⟨i.1, by omega⟩ : Fin (2 * w)) < ⟨i.1 + 1, h⟩ from Fin.mk_lt_mk.mpr (by omega)); omega
          · have := D.hc_bounds r0 ⟨i.1, by omega⟩; omega
        dsimp only [r0] at hhi ht1 ht2 heq ⊢
        exact ⟨⟨t - D.cLo ⟨0, hs⟩ ⟨i.1, by omega⟩, by omega⟩, by simpa only [Fin.val_cast, Nat.add_sub_cancel' ht1] using heq⟩
      · right; obtain ⟨t, ht1, ht2, _, heq⟩ := (D.hc_mem_Y r0 i _).mp ⟨k, hY.1, hY.2, hk, rfl⟩
        unfold OrthTransData.ring0Arc; simp only [List.mem_ofFn]
        have hhi : D.cHi r0 ⟨2 * w - 1 - i.1, by omega⟩ ≤ (if h : 2 * w - 1 - i.1 + 1 < 2 * w then D.cLo r0 ⟨2 * w - 1 - i.1 + 1, h⟩ - 1 else (D.ringCyc r0).verts.length - 1) := by
          split_ifs with h
          · have := D.hc_strict r0 (show (⟨2 * w - 1 - i.1, by omega⟩ : Fin (2 * w)) < ⟨2 * w - 1 - i.1 + 1, h⟩ from Fin.mk_lt_mk.mpr (by omega)); omega
          · have := D.hc_bounds r0 ⟨2 * w - 1 - i.1, by omega⟩; omega
        dsimp only [r0] at hhi ht1 ht2 heq ⊢
        exact ⟨⟨t - D.cLo ⟨0, hs⟩ ⟨2 * w - 1 - i.1, by omega⟩, by omega⟩, by simpa only [Fin.val_cast, Nat.add_sub_cancel' ht1] using heq⟩
    have hne_v : a.1 ≠ b.1 := Fin.val_ne_of_ne hne
    have hqne : ∀ (p q : Fin (2 * w)), p.1 ≠ q.1 → p ≠ q := fun p q h he => h (congrArg Fin.val he)
    rcases ha with h1P | h1X | h1Y <;> rcases hb with h2P | h2X | h2Y
    · rcases (pathSlice_verts_mem _ _ x).mp h1P with ⟨_, _, _, hk1, rfl⟩
      rcases (pathSlice_verts_mem _ _ _).mp h2P with ⟨_, _, _, hk2, heq⟩
      exact Set.disjoint_left.mp (D.hpO_disj a b hne) (List.getElem_mem hk1) (heq ▸ List.getElem_mem hk2)
    · rcases hPin_C0 a x h1P (harc_C0 _ x h2X) with h | h <;> exact harc_disj _ _ (hqne _ _ (by dsimp only; omega)) x h h2X
    · rcases hPin_C0 a x h1P (harc_C0 _ x h2Y) with h | h <;> exact harc_disj _ _ (hqne _ _ (by dsimp only; omega)) x h h2Y
    · rcases hPin_C0 b x h2P (harc_C0 _ x h1X) with h | h <;> exact harc_disj _ _ (hqne _ _ (by dsimp only; omega)) x h1X h
    · exact harc_disj _ _ (hqne _ _ (by dsimp only; omega)) x h1X h2X
    · exact harc_disj _ _ (hqne _ _ (by dsimp only; omega)) x h1X h2Y
    · rcases hPin_C0 b x h2P (harc_C0 _ x h1Y) with h | h <;> exact harc_disj _ _ (hqne _ _ (by dsimp only; omega)) x h1Y h
    · exact harc_disj _ _ (hqne _ _ (by dsimp only; omega)) x h1Y h2X
    · exact harc_disj _ _ (hqne _ _ (by dsimp only; omega)) x h1Y h2Y
  -- Dispatch on `j₂ ≤ L` (breach across `L`) vs `Rf ≤ j₂` (breach across `Rf`)!
  rcases hj2_out with hj2_L | hj2_R
  · have hj1_le_L1 : j₁.1 ≤ L.1 + 1 := by omega
    have hj2_ge_L1 : L.1 - 1 ≤ j₂.1 := by omega
    have huJ_R' : uJ ∈ D.innerHVerts ⟨L.1 + 1, by dsimp only [L]; omega⟩ ∨ (uJ ∈ D.ring0Arc ⟨L.1, by omega⟩ ∧ uJ ∉ (D.pO L).verts) := by
      by_cases he : j₁.1 = L.1 + 1
      · left; have : j₁ = ⟨L.1 + 1, by dsimp only [L]; omega⟩ := Fin.ext he; exact this ▸ huJ_H1
      · right
        have hj1L : j₁ = L := Fin.ext (by omega)
        rcases huJ_in with ⟨j, h1, _, hj⟩ | hX | ⟨hY, _⟩
        · exact (hdisj_inner j L (fun h => by have := congrArg Fin.val h; omega) uJ hj (hj1L ▸ huJ_H1)).elim
        · exact hX
        · exact (hdisj_inner Rf L (fun h => by have := congrArg Fin.val h; omega) uJ (Or.inr (Or.inr hY)) (hj1L ▸ huJ_H1)).elim
    have hvJ_L' : vJ ∈ D.innerHVerts ⟨L.1 - 1, by dsimp only [L]; omega⟩ ∨ (vJ ∈ D.ring0Arc ⟨2 * w - 1 - L.1, by omega⟩ ∧ vJ ∉ (D.pO L).verts) := by
      by_cases he : j₂.1 = L.1 - 1
      · left; have : j₂ = ⟨L.1 - 1, by dsimp only [L]; omega⟩ := Fin.ext he; exact this ▸ hvJ_H2
      · right
        have hj2L : j₂ = L := Fin.ext (by omega)
        rcases hvJ_out with ⟨j, h1, hj⟩ | hY | ⟨hX, _⟩
        · exact (hdisj_inner j L (fun h => by have := congrArg Fin.val h; omega) vJ hj (hj2L ▸ hvJ_H2)).elim
        · exact hY
        · exact (hdisj_inner Rf L (fun h => by have := congrArg Fin.val h; omega) vJ (Or.inr (Or.inl hX)) (hj2L ▸ hvJ_H2)).elim
    exact hbuild_cross L J j₁ j₂ uJ vJ (Or.inl rfl) hJp hJlen
      (fun x hx => ⟨(hJCI x hx).1, (hJCI x hx).2.1, (hJCI x hx).2.2.1⟩) hJin
      (by dsimp only [L] at *; omega) (by dsimp only [L] at *; omega)
      (by dsimp only [L] at *; omega) (by dsimp only [L] at *; omega)
      hJh hJt huJ_H1 hvJ_H2 huJ_R' hvJ_L'
  · -- `Rf ≤ j₂`: reverse `J` and breach across `Rf`!
    have hj1_ge_R1 : Rf.1 - 1 ≤ j₁.1 := by omega
    have hj2_le_R1 : j₂.1 ≤ Rf.1 + 1 := by omega
    have hvJ_R' : vJ ∈ D.innerHVerts ⟨Rf.1 + 1, by dsimp only [Rf]; omega⟩ ∨ (vJ ∈ D.ring0Arc ⟨Rf.1, by omega⟩ ∧ vJ ∉ (D.pO Rf).verts) := by
      by_cases he : j₂.1 = Rf.1 + 1
      · left; have : j₂ = ⟨Rf.1 + 1, by dsimp only [Rf]; omega⟩ := Fin.ext he; exact this ▸ hvJ_H2
      · right
        have hj2R : j₂ = Rf := Fin.ext (by omega)
        rcases hvJ_out with ⟨j, _, hj⟩ | ⟨hY, _⟩ | hX
        · exact (hdisj_inner j Rf (fun h => by have := congrArg Fin.val h; omega) vJ hj (hj2R ▸ hvJ_H2)).elim
        · exact (hdisj_inner L Rf (fun h => by have := congrArg Fin.val h; omega) vJ (Or.inr (Or.inr hY)) (hj2R ▸ hvJ_H2)).elim
        · exact hX
    have huJ_L' : uJ ∈ D.innerHVerts ⟨Rf.1 - 1, by dsimp only [Rf]; omega⟩ ∨ (uJ ∈ D.ring0Arc ⟨2 * w - 1 - Rf.1, by omega⟩ ∧ uJ ∉ (D.pO Rf).verts) := by
      by_cases he : j₁.1 = Rf.1 - 1
      · left; have : j₁ = ⟨Rf.1 - 1, by dsimp only [Rf]; omega⟩ := Fin.ext he; exact this ▸ huJ_H1
      · right
        have hj1R : j₁ = Rf := Fin.ext (by omega)
        rcases huJ_in with ⟨j, _, _, hj⟩ | ⟨hX, _⟩ | hY
        · exact (hdisj_inner j Rf (fun h => by have := congrArg Fin.val h; omega) uJ hj (hj1R ▸ huJ_H1)).elim
        · exact (hdisj_inner L Rf (fun h => by have := congrArg Fin.val h; omega) uJ (Or.inr (Or.inl hX)) (hj1R ▸ huJ_H1)).elim
        · exact hY
    have hJr_p := isSimplePath_reverse_ni hJp
    have hJr_h : J.reverse.head? = some vJ := by rw [List.head?_reverse, hJt]
    have hJr_t : J.reverse.getLast? = some uJ := by rw [List.getLast?_reverse, hJh]
    exact hbuild_cross Rf J.reverse j₂ j₁ vJ uJ (Or.inr rfl) hJr_p (by simp; exact hJlen)
      (fun x hx => let h := hJCI x (List.mem_reverse.mp hx); ⟨h.1, h.2.1, h.2.2.2⟩)
      (fun x hx j => by
        obtain ⟨hxR, hxv, hxu⟩ := (mem_pathInner_iff_ni hJr_p.2.1 hJr_h hJr_t x).mp hx
        exact hJin x ((mem_pathInner_iff_ni hJp.2.1 hJh hJt x).mpr ⟨List.mem_reverse.mp hxR, hxu, hxv⟩) j)
      (by dsimp only [Rf] at *; omega) (by dsimp only [Rf] at *; omega)
      (by dsimp only [Rf] at *; omega) (by dsimp only [Rf] at *; omega)
      hJr_h hJr_t hvJ_H2 huJ_H1 hvJ_R' huJ_L'

end

end Wall

end MinorDecomp
