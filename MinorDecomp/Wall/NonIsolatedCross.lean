module

public import MinorDecomp.Wall.JumpElim
public import MinorDecomp.Wall.BlockSubtrans
import MinorDecomp.Wall.NonIsolatedJump
import Mathlib.Data.List.GetD
import Mathlib.Data.List.OfFn
import MinorDecomp.Wram.FastArithHook

/-!
# Case 1 of `[GSW, Lemma 7.1]`: crossing pair from a non-isolated block

Unified `OrthFullView` routing and crossing-pair construction shared by planar
(`OrthTransData.non_isolated_block_cross`) and crosscap
(`CrosscapOrthTransData.non_isolated_block_cross`, in `CrosscapNonIsolated.lean`).
-/

namespace MinorDecomp

namespace Wall

/-! ## Shared simple-path concatenation and `OrthFullView` inner-column / arc routing -/

private lemma ni_cat2 {G : SimpleGraph ℕ} {P1 P2 : List ℕ} {a m c : ℕ}
    (h1p : IsSimplePath G P1) (h2p : IsSimplePath G P2)
    (h1h : P1.head? = some a) (h1t : P1.getLast? = some m)
    (h2h : P2.head? = some m) (h2t : P2.getLast? = some c) :
    ∃ Q : List ℕ, IsSimplePath G Q ∧ Q.head? = some a ∧ Q.getLast? = some c ∧
      ∀ x ∈ Q, x ∈ P1 ∨ x ∈ P2 := by
  cases h2eq : P2 with
  | nil => exact (h2p.1 h2eq).elim
  | cons p0 ps =>
    rw [h2eq] at h2p h2h h2t
    have hp0 : p0 = m := Option.some.inj h2h; subst p0
    have h1l : P1[P1.length - 1]'(by have := List.length_pos_of_ne_nil h1p.1; omega) = m := by
      rw [List.getLast?_eq_getLast_of_ne_nil h1p.1, List.getLast_eq_getElem] at h1t
      exact Option.some.inj h1t
    have hadj : ∀ k (hk : k + 1 < (P1 ++ ps).length),
        G.Adj ((P1 ++ ps)[k]'(by omega)) ((P1 ++ ps)[k + 1]'hk) := by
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
    obtain ⟨Q, hQp, hQh, hQt, hQsub, _⟩ :=
      shortcut_walk_list (P1 ++ ps) (List.append_ne_nil_of_left_ne_nil h1p.1 _) hadj
    exact ⟨Q, hQp, hQh.trans (by rw [List.head?_append_of_ne_nil _ h1p.1]; exact h1h),
      hQt.trans (by
        cases ps with
        | nil => rw [List.append_nil, h1t]; simpa using h2t
        | cons x xs => rw [List.getLast?_append_of_ne_nil _ (List.cons_ne_nil x xs)]; simpa using h2t),
      fun x hx => (List.mem_append.mp (hQsub x hx)).elim Or.inl
        (fun h => Or.inr (List.mem_cons_of_mem _ h))⟩

private lemma ov_ring0Arc_mem_of_cHi {S : Society} {R : Rendition} {T : TracedMap S R}
    {hR : R.IsRendition S} {arcChoice : Fin R.cells.length → Bool}
    {s : ℕ} {hs : 0 < s} {C : Fin s → Cycle} {hN : T.IsNest hR C} {w : ℕ} {revY : Bool}
    (D : OrthFullView T hR arcChoice hs hN w revY) (q : Fin (2 * w))
    {t : ℕ} (ht1 : D.cLo ⟨0, hs⟩ q ≤ t) (ht2 : t ≤ D.cHi ⟨0, hs⟩ q)
    (ht_lt : t < ((D.ringCyc ⟨0, hs⟩).verts.rotate (D.rot ⟨0, hs⟩)).length)
    {v : ℕ} (heq : ((D.ringCyc ⟨0, hs⟩).verts.rotate (D.rot ⟨0, hs⟩))[t]'ht_lt = v) :
    v ∈ D.ring0Arc q := by
  have hhi : D.cHi ⟨0, hs⟩ q ≤
      if h : q.1 + 1 < 2 * w then D.cLo ⟨0, hs⟩ ⟨q.1 + 1, h⟩ - 1 else (D.ringCyc ⟨0, hs⟩).verts.length - 1 := by
    split_ifs with h
    · have := D.hc_strict ⟨0, hs⟩ (show q < ⟨q.1 + 1, h⟩ from Fin.lt_def.mpr (by dsimp; omega)); omega
    · have := D.hc_bounds ⟨0, hs⟩ q; omega
  exact (D.ring0Arc_mem q v).mpr ⟨t, ht1, le_trans ht2 hhi, ht_lt, heq⟩

/-- Route inside `D.innerHVerts c` from `u` to `(D.pO c)[xLo 0]` (if `toX = true`) or
`(D.pO c)[yHi 0]` (if `toX = false`), staying in `CI0 \ pO b` when `c ≠ b`. -/
private lemma ov_route_in_innerH {S : Society} {R : Rendition} {T : TracedMap S R}
    {hR : R.IsRendition S} {arcChoice : Fin R.cells.length → Bool}
    {s : ℕ} {hs : 0 < s} {C : Fin s → Cycle} {hN : T.IsNest hR C} {w : ℕ} {revY : Bool}
    (D : OrthFullView T hR arcChoice hs hN w revY)
    {c b : Fin w} (hne : c ≠ b) {u : ℕ} (hu : u ∈ D.innerHVerts c) (toX : Bool) :
    let r0 : Fin s := ⟨0, hs⟩
    let CI0 := T.closedInnerSubgraph arcChoice
      (T.fullTrace hR (hN.grounded r0) (hN.avoids_center r0)) (C r0)
    let tgt := if toX then (D.pO c).verts[D.xLo c r0]'(by have := D.hxy_ord c r0; omega)
               else (D.pO c).verts[D.yHi c r0]'(D.hxy_ord c r0).2.2.2.2
    ∃ E : List ℕ, IsSimplePath S.graph.adj E ∧ E.head? = some u ∧ E.getLast? = some tgt ∧
      (∀ x ∈ E, x < S.graph.n ∧ x ∈ CI0.verts ∧ x ∉ (D.pO b).verts ∧ x ∈ D.innerHVerts c) := by
  intro r0 CI0 tgt
  have hH_ok : ∀ x ∈ D.innerHVerts c,
      x < S.graph.n ∧ x ∈ CI0.verts ∧ x ∉ (D.pO b).verts ∧ x ∈ D.innerHVerts c := fun x hx =>
    ⟨(D.innerHVerts_sub_CI0 c x hx).2, (D.innerHVerts_sub_CI0 c x hx).1,
     (D.innerHVerts_disj_col c b hne x hx).1, hx⟩
  let Pin := (pathSlice (D.pO c) (D.xLo c r0) (D.yHi c r0)
    (by have := D.hxy_ord c r0; omega) (D.hxy_ord c r0).2.2.2.2).verts
  have hPin_sp : IsSimplePath S.graph.adj Pin := by
    have hp := pathSlice_isPathIn (D.hpO_path c).1
      (show D.xLo c r0 ≤ D.yHi c r0 by have := D.hxy_ord c r0; omega) (D.hxy_ord c r0).2.2.2.2
    exact ⟨hp.1, hp.2.1, fun k hk => ov_path_adj_step hp k hk⟩
  let x0 := (D.pO c).verts[D.xLo c r0]'(by have := D.hxy_ord c r0; omega)
  let y0 := (D.pO c).verts[D.yHi c r0]'(D.hxy_ord c r0).2.2.2.2
  have hx0_Pin : x0 ∈ Pin :=
    (pathSlice_verts_mem _ _ _).mpr ⟨D.xLo c r0, le_rfl, by have := D.hxy_ord c r0; omega,
      by have := D.hxy_ord c r0; omega, rfl⟩
  have hy0_Pin : y0 ∈ Pin :=
    (pathSlice_verts_mem _ _ _).mpr ⟨D.yHi c r0, by have := D.hxy_ord c r0; omega, le_rfl,
      (D.hxy_ord c r0).2.2.2.2, rfl⟩
  have hx0_arc : x0 ∈ D.ring0Arc ⟨c.1, by omega⟩ := by
    obtain ⟨t, ht1, ht2, ht_lt, heq⟩ := (D.hc_mem_X r0 c _).mp
      ⟨D.xLo c r0, le_rfl, (D.hxy_ord c r0).1, by have := D.hxy_ord c r0; omega, rfl⟩
    exact ov_ring0Arc_mem_of_cHi D ⟨c.1, by omega⟩ ht1 ht2 ht_lt heq
  have hy0_arc : y0 ∈ D.ring0Arc (orthYSlot revY w c) := by
    obtain ⟨t, ht1, ht2, ht_lt, heq⟩ := (D.hc_mem_Y r0 c _).mp
      ⟨D.yHi c r0, (D.hxy_ord c r0).2.2.2.1, le_rfl, (D.hxy_ord c r0).2.2.2.2, rfl⟩
    exact ov_ring0Arc_mem_of_cHi D (orthYSlot revY w c) ht1 ht2 ht_lt heq
  cases toX
  · rcases hu with hPin | hX | hY
    · obtain ⟨E, hEp, hEh, hEt, hEsub⟩ := simplePath_subpath_between hPin_sp hPin hy0_Pin
      exact ⟨E, hEp, hEh, hEt, fun x hx => hH_ok x (Or.inl (hEsub x hx))⟩
    · obtain ⟨E1, h1p, h1h, h1t, h1s⟩ :=
        simplePath_subpath_between (D.ring0Arc_isSimplePath ⟨c.1, by omega⟩) hX hx0_arc
      obtain ⟨E2, h2p, h2h, h2t, h2s⟩ := simplePath_subpath_between hPin_sp hx0_Pin hy0_Pin
      obtain ⟨E, hEp, hEh, hEt, hEs⟩ := ni_cat2 h1p h2p h1h h1t h2h h2t
      exact ⟨E, hEp, hEh, hEt, fun x hx =>
        (hEs x hx).elim (fun h => hH_ok x (Or.inr (Or.inl (h1s x h))))
          (fun h => hH_ok x (Or.inl (h2s x h)))⟩
    · obtain ⟨E, hEp, hEh, hEt, hEsub⟩ :=
        simplePath_subpath_between (D.ring0Arc_isSimplePath (orthYSlot revY w c)) hY hy0_arc
      exact ⟨E, hEp, hEh, hEt, fun x hx => hH_ok x (Or.inr (Or.inr (hEsub x hx)))⟩
  · rcases hu with hPin | hX | hY
    · obtain ⟨E, hEp, hEh, hEt, hEsub⟩ := simplePath_subpath_between hPin_sp hPin hx0_Pin
      exact ⟨E, hEp, hEh, hEt, fun x hx => hH_ok x (Or.inl (hEsub x hx))⟩
    · obtain ⟨E, hEp, hEh, hEt, hEsub⟩ :=
        simplePath_subpath_between (D.ring0Arc_isSimplePath ⟨c.1, by omega⟩) hX hx0_arc
      exact ⟨E, hEp, hEh, hEt, fun x hx => hH_ok x (Or.inr (Or.inl (hEsub x hx)))⟩
    · obtain ⟨E1, h1p, h1h, h1t, h1s⟩ :=
        simplePath_subpath_between (D.ring0Arc_isSimplePath (orthYSlot revY w c)) hY hy0_arc
      obtain ⟨E2, h2p, h2h, h2t, h2s⟩ := simplePath_subpath_between hPin_sp hy0_Pin hx0_Pin
      obtain ⟨E, hEp, hEh, hEt, hEs⟩ := ni_cat2 h1p h2p h1h h1t h2h h2t
      exact ⟨E, hEp, hEh, hEt, fun x hx =>
        (hEs x hx).elim (fun h => hH_ok x (Or.inr (Or.inr (h1s x h))))
          (fun h => hH_ok x (Or.inl (h2s x h)))⟩

/-- Walk forward along `C 0` from `u ∈ D.ring0Arc q \ (D.pO b).verts` (where `q` is one of `b`'s
two slots) to `ov[t_tgt]` in the immediately succeeding slot `qNext = q + 1`, avoiding `pO b`
and staying inside `ring0Arc q ∪ ring0Arc qNext`. -/
private lemma ov_route_arc_to_next_slot {S : Society} {R : Rendition} {T : TracedMap S R}
    {hR : R.IsRendition S} {arcChoice : Fin R.cells.length → Bool}
    {s : ℕ} {hs : 0 < s} {C : Fin s → Cycle} {hN : T.IsNest hR C} {w : ℕ} {revY : Bool}
    (D : OrthFullView T hR arcChoice hs hN w revY)
    {b : Fin w} {q : Fin (2 * w)} (hq1 : q.1 + 1 < 2 * w)
    (hq_b : q = ⟨b.1, by omega⟩ ∨ q = orthYSlot revY w b)
    (hqN_ne : (⟨q.1 + 1, hq1⟩ : Fin (2 * w)) ≠ orthYSlot revY w b)
    {u : ℕ} (huArc : u ∈ D.ring0Arc q) (huNotB : u ∉ (D.pO b).verts)
    {t_tgt : ℕ} (ht1 : D.cLo ⟨0, hs⟩ ⟨q.1 + 1, hq1⟩ ≤ t_tgt)
    (ht2 : t_tgt ≤ D.cHi ⟨0, hs⟩ ⟨q.1 + 1, hq1⟩)
    (ht_lt : t_tgt < ((D.ringCyc ⟨0, hs⟩).verts.rotate (D.rot ⟨0, hs⟩)).length) :
    let r0 : Fin s := ⟨0, hs⟩
    let qN : Fin (2 * w) := ⟨q.1 + 1, hq1⟩
    let CI0 := T.closedInnerSubgraph arcChoice
      (T.fullTrace hR (hN.grounded r0) (hN.avoids_center r0)) (C r0)
    ∃ E : List ℕ, IsSimplePath S.graph.adj E ∧
      E.head? = some u ∧
      E.getLast? = some (((D.ringCyc r0).verts.rotate (D.rot r0))[t_tgt]'ht_lt) ∧
      (∀ x ∈ E, x < S.graph.n ∧ x ∈ CI0.verts ∧ x ∉ (D.pO b).verts ∧
        (x ∈ D.ring0Arc q ∨ x ∈ D.ring0Arc qN)) := by
  intro r0 qN CI0
  have hL2 : 2 ≤ (D.ringCyc r0).verts.length := by
    have h0 := D.hc_bounds r0 ⟨0, by have := D.hw_pos; omega⟩
    have h1 := D.hc_bounds r0 ⟨1, by have := D.hw_pos; omega⟩
    have := D.hc_strict r0 (show (⟨0, by have := D.hw_pos; omega⟩ : Fin (2 * w)) <
      ⟨1, by have := D.hw_pos; omega⟩ from Fin.mk_lt_mk.mpr (by omega))
    omega
  let ov := (D.ringCyc r0).verts.rotate (D.rot r0)
  have hov_nd : ov.Nodup := List.nodup_rotate.mpr (D.hringCyc_isCycle r0).2.2.1
  have hov_len : ov.length = (D.ringCyc r0).verts.length := by simp [ov]
  have hov_C0 : ∀ t (ht : t < ov.length), ov[t]'ht ∈ (C r0).verts := fun t ht =>
    (D.hringCyc_verts r0 _).mp (List.mem_rotate.mp (List.getElem_mem ht))
  unfold OrthFullView.ring0Arc at huArc; simp only [List.mem_ofFn] at huArc
  rcases huArc with ⟨⟨d, hd⟩, hgd⟩
  rw [dite_eq_left hq1] at hd
  let t_u := D.cLo r0 q + d
  have hposN : D.cLo r0 q < D.cLo r0 qN := by
    have := D.hc_strict r0 (show q < qN from Fin.lt_def.mpr (by dsimp [qN]; omega))
    have := (D.hc_bounds r0 q).1; omega
  have ht_u_ltN : t_u < D.cLo r0 qN := by dsimp only [t_u, qN, r0, Fin.val_cast] at hd hposN ⊢; omega
  have ht_u_lt : t_u < ov.length := by have := D.hc_bounds r0 qN; rw [hov_len]; omega
  have hgt_u : ov[t_u]'ht_u_lt = u := hgd
  have ht_u_gt : D.cHi r0 q < t_u := by
    by_contra hle
    rcases hq_b with hqb | hqb
    · have hlo : D.cLo r0 ⟨b.1, by omega⟩ ≤ t_u := hqb ▸ (show D.cLo r0 q ≤ t_u by dsimp [t_u]; omega)
      have hhi : t_u ≤ D.cHi r0 ⟨b.1, by omega⟩ := hqb ▸ (show t_u ≤ D.cHi r0 q by omega)
      obtain ⟨k, _, _, hk, hgk⟩ := (D.hc_mem_X r0 b _).mpr ⟨t_u, hlo, hhi, ht_u_lt, hgt_u⟩
      exact huNotB (hgk ▸ List.getElem_mem hk)
    · have hlo : D.cLo r0 (orthYSlot revY w b) ≤ t_u := hqb ▸ (show D.cLo r0 q ≤ t_u by dsimp [t_u]; omega)
      have hhi : t_u ≤ D.cHi r0 (orthYSlot revY w b) := hqb ▸ (show t_u ≤ D.cHi r0 q by omega)
      obtain ⟨k, _, _, hk, hgk⟩ := (D.hc_mem_Y r0 b _).mpr ⟨t_u, hlo, hhi, ht_u_lt, hgt_u⟩
      exact huNotB (hgk ▸ List.getElem_mem hk)
  have ht_lt' : t_tgt < (D.ringCyc r0).verts.length := by rw [← hov_len]; exact ht_lt
  let E : List ℕ := List.ofFn fun j : Fin (t_tgt - t_u + 1) => ov[t_u + j.1]'(by omega)
  have hEp : IsSimplePath S.graph.adj E := by
    refine ⟨List.ne_nil_of_length_pos (by simp [E]), ?_, ?_⟩
    · unfold E; rw [List.nodup_ofFn]; intro x y hxy
      have := (hov_nd.getElem_inj_iff).mp hxy; exact Fin.ext (by omega)
    · intro k hk; simp only [E, List.length_ofFn] at hk; simp only [E, List.getElem_ofFn]
      have h1 := ov_cycle_adj_rot (D.hringCyc_isCycle r0) hL2 (D.rot r0) (t_u + k)
      have hm1 : (t_u + k) % (D.ringCyc r0).verts.length = t_u + k := Nat.mod_eq_of_lt (by omega)
      have hm2 : (t_u + k + 1) % (D.ringCyc r0).verts.length = t_u + (k + 1) := by
        rw [Nat.mod_eq_of_lt (by omega)]; omega
      simpa only [hm1, hm2] using h1
  refine ⟨E, hEp,
    by rw [List.head?_eq_some_head hEp.1, List.head_eq_getElem_zero]; simp [E, hgt_u],
    by rw [List.getLast?_eq_getLast_of_ne_nil hEp.1, List.getLast_eq_getElem]
       simp only [E, List.length_ofFn, List.getElem_ofFn]
       have : t_u + (t_tgt - t_u + 1 - 1) = t_tgt := by dsimp only [qN, r0] at ht_u_ltN ht1; omega
       congr 1; simp only [this]; rfl,
    fun x hx => ?_⟩
  simp only [E, List.mem_ofFn] at hx; rcases hx with ⟨j, rfl⟩
  have hxC := hov_C0 (t_u + j.1) (by omega)
  have hnot_pOb : ov[t_u + j.1]'(by omega) ∉ (D.pO b).verts := by
    intro hmem; rcases List.mem_iff_getElem.mp hmem with ⟨k, hk, hgk⟩
    rcases (D.hxy_mem_C b r0 k hk).mp (hgk ▸ hxC) with hX | hY
    · obtain ⟨t', _, ht2', _, heq⟩ := (D.hc_mem_X r0 b _).mp ⟨k, hX.1, hX.2, hk, hgk⟩
      have := (hov_nd.getElem_inj_iff).mp heq
      rcases hq_b with hqb | hqb
      · have hq_cHi : D.cHi r0 q = D.cHi r0 ⟨b.1, by omega⟩ := congrArg (D.cHi r0) hqb
        omega
      · have hlt : (⟨b.1, by omega⟩ : Fin (2 * w)) < q := hqb ▸ orthYSlot_lt_X revY w b b
        have := D.hc_strict r0 hlt; have := (D.hc_bounds r0 q).1; omega
    · obtain ⟨t', ht1', ht2', _, heq⟩ := (D.hc_mem_Y r0 b _).mp ⟨k, hY.1, hY.2, hk, hgk⟩
      have := (hov_nd.getElem_inj_iff).mp heq
      rcases hq_b with hqb | hqb
      · have hqN_lt : qN < orthYSlot revY w b := Fin.lt_def.mpr (by
          have hy := orthYSlot_ge revY w b
          have hne : qN.1 ≠ (orthYSlot revY w b).1 := fun h => hqN_ne (Fin.ext h)
          have hqv : q.1 = b.1 := congrArg Fin.val hqb
          dsimp only [qN] at hne ⊢; omega)
        have := D.hc_strict r0 hqN_lt; dsimp only [r0, qN] at *; omega
      · have hq_cHi : D.cHi r0 q = D.cHi r0 (orthYSlot revY w b) := congrArg (D.cHi r0) hqb
        omega
  refine ⟨(hN.grounded r0).1.2.2.2.2.1 _ hxC, Or.inr hxC, hnot_pOb, ?_⟩
  by_cases hltN : t_u + j.1 < D.cLo r0 qN
  · left; unfold OrthFullView.ring0Arc; simp only [List.mem_ofFn]
    refine ⟨⟨t_u + j.1 - D.cLo ⟨0, hs⟩ q, by rw [dite_eq_left hq1]; dsimp only [t_u, qN, r0] at hltN hposN ⊢; omega⟩, ?_⟩
    dsimp only [ov, r0]
    simp only [Nat.add_sub_cancel' (show D.cLo ⟨0, hs⟩ q ≤ t_u + j.1 by dsimp only [t_u, r0]; omega)]
  · right
    exact ov_ring0Arc_mem_of_cHi D qN (by dsimp only [r0] at hltN ⊢; omega) (le_trans (by omega) ht2) (by omega) rfl

private lemma ov_route_to_xLo0_right {S : Society} {R : Rendition} {T : TracedMap S R}
    {hR : R.IsRendition S} {arcChoice : Fin R.cells.length → Bool}
    {s : ℕ} {hs : 0 < s} {C : Fin s → Cycle} {hN : T.IsNest hR C} {w : ℕ} {revY : Bool}
    (D : OrthFullView T hR arcChoice hs hN w revY)
    {b : Fin w} (hb_lt : b.1 + 1 < w) {u : ℕ}
    (hu : u ∈ D.innerHVerts ⟨b.1 + 1, hb_lt⟩ ∨
      ((u ∈ D.ring0Arc ⟨b.1, by omega⟩ ∨ (revY = false ∧ u ∈ D.ring0Arc (orthYSlot revY w b))) ∧
        u ∉ (D.pO b).verts)) :
    let r0 : Fin s := ⟨0, hs⟩
    let bN : Fin w := ⟨b.1 + 1, hb_lt⟩
    let CI0 := T.closedInnerSubgraph arcChoice
      (T.fullTrace hR (hN.grounded r0) (hN.avoids_center r0)) (C r0)
    ∃ E : List ℕ, IsSimplePath S.graph.adj E ∧
      E.head? = some ((D.pO bN).verts[D.xLo bN r0]'(by have := D.hxy_ord bN r0; omega)) ∧
      E.getLast? = some u ∧
      (∀ x ∈ E, x < S.graph.n ∧ x ∈ CI0.verts ∧ x ∉ (D.pO b).verts ∧
        (x ∈ D.innerHVerts bN ∨ x ∈ D.innerHVerts b)) := by
  intro r0 bN CI0
  have hne : bN ≠ b := fun h => by have := congrArg Fin.val h; dsimp only [bN] at this; omega
  rcases hu with huN | ⟨huX | ⟨hrev, huY⟩, huNotB⟩
  · obtain ⟨E, hEp, hEh, hEt, hEs⟩ := ov_route_in_innerH D hne huN true
    exact ⟨E.reverse, ov_isSimplePath_reverse_list hEp, by rw [List.head?_reverse, hEt]; rfl,
      by rw [List.getLast?_reverse, hEh], fun x hx => by
        obtain ⟨h1, h2, h3, h4⟩ := hEs x (List.mem_reverse.mp hx)
        exact ⟨h1, h2, h3, Or.inl h4⟩⟩
  · obtain ⟨t_x0, htx1, htx2, htx_lt, hgtx⟩ := (D.hc_mem_X r0 bN _).mp
      ⟨D.xLo bN r0, le_rfl, (D.hxy_ord bN r0).1, by have := D.hxy_ord bN r0; omega, rfl⟩
    have hqN_eq : (⟨b.1 + 1, by omega⟩ : Fin (2 * w)) = ⟨bN.1, by omega⟩ := rfl
    obtain ⟨E, hEp, hEh, hEt, hEs⟩ := ov_route_arc_to_next_slot D (b := b) (q := ⟨b.1, by omega⟩)
      (by dsimp [bN]; omega) (Or.inl rfl)
      (fun h => by have h1 := congrArg Fin.val h; dsimp only at h1; have h2 := orthYSlot_ge revY w b; omega)
      huX huNotB (hqN_eq ▸ htx1) (hqN_eq ▸ htx2) htx_lt
    exact ⟨E.reverse, ov_isSimplePath_reverse_list hEp,
      by rw [List.head?_reverse, hEt, hgtx], by rw [List.getLast?_reverse, hEh], fun x hx => by
        obtain ⟨h1, h2, h3, h4⟩ := hEs x (List.mem_reverse.mp hx)
        exact ⟨h1, h2, h3, h4.elim (fun h => Or.inr (Or.inr (Or.inl h)))
          (fun h => Or.inl (Or.inr (Or.inl (hqN_eq ▸ h))))⟩⟩
  · have hq_val : (orthYSlot revY w b).1 = w + b.1 := by rw [hrev]; rfl
    have hq1 : (orthYSlot revY w b).1 + 1 < 2 * w := by omega
    have hqN_eq : (⟨(orthYSlot revY w b).1 + 1, hq1⟩ : Fin (2 * w)) = orthYSlot revY w bN :=
      Fin.ext (by dsimp only; rw [hq_val]; have hN_val : (orthYSlot revY w bN).1 = w + bN.1 := by rw [hrev]; rfl
                  rw [hN_val]; dsimp only [bN]; omega)
    obtain ⟨t_y0, hty1, hty2, hty_lt, hgty⟩ := (D.hc_mem_Y r0 bN _).mp
      ⟨D.yHi bN r0, (D.hxy_ord bN r0).2.2.2.1, le_rfl, (D.hxy_ord bN r0).2.2.2.2, rfl⟩
    obtain ⟨Ef, hEfp, hEfh, hEft, hEfs⟩ := ov_route_arc_to_next_slot D (b := b)
      (q := orthYSlot revY w b) hq1 (Or.inr rfl)
      (fun h => by have := congrArg Fin.val h; dsimp at this; omega)
      huY huNotB (hqN_eq ▸ hty1) (hqN_eq ▸ hty2) hty_lt
    have hy0_mem : (D.pO bN).verts[D.yHi bN r0]'(D.hxy_ord bN r0).2.2.2.2 ∈ D.innerHVerts bN :=
      Or.inl ((pathSlice_verts_mem _ _ _).mpr
        ⟨D.yHi bN r0, show D.xLo bN r0 ≤ D.yHi bN r0 by have := D.hxy_ord bN r0; omega,
          le_rfl, (D.hxy_ord bN r0).2.2.2.2, rfl⟩)
    obtain ⟨E1r, h1p, h1h, h1t, h1s⟩ := ov_route_in_innerH D hne hy0_mem true
    obtain ⟨E, hEp, hEh, hEt, hEs⟩ := ni_cat2 (ov_isSimplePath_reverse_list h1p)
      (ov_isSimplePath_reverse_list hEfp) (by rw [List.head?_reverse, h1t])
      (by rw [List.getLast?_reverse, h1h]) (by rw [List.head?_reverse, hEft, hgty])
      (by rw [List.getLast?_reverse, hEfh])
    refine ⟨E, hEp, hEh, hEt, fun x hx => ?_⟩
    rcases hEs x hx with h1 | h2
    · obtain ⟨a, b', c, d⟩ := h1s x (List.mem_reverse.mp h1)
      exact ⟨a, b', c, Or.inl d⟩
    · obtain ⟨a, b', c, d⟩ := hEfs x (List.mem_reverse.mp h2)
      exact ⟨a, b', c, d.elim (fun h => Or.inr (Or.inr (Or.inr h)))
        (fun h => Or.inl (Or.inr (Or.inr (hqN_eq ▸ h))))⟩

private lemma ov_route_to_yHi0_left {S : Society} {R : Rendition} {T : TracedMap S R}
    {hR : R.IsRendition S} {arcChoice : Fin R.cells.length → Bool}
    {s : ℕ} {hs : 0 < s} {C : Fin s → Cycle} {hN : T.IsNest hR C} {w : ℕ} {revY : Bool}
    (D : OrthFullView T hR arcChoice hs hN w revY)
    {b : Fin w} (hb_pos : 0 < b.1) {v : ℕ}
    (hv : v ∈ D.innerHVerts ⟨b.1 - 1, by omega⟩ ∨
      (revY = true ∧ v ∈ D.ring0Arc (orthYSlot revY w b) ∧ v ∉ (D.pO b).verts)) :
    let r0 : Fin s := ⟨0, hs⟩
    let bP : Fin w := ⟨b.1 - 1, by omega⟩
    let CI0 := T.closedInnerSubgraph arcChoice
      (T.fullTrace hR (hN.grounded r0) (hN.avoids_center r0)) (C r0)
    ∃ E : List ℕ, IsSimplePath S.graph.adj E ∧
      E.head? = some v ∧
      E.getLast? = some ((D.pO bP).verts[D.yHi bP r0]'(D.hxy_ord bP r0).2.2.2.2) ∧
      (∀ x ∈ E, x < S.graph.n ∧ x ∈ CI0.verts ∧ x ∉ (D.pO b).verts ∧
        (x ∈ D.innerHVerts bP ∨ x ∈ D.innerHVerts b)) := by
  intro r0 bP CI0
  have hne : bP ≠ b := fun h => by have := congrArg Fin.val h; dsimp only [bP] at this; omega
  rcases hv with hvP | ⟨hrev, hvY, hvNotB⟩
  · obtain ⟨E, hEp, hEh, hEt, hEs⟩ := ov_route_in_innerH D hne hvP false
    exact ⟨E, hEp, hEh, hEt, fun x hx => by
      obtain ⟨h1, h2, h3, h4⟩ := hEs x hx; exact ⟨h1, h2, h3, Or.inl h4⟩⟩
  · have hq_val : (orthYSlot revY w b).1 = 2 * w - 1 - b.1 := by rw [hrev]; rfl
    have hq1 : (orthYSlot revY w b).1 + 1 < 2 * w := by omega
    have hqN_eq : (⟨(orthYSlot revY w b).1 + 1, hq1⟩ : Fin (2 * w)) = orthYSlot revY w bP :=
      Fin.ext (by dsimp only; rw [hq_val]; have hP_val : (orthYSlot revY w bP).1 = 2 * w - 1 - bP.1 := by rw [hrev]; rfl
                  rw [hP_val]; dsimp only [bP]; omega)
    obtain ⟨t_y0, hty1, hty2, hty_lt, hgty⟩ := (D.hc_mem_Y r0 bP _).mp
      ⟨D.yHi bP r0, (D.hxy_ord bP r0).2.2.2.1, le_rfl, (D.hxy_ord bP r0).2.2.2.2, rfl⟩
    obtain ⟨E, hEp, hEh, hEt, hEs⟩ := ov_route_arc_to_next_slot D (b := b)
      (q := orthYSlot revY w b) hq1 (Or.inr rfl)
      (fun h => by have := congrArg Fin.val h; dsimp at this; omega)
      hvY hvNotB (hqN_eq ▸ hty1) (hqN_eq ▸ hty2) hty_lt
    exact ⟨E, hEp, hEh, by rw [hEt, hgty], fun x hx => by
      obtain ⟨h1, h2, h3, h4⟩ := hEs x hx
      exact ⟨h1, h2, h3, h4.elim (fun h => Or.inr (Or.inr (Or.inr h)))
        (fun h => Or.inl (Or.inr (Or.inr (hqN_eq ▸ h))))⟩⟩

/-! ## Unified Case 1 theorem on `OrthFullView` -/

public section

/-- Unified Case 1 of `[GSW, Lemma 7.1]` on `OrthFullView`, shared by planar and crosscap
orthogonal transactions. -/
theorem ov_non_isolated_block_cross {S : Society} {R : Rendition} {T : TracedMap S R}
    (hS : S.IsValid) {hR : R.IsRendition S} (hCyl : R.IsCylindrical)
    {arcChoice : Fin R.cells.length → Bool}
    {s : ℕ} {hs : 0 < s} (hs16 : 16 ≤ s) {C : Fin s → Cycle} {hN : T.IsNest hR C}
    {w : ℕ} {revY : Bool}
    (D : OrthFullView T hR arcChoice hs hN w revY)
    {Z : Finset ℕ} {𝒴 : Finset (Fin w)}
    (hpO_noZ : ∀ i : Fin w, i ∉ 𝒴 → ∀ v ∈ (D.pO i).verts, v ∉ Z)
    {sk w' : ℕ} (hw' : 2 ≤ w') (hsk_hi : sk + w' + 40 ≤ w)
    (hclean : ∀ d : ℕ, d < w' + 40 → ∀ hlt : sk + d < w, (⟨sk + d, hlt⟩ : Fin w) ∉ 𝒴)
    {Q : Transaction} {XQ YQ : List ℕ}
    (hQ_len : Q.paths.length = w')
    (hQ_props : ∀ t : Fin Q.paths.length,
      Q.paths[t].verts = (D.pO ⟨sk + 20 + t.1, by omega⟩).verts)
    (hQ_trans : Q.IsTransaction (deleteVertsSociety S Z))
    (hXQ_seg : IsSegmentList (deleteVertsSociety S Z).sites XQ)
    (hYQ_seg : IsSegmentList (deleteVertsSociety S Z).sites YQ)
    (hiso_of_bridges :
      (∀ B, IsStripBridge (deleteVertsSociety S Z) Q XQ YQ B →
        bridgeAttachments (stripBaseH (deleteVertsSociety S Z) Q) B ⊆ (stripBaseH' Q XQ YQ).verts) →
      (∀ (j : Fin (deleteVertsSociety S Z).graph.m) (u v : ℕ),
        Joins ((deleteVertsSociety S Z).graph.edge j) u v →
        u ∈ stripInnerCore Q XQ YQ → v ∈ (stripBaseH (deleteVertsSociety S Z) Q).verts →
        v ∈ (stripBaseH' Q XQ YQ).verts) →
      IsIsolatedTransaction (deleteVertsSociety S Z) Q XQ YQ)
    (hnotIso : ¬ IsIsolatedTransaction (deleteVertsSociety S Z) Q XQ YQ)
    (hxs_mem_XQ : ∀ i : Fin w, sk + 20 ≤ i.1 → i.1 ≤ sk + 20 + w' - 1 → (D.pO i).first ∈ XQ)
    (hys_mem_YQ : ∀ i : Fin w, sk + 20 ≤ i.1 → i.1 ≤ sk + 20 + w' - 1 → (D.pO i).last ∈ YQ)
    (hxs_inj : Function.Injective (fun i : Fin w => (D.pO i).first))
    (hxy_disj : ∀ i j : Fin w, (D.pO i).first ≠ (D.pO j).last)
    (hescape :
      let r0 : Fin s := ⟨0, hs⟩
      let CI0 := T.closedInnerSubgraph arcChoice
        (T.fullTrace hR (hN.grounded r0) (hN.avoids_center r0)) (C r0)
      let L : Fin w := ⟨sk + 20, by omega⟩
      let Rf : Fin w := ⟨sk + 20 + w' - 1, by omega⟩
      ∀ (W_ext : Path) (v : ℕ),
        W_ext.IsPathIn S.graph {x | x < S.graph.n} {e | e < S.graph.m} →
        (∀ x ∈ W_ext.inner, x ∉ S.sites) →
        (∀ x ∈ W_ext.verts, x ∉ Z) →
        (∀ x ∈ W_ext.verts, x ∉ (D.pO L).verts ∧ x ∉ (D.pO Rf).verts) →
        (W_ext.first ∈ XQ ∨ W_ext.first ∈ YQ) →
        W_ext.first ≠ (D.pO L).first ∧ W_ext.first ≠ (D.pO Rf).first ∧
          W_ext.first ≠ (D.pO L).last ∧ W_ext.first ≠ (D.pO Rf).last →
        W_ext.last = v → v ∈ S.sites → v ∉ XQ → v ∉ YQ →
        ∃ (b : Fin w) (J' : List ℕ) (ja jb : Fin w) (u' v' : ℕ)
          (hb_rng : sk + 20 ≤ b.1 ∧ b.1 ≤ sk + 20 + w' - 1),
          IsSimplePath S.graph.adj J' ∧ 2 ≤ J'.length ∧
          (∀ x ∈ J', x ∈ CI0.verts ∧ x ∉ Z ∧ x ∉ (D.pO b).verts) ∧
          (∀ x ∈ pathInner J', ∀ j : Fin w, x ∉ D.innerHVerts j) ∧
          sk + 19 ≤ ja.1 ∧ ja.1 ≤ sk + 20 + w' ∧
          sk + 19 ≤ jb.1 ∧ jb.1 ≤ sk + 20 + w' ∧
          J'.head? = some u' ∧ J'.getLast? = some v' ∧
          u' ∈ D.innerHVerts ja ∧ v' ∈ D.innerHVerts jb ∧
          (u' ∈ D.innerHVerts ⟨b.1 + 1, by omega⟩ ∨
            ((u' ∈ D.ring0Arc ⟨b.1, by omega⟩ ∨
              (revY = false ∧ u' ∈ D.ring0Arc (orthYSlot revY w b))) ∧ u' ∉ (D.pO b).verts)) ∧
          (v' ∈ D.innerHVerts ⟨b.1 - 1, by omega⟩ ∨
            (revY = true ∧ v' ∈ D.ring0Arc (orthYSlot revY w b) ∧ v' ∉ (D.pO b).verts))) :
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
    refine hiso_of_bridges ?_ ?_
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
        have hu_lt : u < S.graph.n := (stripBaseH_isSubgraphOf hSZ_valid hQ_trans).1 u huH
        refine hnoW0 ⟨[u, v], u, v, ⟨List.cons_ne_nil _ _,
          List.nodup_cons.mpr ⟨by simp [huv_ne], List.nodup_singleton _⟩, fun k hk => by
            have hk0 : k = 0 := by simp at hk; exact hk
            subst hk0; exact hadj⟩,
          by simp, rfl, rfl, huCore, hvS.1, hvS.2.1, hvS.2.2,
          fun x hx => by
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
            rcases hx with h | h <;> [exact h ▸ ⟨hu_lt, huZ⟩; exact h ▸ ⟨hS.2.2 v hvS.1, hvZ⟩],
          fun x hx => by simp [pathInner] at hx⟩
      · have hu_att : ∃ (j : Fin SZ.graph.m) (u' : ℕ), SameOffComp SZ.graph (stripBaseH SZ Q) c u' ∧ Joins (SZ.graph.edge j) u' u :=
          huB.elim (fun hsc => ((sameOffComp_lt_and_notMem hc_lt hc_notH hsc).2 huH).elim) (fun ⟨_, h⟩ => h)
        have hv_att : ∃ (j : Fin SZ.graph.m) (v' : ℕ), SameOffComp SZ.graph (stripBaseH SZ Q) c v' ∧ Joins (SZ.graph.edge j) v' v :=
          hvB.elim (fun hsc => ((sameOffComp_lt_and_notMem hc_lt hc_notH hsc).2 hvH).elim) (fun ⟨_, h⟩ => h)
        obtain ⟨ju, u', hcu', hju⟩ := hu_att; obtain ⟨jv, v', hcv', hjv⟩ := hv_att
        have hu'_info := sameOffComp_lt_and_notMem hc_lt hc_notH hcu'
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
            exact ⟨[x], List.cons_ne_nil _ _, rfl, rfl,
              fun z hz => by simp at hz; subst hz; exact ⟨hx_lt, hx_not⟩, fun _ h => by simp at h⟩
          | @tail y z _ hyz ih =>
            intro hx_lt hx_not
            obtain ⟨M, hMne, hMh, hMt, hMsub, hMst⟩ := ih hx_lt hx_not
            obtain ⟨hadj, hyZ, hzZ⟩ := hSZ_adj_S y z hyz.2.2.2.2
            have hMlast : M[M.length - 1]'(by have := List.length_pos_of_ne_nil hMne; omega) = y := by
              rw [List.getLast?_eq_getLast_of_ne_nil hMne, List.getLast_eq_getElem] at hMt; exact Option.some.inj hMt
            refine ⟨M ++ [z], List.append_ne_nil_of_left_ne_nil hMne _,
              by rw [List.head?_append_of_ne_nil _ hMne]; exact hMh, by simp,
              fun w hw => (List.mem_append.mp hw).elim (hMsub w)
                (fun h => by simp at h; subst h; exact ⟨hyz.2.1, hyz.2.2.2.1⟩),
              fun k hk => ?_⟩
            simp only [List.length_append, List.length_singleton] at hk
            by_cases h1 : k + 1 < M.length
            · rw [List.getElem_append_left (by omega), List.getElem_append_left h1]; exact hMst k h1
            · rw [List.getElem_append_left (by omega), List.getElem_append_right (by omega)]
              have h0 : k + 1 - M.length = 0 := by omega
              have hMk : M[k]'(by omega) = y := by rw [← hMlast]; congr 1; omega
              rw [hMk]; simp only [h0, List.getElem_singleton]; exact ⟨hadj, hyZ, hzZ⟩
        obtain ⟨M, hMne, hMh, hMt, hMsub, hMst⟩ :=
          hoff_walk u' v' (sameOffComp_trans (sameOffComp_symm hcu') hcv') hu'_info.1 hu'_info.2
        have hv'_info := sameOffComp_lt_and_notMem hc_lt hc_notH hcv'
        obtain ⟨hadj_u, hu'Z, huZ⟩ := hSZ_edge_S ju u' u hju (fun h => hu'_info.2 (h ▸ huH))
        obtain ⟨hadj_v, _, hvZ⟩ := hSZ_edge_S jv v' v hjv (fun h => hv'_info.2 (h ▸ hvH))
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
        have hW_raw_adj : ∀ k (hk : k + 1 < W_raw.length),
            S.graph.adj.Adj (W_raw[k]'(by omega)) (W_raw[k + 1]'hk) := by
          intro k hk
          simp only [W_raw, List.cons_append, List.nil_append, List.length_cons, List.length_nil,
            List.length_append] at hk ⊢
          cases k with
          | zero =>
            simp only [List.getElem_cons_zero, List.getElem_cons_succ,
              List.getElem_append_left (List.length_pos_of_ne_nil hMne)]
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
          | cons a rest => cases rest with
            | nil => simp at hW0h' hW0t'; exact huv_ne (hW0h'.symm.trans hW0t')
            | cons _ _ => simp at hl1
        have hu_lt : u < S.graph.n := (stripBaseH_isSubgraphOf hSZ_valid hQ_trans).1 u huH
        refine hnoW0 ⟨W0, u, v, hW0p, hW0_len2, hW0h', hW0t', huCore, hvS.1, hvS.2.1, hvS.2.2,
          fun x hx => by
            have hxR := hW0sub x hx; simp only [W_raw, List.mem_append, List.mem_singleton] at hxR
            rcases hxR with (hx1 | hM) | hx2
            · exact hx1 ▸ ⟨hu_lt, huZ⟩
            · exact ⟨(hMsub x hM).1, hM_noZ x hM⟩
            · exact hx2 ▸ ⟨hS.2.2 v hvS.1, hvZ⟩,
          fun x hx => by
            obtain ⟨hxW, hxu, hxv⟩ := (ov_mem_pathInner_iff_list hW0p.2.1 hW0h' hW0t').mp hx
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
        · exact (hQ_trans.1 p hpm).1.2.2.2.1 u hup
        · exact hS.2.2 u (isSegmentList_subset hXQ_seg u huX)
        · exact hS.2.2 u (isSegmentList_subset hYQ_seg u huY)
      refine hnoW0 ⟨[u, v], u, v, ⟨List.cons_ne_nil _ _,
        List.nodup_cons.mpr ⟨by simp [huv_ne], List.nodup_singleton _⟩, fun k hk => by
          have hk0 : k = 0 := by simp at hk; exact hk
          subst hk0; exact hadj⟩,
        by simp, rfl, rfl, huCore, hvS.1, hvS.2.1, hvS.2.2,
        fun x hx => by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
          rcases hx with h | h <;> [exact h ▸ ⟨hu_lt, huZ⟩; exact h ▸ ⟨hS.2.2 v hvS.1, hvZ⟩],
        fun x hx => by simp [pathInner] at hx⟩
  -- Step 2: Extend `W0` to a `Z`-avoiding proper `S`-path `W_ext`.
  rcases hW0_ex with ⟨W0, u, v, hW0p, _, hW0h, hW0t, huCore, hvS, hvNotX, hvNotY, hW0_ltZ, hW0_in⟩
  have hQ_bd : ∀ x, x ∈ boundaryPathsVerts Q ↔ x ∈ (D.pO L).verts ∨ x ∈ (D.pO Rf).verts := by
    intro x; unfold boundaryPathsVerts
    have hQne : Q.paths ≠ [] := List.ne_nil_of_length_pos (by omega)
    have hhd : Q.paths.head? = some (Q.paths[0]'(by omega)) := by
      rw [List.head?_eq_some_head hQne, List.head_eq_getElem_zero]
    have htl : Q.paths.getLast? = some (Q.paths[Q.paths.length - 1]'(by omega)) := by
      rw [List.getLast?_eq_getLast_of_ne_nil hQne, List.getLast_eq_getElem]
    simp only [Set.mem_ofPred_eq, hhd, htl, Option.mem_def, Option.some.injEq, exists_eq_left']
    have h0 := hQ_props ⟨0, by omega⟩; simp only [Fin.getElem_fin] at h0
    have hl := hQ_props ⟨Q.paths.length - 1, by omega⟩; simp only [Fin.getElem_fin] at hl
    rw [h0, hl]
    have h1 : (⟨sk + 20 + 0, by omega⟩ : Fin w) = L := Fin.ext (by dsimp only [L])
    have h2 : (⟨sk + 20 + (Q.paths.length - 1), by omega⟩ : Fin w) = Rf := Fin.ext (by dsimp only [Rf]; omega)
    rw [h1, h2]
  have hmiss_v : ∀ i : Fin w, L.1 ≤ i.1 → i.1 ≤ Rf.1 → v ∉ (D.pO i).verts := by
    intro i hi1 hi2 hvP
    by_cases hf : v = (D.pO i).first
    · subst hf; exact hvNotX (hxs_mem_XQ i hi1 hi2)
    · by_cases hl : v = (D.pO i).last
      · subst hl; exact hvNotY (hys_mem_YQ i hi1 hi2)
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
      · have hnotH := hW0_in x ((ov_mem_pathInner_iff_list hW0p.2.1 hW0h hW0t).mpr ⟨hx, hxu, hxv⟩)
        refine ⟨fun h => hnotH (Or.inl ⟨Q.paths[0]'(by omega), List.getElem_mem _, ?_⟩),
                fun h => hnotH (Or.inl ⟨Q.paths[Q.paths.length - 1]'(by omega), List.getElem_mem _, ?_⟩)⟩
        · have h0 := hQ_props ⟨0, by omega⟩; simp only [Fin.getElem_fin] at h0; rw [h0]; simpa [L] using h
        · have hl := hQ_props ⟨Q.paths.length - 1, by omega⟩; simp only [Fin.getElem_fin] at hl; rw [hl]
          have : (⟨sk + 20 + (Q.paths.length - 1), by omega⟩ : Fin w) = Rf := Fin.ext (by dsimp only [Rf]; omega)
          rwa [this]
  have hW_ext_ex : ∃ (W_ext : Path),
      W_ext.IsPathIn S.graph {x | x < S.graph.n} {e | e < S.graph.m} ∧
      (∀ x ∈ W_ext.inner, x ∉ S.sites) ∧
      (∀ x ∈ W_ext.verts, x ∉ Z) ∧
      (∀ x ∈ W_ext.verts, x ∉ (D.pO L).verts ∧ x ∉ (D.pO Rf).verts) ∧
      (W_ext.first ∈ XQ ∨ W_ext.first ∈ YQ) ∧
      W_ext.first ≠ (D.pO L).first ∧ W_ext.first ≠ (D.pO Rf).first ∧
        W_ext.first ≠ (D.pO L).last ∧ W_ext.first ≠ (D.pO Rf).last ∧
      W_ext.last = v := by
    have hlist_to_ext : ∀ (W : List ℕ) (a : ℕ),
        IsSimplePath S.graph.adj W → W.head? = some a → W.getLast? = some v →
        (∀ x ∈ W, x < S.graph.n ∧ x ∉ Z) →
        (∀ x ∈ W, x ∉ (D.pO L).verts ∧ x ∉ (D.pO Rf).verts) →
        (∀ x ∈ pathInner W, x ∉ S.sites) →
        (a ∈ XQ ∨ a ∈ YQ) →
        a ≠ (D.pO L).first → a ≠ (D.pO Rf).first → a ≠ (D.pO L).last → a ≠ (D.pO Rf).last →
        ∃ W_ext : Path,
          W_ext.IsPathIn S.graph {x | x < S.graph.n} {e | e < S.graph.m} ∧
          (∀ x ∈ W_ext.inner, x ∉ S.sites) ∧
          (∀ x ∈ W_ext.verts, x ∉ Z) ∧
          (∀ x ∈ W_ext.verts, x ∉ (D.pO L).verts ∧ x ∉ (D.pO Rf).verts) ∧
          (W_ext.first ∈ XQ ∨ W_ext.first ∈ YQ) ∧
          W_ext.first ≠ (D.pO L).first ∧ W_ext.first ≠ (D.pO Rf).first ∧
            W_ext.first ≠ (D.pO L).last ∧ W_ext.first ≠ (D.pO Rf).last ∧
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
        (fun h => huCore.2 ((hQ_bd u).mpr (Or.inl (h ▸ path_first_mem_ni (D.hpO_path L).1.1))))
        (fun h => huCore.2 ((hQ_bd u).mpr (Or.inr (h ▸ path_first_mem_ni (D.hpO_path Rf).1.1))))
        (fun h => huCore.2 ((hQ_bd u).mpr (Or.inl (h ▸ path_last_mem_ni (D.hpO_path L).1.1))))
        (fun h => huCore.2 ((hQ_bd u).mpr (Or.inr (h ▸ path_last_mem_ni (D.hpO_path Rf).1.1))))
    · rcases (huCore.1.elim id (fun h => (hu_bank h).elim)) with ⟨p, hpm, hup⟩
      rcases List.mem_iff_getElem.mp hpm with ⟨t, ht, rfl⟩
      let i : Fin w := ⟨sk + 20 + t, by omega⟩
      have hi_verts : (Q.paths[t]'ht).verts = (D.pO i).verts := hQ_props ⟨t, ht⟩
      rw [hi_verts] at hup
      have hi_gtL : L.1 < i.1 := by
        by_contra hle; exact huCore.2 ((hQ_bd u).mpr (Or.inl ((Fin.ext (by dsimp only [i, L] at *; omega) : i = L) ▸ hup)))
      have hi_ltR : i.1 < Rf.1 := by
        by_contra hge; exact huCore.2 ((hQ_bd u).mpr (Or.inr ((Fin.ext (by dsimp only [i, Rf] at *; omega) : i = Rf) ▸ hup)))
      have hxs_i_XQ : (D.pO i).first ∈ XQ := hxs_mem_XQ i (le_of_lt hi_gtL) (le_of_lt hi_ltR)
      have hys_i_YQ : (D.pO i).last ∈ YQ := hys_mem_YQ i (le_of_lt hi_gtL) (le_of_lt hi_ltR)
      have hu_ne_first : u ≠ (D.pO i).first := fun h => hu_bank (Or.inl (h ▸ hxs_i_XQ))
      have hu_ne_last : u ≠ (D.pO i).last := fun h => hu_bank (Or.inr (h ▸ hys_i_YQ))
      rcases List.mem_iff_getElem.mp hup with ⟨ku, hku, hgu⟩
      have hku_lt_last : ku < (D.pO i).verts.length - 1 := by
        by_contra hge; apply hu_ne_last; rw [← hgu, ← path_verts_last_ni (D.hpO_path i).1.1]; congr 1; omega
      let Pref := (pathSlice (D.pO i) 0 ku (Nat.zero_le _) hku).verts
      have hPp_in := pathSlice_isPathIn (D.hpO_path i).1 (Nat.zero_le _) hku
      have hPp : IsSimplePath S.graph.adj Pref := ⟨hPp_in.1, hPp_in.2.1, fun k hk => ov_path_adj_step hPp_in k hk⟩
      have hPh : Pref.head? = some (D.pO i).first := by
        rw [List.head?_eq_some_head hPp.1, List.head_eq_getElem_zero]
        simp only [Pref, pathSlice_getElem, Nat.add_zero, path_verts_zero_ni (D.hpO_path i).1.1]
      have hPt : Pref.getLast? = some u := by
        rw [List.getLast?_eq_getLast_of_ne_nil hPp.1, List.getLast_eq_getElem]
        simp only [Pref, pathSlice_length, pathSlice_getElem, Nat.zero_add, Nat.sub_zero, Nat.add_sub_cancel]
        exact congrArg some hgu
      have hPsub : ∀ x ∈ Pref, x ∈ (D.pO i).verts := fun x hx => by
        rcases (pathSlice_verts_mem _ _ x).mp hx with ⟨m, _, _, hm, rfl⟩; exact List.getElem_mem hm
      have hinter : ∀ x ∈ Pref, x ∈ W0 → x = u := by
        intro x hxP hxW; by_contra hxu
        by_cases hxv : x = v
        · subst x; exact hmiss_v i (by omega) (by omega) (hPsub v hxP)
        · exact hW0_in x ((ov_mem_pathInner_iff_list hW0p.2.1 hW0h hW0t).mpr ⟨hxW, hxu, hxv⟩)
            (Or.inl ⟨Q.paths[t]'ht, List.getElem_mem ht, hi_verts.symm ▸ hPsub x hxP⟩)
      obtain ⟨S_sp, hSp, hSh, hSt, hSm⟩ := ov_simplePath_splice_list hPp hW0p hPt hW0h hinter
      have hi_clean : i ∉ 𝒴 :=
        (Fin.ext (by dsimp only [i]; omega) : (⟨sk + (20 + t), by omega⟩ : Fin w) = i) ▸
          hclean (20 + t) (by omega) (by omega)
      have hne_iL : i ≠ L := fun h => by have := congrArg Fin.val h; omega
      have hne_iR : i ≠ Rf := fun h => by have := congrArg Fin.val h; omega
      have hu_not_site : u ∉ S.sites := by
        have hku0 : 0 < ku := Nat.pos_of_ne_zero fun h =>
          hu_ne_first (by rw [← hgu, ← path_verts_zero_ni (D.hpO_path i).1.1]; congr 1)
        have hin : (D.pO i).verts[ku]'hku ∈ (D.pO i).inner := by
          unfold Path.inner; rw [List.mem_iff_getElem]
          refine ⟨ku - 1, by rw [List.length_dropLast, List.length_tail]; omega, ?_⟩
          rw [List.getElem_dropLast, List.getElem_tail]; congr 1; omega
        exact hgu ▸ (D.hpO_path i).2 _ hin
      refine hlist_to_ext S_sp (D.pO i).first hSp (hSh.trans hPh) (hSt.trans hW0t)
        (fun x hx => (hSm x).mp hx |>.elim
          (fun hP' => ⟨(D.hpO_path i).1.2.2.2.1 x (hPsub x hP'), hpO_noZ i hi_clean x (hPsub x hP')⟩)
          (hW0_ltZ x))
        (fun x hx => (hSm x).mp hx |>.elim
          (fun hP' => ⟨Set.disjoint_left.mp (D.hpO_disj i L hne_iL) (hPsub x hP'),
                       Set.disjoint_left.mp (D.hpO_disj i Rf hne_iR) (hPsub x hP')⟩)
          (hW0_disj_LR x))
        (fun x hx hxS => by
          obtain ⟨hxM, hxf, hxl⟩ := (ov_mem_pathInner_iff_list hSp.2.1 (hSh.trans hPh) (hSt.trans hW0t)).mp hx
          rcases (hSm x).mp hxM with hP' | hW'
          · rcases (pathSlice_verts_mem _ _ x).mp hP' with ⟨m, _, hm2, hm, rfl⟩
            have hm0 : 0 < m := Nat.pos_of_ne_zero fun h =>
              hxf (by subst h; rw [path_verts_zero_ni (D.hpO_path i).1.1])
            have hin : (D.pO i).verts[m]'hm ∈ (D.pO i).inner := by
              unfold Path.inner; rw [List.mem_iff_getElem]
              refine ⟨m - 1, by rw [List.length_dropLast, List.length_tail]; omega, ?_⟩
              rw [List.getElem_dropLast, List.getElem_tail]; congr 1; omega
            exact (D.hpO_path i).2 _ hin hxS
          · by_cases hxu : x = u
            · exact hu_not_site (hxu ▸ hxS)
            · exact hW0_in x ((ov_mem_pathInner_iff_list hW0p.2.1 hW0h hW0t).mpr ⟨hW', hxu, hxl⟩) (Or.inr hxS))
        (Or.inl hxs_i_XQ) (fun h => hne_iL (hxs_inj h)) (fun h => hne_iR (hxs_inj h))
        (hxy_disj i L) (hxy_disj i Rf)
  -- Step 3 + 4: Extract breach jump via `hescape` and route across `b` to `C 15`.
  rcases hW_ext_ex with ⟨W_ext, hWep, hWe_in, hWe_noZ, hWe_disj, haXY, ha1, ha2, ha3, ha4, hWe_l⟩
  obtain ⟨b, J', ja, jb, u', v', hb_rng, hJ'p, hJ'len, hJ'CI, hJ'in, hja1, hja2, hjb1, hjb2,
    hJ'h, hJ't, hu'ja, hv'jb, hu'R, hv'L⟩ :=
    hescape W_ext v hWep hWe_in hWe_noZ hWe_disj haXY ⟨ha1, ha2, ha3, ha4⟩ hWe_l hvS hvNotX hvNotY
  let bP : Fin w := ⟨b.1 - 1, by omega⟩
  let bN : Fin w := ⟨b.1 + 1, by omega⟩
  obtain ⟨E1, hE1p, hE1h, hE1t, hE1sub⟩ := ov_route_to_xLo0_right D (b := b) (by omega) hu'R
  obtain ⟨E2, hE2p, hE2h, hE2t, hE2sub⟩ := ov_route_to_yHi0_left D (b := b) (by omega) hv'L
  obtain ⟨M12, hM12p, hM12h, hM12t, hM12sub⟩ := ni_cat2 hE1p hJ'p hE1h hE1t hJ'h hJ't
  obtain ⟨X2_0, hX20p, hX20h, hX20t, hX20sub⟩ := ni_cat2 hM12p hE2p hM12h hM12t hE2h hE2t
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
    (show D.xLo bN r15 ≤ D.xLo bN r0 by have := D.hxy_ring_ord bN h0_15; have := D.hxy_ord bN r15; omega)
    (by have := D.hxy_ord bN r0; omega)
  have hBot_in := pathSlice_isPathIn (D.hpO_path bP).1
    (show D.yHi bP r0 ≤ D.yHi bP r15 by have := D.hxy_ring_ord bP h0_15; have := D.hxy_ord bP r15; omega)
    (D.hxy_ord bP r15).2.2.2.2
  have hTop_p : IsSimplePath S.graph.adj TopExt := ⟨hTop_in.1, hTop_in.2.1, fun k hk => ov_path_adj_step hTop_in k hk⟩
  have hBot_p : IsSimplePath S.graph.adj BotExt := ⟨hBot_in.1, hBot_in.2.1, fun k hk => ov_path_adj_step hBot_in k hk⟩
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
  obtain ⟨X2a, hX2ap, hX2ah, hX2at, hX2asub⟩ := ni_cat2 hTop_p hX20p hTop_h hTop_t hX20h hX20t
  obtain ⟨X2, hX2p, hX2h, hX2t, hX2sub⟩ := ni_cat2 hX2ap hBot_p hX2ah hX2at hBot_h hBot_t
  let X1 := (pathSlice (D.pO b) (D.xLo b r15) (D.yHi b r15)
    (by have := D.hxy_ord b r15; omega) (D.hxy_ord b r15).2.2.2.2).verts
  have hX1_in := pathSlice_isPathIn (D.hpO_path b).1
    (show D.xLo b r15 ≤ D.yHi b r15 by have := D.hxy_ord b r15; omega) (D.hxy_ord b r15).2.2.2.2
  have hX1p : IsSimplePath S.graph.adj X1 := ⟨hX1_in.1, hX1_in.2.1, fun k hk => ov_path_adj_step hX1_in k hk⟩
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
        have := D.hxy_ord bN r15; have := D.hxy_ring_ord bN h0_15; have := D.hxy_ord bN r0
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
              · exact Or.inr ((ov_mem_pathInner_iff_list hJ'p.2.1 hJ'h hJ't).mpr ⟨hxJ', hxu, hxv⟩)
        · obtain ⟨h1, h2, h3, h4⟩ := hE2sub x hxE2
          refine ⟨h1, hCI0_sub_CI15 x h2, h3, Or.inl ?_⟩
          rcases h4 with hP' | hb'
          · exact ⟨bP, by dsimp only [bP]; omega, by dsimp only [bP]; omega, Or.inr hP'⟩
          · exact ⟨b, by omega, by omega, Or.inr hb'⟩
    · rcases (pathSlice_verts_mem _ _ x).mp hxBot with ⟨m, h1, h2, hm, rfl⟩
      have := D.hxy_ord bP r15; have := D.hxy_ring_ord bP h0_15; have := D.hxy_ord bP r0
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
  let L : Fin w := ⟨sk + 20, by omega⟩
  let Rf : Fin w := ⟨sk + 20 + w' - 1, by omega⟩
  have hLR : L.1 < Rf.1 := by dsimp only [L, Rf]; omega
  have hLR_lt : L < Rf := Fin.mk_lt_mk.mpr hLR
  refine ov_non_isolated_block_cross hS hCyl hs16 D.toFullView hpO_noZ hw' hsk_hi hclean
    hQ_len (fun t => (hQ_props t).1) hQ_planar.1 hQ_planar.2.2.1 hQ_planar.2.2.2.1
    (isIsolatedTransaction_of_bridges_stay_in_H' (deleteVertsSociety_isValid hS Z) hQ_planar)
    hnotIso
    (fun i hi1 hi2 => by
      change (D.pO i).first ∈ D.subBankX L Rf; rw [D.hpO_first]
      have h1 := D.xs_idxOf_strictMono hS hP
      exact (mem_subSlice_iff (le_of_lt (h1 hLR_lt)) (List.idxOf_lt_length_iff.mpr (D.xs_mem_X Rf)) _).mpr
        ⟨X.idxOf (D.xs i),
         (by by_cases h : L.1 = i.1
             · exact le_of_eq (congrArg (List.idxOf · X) (congrArg D.xs (Fin.ext h)))
             · exact le_of_lt (h1 (Fin.lt_def.mpr (by dsimp [L] at h ⊢; omega)))),
         (by by_cases h : i.1 = Rf.1
             · exact le_of_eq (congrArg (List.idxOf · X) (congrArg D.xs (Fin.ext h)))
             · exact le_of_lt (h1 (Fin.lt_def.mpr (by dsimp [Rf] at h ⊢; omega)))),
         List.idxOf_lt_length_iff.mpr (D.xs_mem_X i), List.getElem_idxOf _⟩)
    (fun i hi1 hi2 => by
      change (D.pO i).last ∈ D.subBankY L Rf; rw [D.hpO_last]
      have h1 := D.ys_idxOf_strictAnti hS hP
      exact (mem_subSlice_iff (le_of_lt (h1 hLR_lt)) (List.idxOf_lt_length_iff.mpr (D.ys_mem_Y L)) _).mpr
        ⟨Y.idxOf (D.ys i),
         (by by_cases h : i.1 = Rf.1
             · exact le_of_eq (congrArg (List.idxOf · Y) (congrArg D.ys (Fin.ext h)).symm)
             · exact le_of_lt (h1 (Fin.lt_def.mpr (by dsimp [Rf] at h ⊢; omega)))),
         (by by_cases h : L.1 = i.1
             · exact le_of_eq (congrArg (List.idxOf · Y) (congrArg D.ys (Fin.ext h)).symm)
             · exact le_of_lt (h1 (Fin.lt_def.mpr (by dsimp [L] at h ⊢; omega)))),
         List.idxOf_lt_length_iff.mpr (D.ys_mem_Y i), List.getElem_idxOf _⟩)
    (fun i j h => (D.xs_idxOf_strictMono hS hP).injective (by
      have h' : D.xs i = D.xs j := by rwa [← D.hpO_first i, ← D.hpO_first j]
      rw [h']))
    (fun i j heq => by
      have h' : D.xs i = D.ys j := by rwa [← D.hpO_first i, ← D.hpO_last j]
      exact Set.disjoint_left.mp hP.2.2.2.2.1 (D.xs_mem_X i) (h' ▸ D.ys_mem_Y j))
    (fun W_ext v hWep hWe_in hWe_noZ hWe_disj haXY haNe hWe_l hvS hvNotX hvNotY => by
      have haNe' : W_ext.first ≠ D.xs L ∧ W_ext.first ≠ D.xs Rf ∧ W_ext.first ≠ D.ys L ∧ W_ext.first ≠ D.ys Rf := by
        dsimp only [OrthTransData.toFullView] at haNe
        simpa only [D.hpO_first, D.hpO_last] using haNe
      obtain ⟨J, hJp, hJlen, hJCI, hJin, ⟨uJ, huJ_in, hJh⟩, ⟨vJ, hvJ_out, hJt⟩⟩ :=
        escape_has_strip_jump hS hCyl (by omega) hP D (L := L) (Rf := Rf)
          (by dsimp only [L]; omega) hLR (by dsimp only [Rf]; omega)
          ⟨hWep, hWe_in⟩ hWe_noZ hWe_disj haXY haNe' (hWe_l ▸ hvS) (hWe_l ▸ ⟨hvNotX, hvNotY⟩)
      obtain ⟨j₁, hj1_lo, hj1_hi, huJ_H1⟩ : ∃ j₁ : Fin w, L.1 ≤ j₁.1 ∧ j₁.1 ≤ Rf.1 ∧ uJ ∈ D.innerHVerts j₁ := by
        rcases huJ_in with ⟨j, h1, h2, hj⟩ | ⟨hX, _⟩ | ⟨hY, _⟩
        · exact ⟨j, by omega, by omega, hj⟩
        · exact ⟨L, le_rfl, le_of_lt hLR, Or.inr (Or.inl hX)⟩
        · exact ⟨Rf, le_of_lt hLR, le_rfl, Or.inr (Or.inr hY)⟩
      obtain ⟨j₂, hj2_out, hvJ_H2⟩ : ∃ j₂ : Fin w, (j₂.1 ≤ L.1 ∨ Rf.1 ≤ j₂.1) ∧ vJ ∈ D.innerHVerts j₂ := by
        rcases hvJ_out with ⟨j, h1, hj⟩ | ⟨hY, _⟩ | ⟨hX, _⟩
        · exact ⟨j, by omega, hj⟩
        · exact ⟨L, Or.inl le_rfl, Or.inr (Or.inr hY)⟩
        · exact ⟨Rf, Or.inr le_rfl, Or.inr (Or.inl hX)⟩
      have hj1_clean : j₁ ∉ 𝒴 := by
        dsimp only [L, Rf] at hj1_lo hj1_hi
        exact (Fin.ext (by dsimp; omega) : (⟨sk + (j₁.1 - sk), by omega⟩ : Fin w) = j₁) ▸
          hclean (j₁.1 - sk) (by omega) (by omega)
      have hnot_indep : ¬ SeqIndep j₁ j₂ := fun hind =>
        hj1_clean (hno_jumps J j₁ j₂ hJp hJlen (fun x hx => ⟨(hJCI x hx).1, (hJCI x hx).2.1⟩)
          hJin ⟨uJ, huJ_H1, hJh⟩ ⟨vJ, hvJ_H2, hJt⟩ hind).1
      have hdist1 : j₁.1 ≤ j₂.1 + 1 ∧ j₂.1 ≤ j₁.1 + 1 := by unfold SeqIndep at hnot_indep; omega
      have hdisj := fun a b hne x hx => (D.toFullView.innerHVerts_disj_col a b hne x hx).2
      rcases hj2_out with hj2_L | hj2_R
      · refine ⟨L, J, j₁, j₂, uJ, vJ, ⟨by dsimp [L]; omega, by dsimp [L]; omega⟩, hJp, hJlen,
          fun x hx => ⟨(hJCI x hx).1, (hJCI x hx).2.1, (hJCI x hx).2.2.1⟩, hJin,
          by dsimp only [L] at *; omega, by dsimp only [L] at *; omega,
          by dsimp only [L] at *; omega, by dsimp only [L] at *; omega,
          hJh, hJt, huJ_H1, hvJ_H2, ?_, ?_⟩
        · by_cases he : j₁.1 = L.1 + 1
          · exact Or.inl ((Fin.ext he : j₁ = ⟨L.1 + 1, by dsimp only [L]; omega⟩) ▸ huJ_H1)
          · right; have hj1L : j₁ = L := Fin.ext (by omega)
            rcases huJ_in with ⟨j, h1, _, hj⟩ | hX | ⟨hY, _⟩
            · exact (hdisj j L (fun h => by have := congrArg Fin.val h; omega) uJ hj (hj1L ▸ huJ_H1)).elim
            · exact ⟨Or.inl hX.1, hX.2⟩
            · exact (hdisj Rf L (fun h => by have := congrArg Fin.val h; omega) uJ (Or.inr (Or.inr hY)) (hj1L ▸ huJ_H1)).elim
        · by_cases he : j₂.1 = L.1 - 1
          · exact Or.inl ((Fin.ext he : j₂ = ⟨L.1 - 1, by dsimp only [L]; omega⟩) ▸ hvJ_H2)
          · right; have hj2L : j₂ = L := Fin.ext (by omega)
            rcases hvJ_out with ⟨j, h1, hj⟩ | hY | ⟨hX, _⟩
            · exact (hdisj j L (fun h => by have := congrArg Fin.val h; omega) vJ hj (hj2L ▸ hvJ_H2)).elim
            · exact ⟨rfl, hY.1, hY.2⟩
            · exact (hdisj Rf L (fun h => by have := congrArg Fin.val h; omega) vJ (Or.inr (Or.inl hX)) (hj2L ▸ hvJ_H2)).elim
      · have hJr_p := ov_isSimplePath_reverse_list hJp
        have hJr_h : J.reverse.head? = some vJ := by rw [List.head?_reverse, hJt]
        have hJr_t : J.reverse.getLast? = some uJ := by rw [List.getLast?_reverse, hJh]
        refine ⟨Rf, J.reverse, j₂, j₁, vJ, uJ, ⟨by dsimp [Rf]; omega, by dsimp [Rf]; omega⟩, hJr_p, by simp; exact hJlen,
          fun x hx => let h := hJCI x (List.mem_reverse.mp hx); ⟨h.1, h.2.1, h.2.2.2⟩,
          fun x hx j => by
            obtain ⟨hxR, hxv, hxu⟩ := (ov_mem_pathInner_iff_list hJr_p.2.1 hJr_h hJr_t).mp hx
            exact hJin x ((ov_mem_pathInner_iff_list hJp.2.1 hJh hJt).mpr ⟨List.mem_reverse.mp hxR, hxu, hxv⟩) j,
          by dsimp only [Rf] at *; omega, by dsimp only [Rf] at *; omega,
          by dsimp only [Rf] at *; omega, by dsimp only [Rf] at *; omega,
          hJr_h, hJr_t, hvJ_H2, huJ_H1, ?_, ?_⟩
        · by_cases he : j₂.1 = Rf.1 + 1
          · exact Or.inl ((Fin.ext he : j₂ = ⟨Rf.1 + 1, by dsimp only [Rf]; omega⟩) ▸ hvJ_H2)
          · right; have hj2R : j₂ = Rf := Fin.ext (by omega)
            rcases hvJ_out with ⟨j, _, hj⟩ | ⟨hY, _⟩ | hX
            · exact (hdisj j Rf (fun h => by have := congrArg Fin.val h; omega) vJ hj (hj2R ▸ hvJ_H2)).elim
            · exact (hdisj L Rf (fun h => by have := congrArg Fin.val h; omega) vJ (Or.inr (Or.inr hY)) (hj2R ▸ hvJ_H2)).elim
            · exact ⟨Or.inl hX.1, hX.2⟩
        · by_cases he : j₁.1 = Rf.1 - 1
          · exact Or.inl ((Fin.ext he : j₁ = ⟨Rf.1 - 1, by dsimp only [Rf]; omega⟩) ▸ huJ_H1)
          · right; have hj1R : j₁ = Rf := Fin.ext (by omega)
            rcases huJ_in with ⟨j, _, _, hj⟩ | ⟨hX, _⟩ | hY
            · exact (hdisj j Rf (fun h => by have := congrArg Fin.val h; omega) uJ hj (hj1R ▸ huJ_H1)).elim
            · exact (hdisj L Rf (fun h => by have := congrArg Fin.val h; omega) uJ (Or.inr (Or.inl hX)) (hj1R ▸ huJ_H1)).elim
            · exact ⟨rfl, hY.1, hY.2⟩)

end

end Wall

end MinorDecomp
