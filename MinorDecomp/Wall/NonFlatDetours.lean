module

public import MinorDecomp.Wall.JumpElim
public import MinorDecomp.Wall.BlockSubtrans
public import MinorDecomp.Wall.NonFlatRawCross
import MinorDecomp.Wall.NonFlatOpenArcs
import Mathlib.Data.List.GetD
import Mathlib.Data.List.OfFn
import MinorDecomp.Wram.FastArithHook

namespace MinorDecomp

namespace Wall

private lemma disj_ivl_2x2 {t a1 b1 a2 b2 c1 d1 c2 d2 : ℕ}
    (h1 : (a1 ≤ t ∧ t ≤ b1) ∨ (a2 ≤ t ∧ t ≤ b2))
    (h2 : (c1 ≤ t ∧ t ≤ d1) ∨ (c2 ≤ t ∧ t ≤ d2))
    (h11 : b1 < c1 ∨ d1 < a1) (h12 : b1 < c2 ∨ d2 < a1)
    (h21 : b2 < c1 ∨ d1 < a2) (h22 : b2 < c2 ∨ d2 < a2) : False := by omega

private lemma disj_ivl_out {t a1 b1 a2 b2 L R : ℕ}
    (h1 : (a1 ≤ t ∧ t ≤ b1) ∨ (a2 ≤ t ∧ t ≤ b2)) (h2 : t < L ∨ R < t)
    (hL1 : L ≤ a1) (hR1 : b1 < R) (hL2 : L < a2) (hR2 : b2 ≤ R) : False := by omega

private lemma disj_ivl_in {t a1 b1 a2 b2 L R : ℕ}
    (h1 : (a1 ≤ t ∧ t ≤ b1) ∨ (a2 ≤ t ∧ t ≤ b2)) (h2 : L < t ∧ t < R)
    (hL1 : b1 ≤ L) (hR2 : R ≤ a2) : False := by omega

private lemma orth_ring_len2 {S : Society} {R : Rendition} {T : TracedMap S R}
    {hR : R.IsRendition S} {arcChoice : Fin R.cells.length → Bool}
    {s : ℕ} {hs : 0 < s} {C : Fin s → Cycle} {hN : T.IsNest hR C}
    {P : Transaction} {X Y : List ℕ} {w : ℕ}
    (D : OrthTransData T hR arcChoice hs hN P X Y w) (r : Fin s) :
    2 ≤ (D.ringCyc r).verts.length := by
  have h0 := D.hc_bounds r ⟨0, by have := D.hw_pos; omega⟩
  have h1 := D.hc_bounds r ⟨1, by have := D.hw_pos; omega⟩
  have hs01 := D.hc_strict r (show (⟨0, by have := D.hw_pos; omega⟩ : Fin (2 * w)) < ⟨1, by have := D.hw_pos; omega⟩ from
    Fin.mk_lt_mk.mpr (by omega))
  omega

private lemma orth_c_lt {S : Society} {R : Rendition} {T : TracedMap S R}
    {hR : R.IsRendition S} {arcChoice : Fin R.cells.length → Bool}
    {s : ℕ} {hs : 0 < s} {C : Fin s → Cycle} {hN : T.IsNest hR C}
    {P : Transaction} {X Y : List ℕ} {w : ℕ}
    (D : OrthTransData T hR arcChoice hs hN P X Y w) (r : Fin s)
    {i j : ℕ} (hij : i < j) (hj : j < 2 * w) :
    D.cHi r ⟨i, by omega⟩ < D.cLo r ⟨j, hj⟩ :=
  D.hc_strict r (Fin.mk_lt_mk.mpr hij)

private lemma orth_c_le {S : Society} {R : Rendition} {T : TracedMap S R}
    {hR : R.IsRendition S} {arcChoice : Fin R.cells.length → Bool}
    {s : ℕ} {hs : 0 < s} {C : Fin s → Cycle} {hN : T.IsNest hR C}
    {P : Transaction} {X Y : List ℕ} {w : ℕ}
    (D : OrthTransData T hR arcChoice hs hN P X Y w) (r : Fin s)
    {i j : ℕ} (hij : i ≤ j) (hj : j < 2 * w) :
    D.cLo r ⟨i, by omega⟩ ≤ D.cLo r ⟨j, hj⟩ ∧ D.cHi r ⟨i, by omega⟩ ≤ D.cHi r ⟨j, hj⟩ := by
  rcases eq_or_lt_of_le hij with rfl | hlt
  · exact ⟨le_rfl, le_rfl⟩
  · have h1 := orth_c_lt D r hlt hj
    have hb1 := (D.hc_bounds r ⟨i, by omega⟩).1
    have hb2 := (D.hc_bounds r ⟨j, hj⟩).1
    omega

private lemma orth_ring_col_idx {S : Society} {R : Rendition} {T : TracedMap S R}
    {hR : R.IsRendition S} {arcChoice : Fin R.cells.length → Bool}
    {s : ℕ} {hs : 0 < s} {C : Fin s → Cycle} {hN : T.IsNest hR C}
    {P : Transaction} {X Y : List ℕ} {w : ℕ}
    (D : OrthTransData T hR arcChoice hs hN P X Y w) (r : Fin s) (col : Fin w) {v : ℕ}
    (hvP : v ∈ (D.pO col).verts) (hvC : v ∈ (C r).verts) :
    ∃ (t : ℕ) (ht : t < ((D.ringCyc r).verts.rotate (D.rot r)).length),
      ((D.ringCyc r).verts.rotate (D.rot r))[t]'ht = v ∧
      ((D.cLo r ⟨col.1, by omega⟩ ≤ t ∧ t ≤ D.cHi r ⟨col.1, by omega⟩) ∨
       (D.cLo r ⟨2 * w - 1 - col.1, by omega⟩ ≤ t ∧ t ≤ D.cHi r ⟨2 * w - 1 - col.1, by omega⟩)) := by
  rcases List.mem_iff_getElem.mp hvP with ⟨k, hk, rfl⟩
  rcases (D.hxy_mem_C col r k hk).mp hvC with hX | hY
  · obtain ⟨t, h1, h2, ht, heq⟩ := (D.hc_mem_X r col _).mp ⟨k, hX.1, hX.2, hk, rfl⟩
    exact ⟨t, ht, heq, Or.inl ⟨h1, h2⟩⟩
  · obtain ⟨t, h1, h2, ht, heq⟩ := (D.hc_mem_Y r col _).mp ⟨k, hY.1, hY.2, hk, rfl⟩
    exact ⟨t, ht, heq, Or.inr ⟨h1, h2⟩⟩

private lemma orth_ring_col_idx_eq {S : Society} {R : Rendition} {T : TracedMap S R}
    {hR : R.IsRendition S} {arcChoice : Fin R.cells.length → Bool}
    {s : ℕ} {hs : 0 < s} {C : Fin s → Cycle} {hN : T.IsNest hR C}
    {P : Transaction} {X Y : List ℕ} {w : ℕ}
    (D : OrthTransData T hR arcChoice hs hN P X Y w) (r : Fin s) (col : Fin w)
    {t : ℕ} (ht : t < ((D.ringCyc r).verts.rotate (D.rot r)).length)
    (hvP : ((D.ringCyc r).verts.rotate (D.rot r))[t]'ht ∈ (D.pO col).verts) :
    (D.cLo r ⟨col.1, by omega⟩ ≤ t ∧ t ≤ D.cHi r ⟨col.1, by omega⟩) ∨
    (D.cLo r ⟨2 * w - 1 - col.1, by omega⟩ ≤ t ∧ t ≤ D.cHi r ⟨2 * w - 1 - col.1, by omega⟩) := by
  have hvC : ((D.ringCyc r).verts.rotate (D.rot r))[t]'ht ∈ (C r).verts :=
    (D.hringCyc_verts r _).mp (List.mem_rotate.mp (List.getElem_mem ht))
  obtain ⟨t', ht', heq, hr⟩ := orth_ring_col_idx D r col hvP hvC
  have hnd : ((D.ringCyc r).verts.rotate (D.rot r)).Nodup :=
    List.nodup_rotate.mpr (D.hringCyc_isCycle r).2.2.1
  have hteq : t' = t := (hnd.getElem_inj_iff).mp heq
  exact hteq ▸ hr

/-- Splice two ring-arc simple paths `Arc1` (`u → pO[xHi]`) and `Arc2` (`pO[yLo] → v`) with the
column segment `Mid = pO[xHi..yLo]`. -/
private lemma splice_orth_detour_core {S : Society} {R : Rendition} {T : TracedMap S R}
    {hR : R.IsRendition S} {arcChoice : Fin R.cells.length → Bool}
    {s : ℕ} {hs : 0 < s} {C : Fin s → Cycle} {hN : T.IsNest hR C}
    {P : Transaction} {X Y : List ℕ} {w : ℕ}
    (D : OrthTransData T hR arcChoice hs hN P X Y w) (r : Fin s) (col : Fin w)
    {lo1 hi1 lo2 hi2 u v : ℕ} {Arc1 Arc2 : List ℕ}
    (hhi1_lt_lo2 : hi1 < lo2)
    (ht1_mem : ∃ (t1 : ℕ) (ht1 : t1 < ((D.ringCyc r).verts.rotate (D.rot r)).length),
      lo1 ≤ t1 ∧ t1 ≤ hi1 ∧ ((D.ringCyc r).verts.rotate (D.rot r))[t1]'ht1 = (D.pO col).verts[D.xHi col r]'(by have := D.hxy_ord col r; omega))
    (ht2_mem : ∃ (t2 : ℕ) (ht2 : t2 < ((D.ringCyc r).verts.rotate (D.rot r)).length),
      lo2 ≤ t2 ∧ t2 ≤ hi2 ∧ ((D.ringCyc r).verts.rotate (D.rot r))[t2]'ht2 = (D.pO col).verts[D.yLo col r]'(by have := D.hxy_ord col r; omega))
    (hA1p : IsSimplePath S.graph.adj Arc1) (hA1h : Arc1.head? = some u)
    (hA1t : Arc1.getLast? = some ((D.pO col).verts[D.xHi col r]'(by have := D.hxy_ord col r; omega)))
    (hA1m : ∀ x, x ∈ Arc1 ↔ ∃ (t : ℕ) (ht : t < ((D.ringCyc r).verts.rotate (D.rot r)).length),
      lo1 ≤ t ∧ t ≤ hi1 ∧ ((D.ringCyc r).verts.rotate (D.rot r))[t]'ht = x)
    (hA2p : IsSimplePath S.graph.adj Arc2)
    (hA2h : Arc2.head? = some ((D.pO col).verts[D.yLo col r]'(by have := D.hxy_ord col r; omega)))
    (hA2t : Arc2.getLast? = some v)
    (hA2m : ∀ x, x ∈ Arc2 ↔ ∃ (t : ℕ) (ht : t < ((D.ringCyc r).verts.rotate (D.rot r)).length),
      lo2 ≤ t ∧ t ≤ hi2 ∧ ((D.ringCyc r).verts.rotate (D.rot r))[t]'ht = x) :
    let ov := (D.ringCyc r).verts.rotate (D.rot r)
    let CIr := T.closedInnerSubgraph arcChoice (T.fullTrace hR (hN.grounded r) (hN.avoids_center r)) (C r)
    ∃ Det : List ℕ, IsSimplePath S.graph.adj Det ∧ Det.head? = some u ∧ Det.getLast? = some v ∧
      (∀ x ∈ Det, x ∈ CIr.verts ∧ x < S.graph.n) ∧
      (∀ x ∈ Det, x ∈ (D.pO col).verts ∨
        ∃ (t : ℕ) (ht : t < ov.length), ov[t]'ht = x ∧ ((lo1 ≤ t ∧ t ≤ hi1) ∨ (lo2 ≤ t ∧ t ≤ hi2))) ∧
      (∀ x ∈ pathInner Det, x ∈ (D.pO col).verts ∨
        ∃ (t : ℕ) (ht : t < ov.length), ov[t]'ht = x ∧
          ((lo1 ≤ t ∧ t ≤ hi1 ∧ ov[t]'ht ≠ u) ∨ (lo2 ≤ t ∧ t ≤ hi2 ∧ ov[t]'ht ≠ v))) := by
  intro ov CIr
  have hnd : ov.Nodup := List.nodup_rotate.mpr (D.hringCyc_isCycle r).2.2.1
  have hord := D.hxy_ord col r
  obtain ⟨t1, ht1_lt, ht1_lo, ht1_hi, ht1_eq⟩ := ht1_mem
  obtain ⟨t2, ht2_lt, ht2_lo, ht2_hi, ht2_eq⟩ := ht2_mem
  let Mid := (pathSlice (D.pO col) (D.xHi col r) (D.yLo col r) (by omega) (by omega)).verts
  have hMidp : IsSimplePath S.graph.adj Mid := path_isSimplePath_nf (pathSlice_isPathIn (D.hpO_path col).1 _ _)
  have hMidh : Mid.head? = some ((D.pO col).verts[D.xHi col r]'(by omega)) :=
    (path_head_eq_nf hMidp.1).trans (congrArg some (pathSlice_first _ _))
  have hMidt : Mid.getLast? = some ((D.pO col).verts[D.yLo col r]'(by omega)) :=
    (path_getLast_eq_nf hMidp.1).trans (congrArg some (pathSlice_last _ _))
  have hMid_C : ∀ x ∈ Mid, x ∈ (C r).verts →
      x = (D.pO col).verts[D.xHi col r]'(by omega) ∨ x = (D.pO col).verts[D.yLo col r]'(by omega) := by
    intro x hx hxC
    rcases (pathSlice_verts_mem _ _ x).mp hx with ⟨k, hk1, hk2, hklt, rfl⟩
    rcases (D.hxy_mem_C col r k hklt).mp hxC with hX | hY
    · left; congr 1; omega
    · right; congr 1; omega
  have hA1_Mid : ∀ x ∈ Arc1, x ∈ Mid → x = (D.pO col).verts[D.xHi col r]'(by omega) := by
    intro x hx1 hxM
    obtain ⟨t, ht_lt, _, ht_hi, rfl⟩ := (hA1m x).mp hx1
    have hxC : ov[t]'ht_lt ∈ (C r).verts := (D.hringCyc_verts r _).mp (List.mem_rotate.mp (List.getElem_mem ht_lt))
    rcases hMid_C _ hxM hxC with h | h
    · exact h
    · exfalso; have := (hnd.getElem_inj_iff).mp (h.trans ht2_eq.symm); omega
  obtain ⟨hAMp, hAMh, hAMt, hAMm, _⟩ := simplePath_splice_nf hA1p hMidp hA1t hMidh hA1_Mid
  have hAM_A2 : ∀ x ∈ Arc1 ++ Mid.tail, x ∈ Arc2 → x = (D.pO col).verts[D.yLo col r]'(by omega) := by
    intro x hxAM hx2
    obtain ⟨t, ht_lt, ht_lo, _, rfl⟩ := (hA2m x).mp hx2
    rcases (hAMm _).mp hxAM with hx1 | hxM
    · exfalso; obtain ⟨t', _, _, ht'_hi, heq⟩ := (hA1m _).mp hx1
      have := (hnd.getElem_inj_iff).mp heq; omega
    · have hxC : ov[t]'ht_lt ∈ (C r).verts := (D.hringCyc_verts r _).mp (List.mem_rotate.mp (List.getElem_mem ht_lt))
      rcases hMid_C _ hxM hxC with h | h
      · exfalso; have := (hnd.getElem_inj_iff).mp (h.trans ht1_eq.symm); omega
      · exact h
  obtain ⟨hDp, hDh, hDt, hDm, _⟩ := simplePath_splice_nf hAMp hA2p (hAMt.trans hMidt) hA2h hAM_A2
  let Det := (Arc1 ++ Mid.tail) ++ Arc2.tail
  have hDet_hd : Det.head? = some u := hDh.trans (hAMh.trans hA1h)
  have hDet_tl : Det.getLast? = some v := hDt.trans hA2t
  refine ⟨Det, hDp, hDet_hd, hDet_tl, ?_, ?_, ?_⟩
  · intro x hx
    rcases (hDm x).mp hx with hvAM | hv2
    · rcases (hAMm x).mp hvAM with hv1 | hvM
      · obtain ⟨t, ht_lt, _, _, rfl⟩ := (hA1m x).mp hv1
        have hvC := (D.hringCyc_verts r _).mp (List.mem_rotate.mp (List.getElem_mem ht_lt))
        exact ⟨Or.inr hvC, (hN.grounded r).1.2.2.2.2.1 _ hvC⟩
      · rcases (pathSlice_verts_mem _ _ x).mp hvM with ⟨k, hk1, hk2, hklt, rfl⟩
        exact ⟨D.hxy_closedInner col r k hklt ⟨by omega, by omega⟩, (D.hpO_path col).1.2.2.2.1 _ (List.getElem_mem hklt)⟩
    · obtain ⟨t, ht_lt, _, _, rfl⟩ := (hA2m x).mp hv2
      have hvC := (D.hringCyc_verts r _).mp (List.mem_rotate.mp (List.getElem_mem ht_lt))
      exact ⟨Or.inr hvC, (hN.grounded r).1.2.2.2.2.1 _ hvC⟩
  · intro x hx
    rcases (hDm x).mp hx with hvAM | hv2
    · rcases (hAMm x).mp hvAM with hv1 | hvM
      · right; obtain ⟨t, ht, h1, h2, rfl⟩ := (hA1m x).mp hv1; exact ⟨t, ht, rfl, Or.inl ⟨h1, h2⟩⟩
      · left; rcases (pathSlice_verts_mem _ _ x).mp hvM with ⟨_, _, _, hklt, rfl⟩; exact List.getElem_mem hklt
    · right; obtain ⟨t, ht, h1, h2, rfl⟩ := (hA2m x).mp hv2; exact ⟨t, ht, rfl, Or.inr ⟨h1, h2⟩⟩
  · intro x hx
    obtain ⟨hvD, hxu, hxv⟩ := (mem_pathInner_iff_nf hDp.2.1 hDet_hd hDet_tl x).mp hx
    rcases (hDm x).mp hvD with hvAM | hv2
    · rcases (hAMm x).mp hvAM with hv1 | hvM
      · right; obtain ⟨t, ht, h1, h2, rfl⟩ := (hA1m x).mp hv1; exact ⟨t, ht, rfl, Or.inl ⟨h1, h2, hxu⟩⟩
      · left; rcases (pathSlice_verts_mem _ _ x).mp hvM with ⟨_, _, _, hklt, rfl⟩; exact List.getElem_mem hklt
    · right; obtain ⟨t, ht, h1, h2, rfl⟩ := (hA2m x).mp hv2; exact ⟨t, ht, rfl, Or.inr ⟨h1, h2, hxv⟩⟩

private lemma detour_CI_facts {S : Society} {R : Rendition} {T : TracedMap S R}
    {hR : R.IsRendition S} (hCyl : R.IsCylindrical)
    {arcChoice : Fin R.cells.length → Bool}
    {s : ℕ} {hs : 0 < s} (hs17 : 17 ≤ s) {C : Fin s → Cycle} {hN : T.IsNest hR C} :
    let r15 : Fin s := ⟨15, by omega⟩
    let CI15 := T.closedInnerSubgraph arcChoice (T.fullTrace hR (hN.grounded r15) (hN.avoids_center r15)) (C r15)
    (∀ (r : Fin s), r.1 ≤ 15 →
      (T.closedInnerSubgraph arcChoice (T.fullTrace hR (hN.grounded r) (hN.avoids_center r)) (C r)).verts ⊆ CI15.verts) ∧
    (∀ {r₁ r₂ : Fin s}, r₁ < r₂ →
      ∀ v ∈ (T.closedInnerSubgraph arcChoice (T.fullTrace hR (hN.grounded r₁) (hN.avoids_center r₁)) (C r₁)).verts,
      v ∉ (C r₂).verts) := by
  intro r15 CI15
  refine ⟨?_, fun hlt v hv1 hv2 => Set.disjoint_left.mp (T.lemma_10_3_part1 hR hCyl arcChoice hN hlt).1 hv1 (Or.inr hv2)⟩
  intro r hr v hv
  by_cases he : r.1 = 15
  · have hr_eq : r = r15 := Fin.ext he; subst hr_eq; exact hv
  · have hlt : r < r15 := Fin.mk_lt_mk.mpr (by omega)
    have hmono := (hN.fullTrace_inner_mono arcChoice (le_of_lt hlt)).1
    rcases hv with hI | hC
    · exact Or.inl (hmono hI)
    · have hnotO : v ∉ (T.outerSubgraph arcChoice (T.fullTrace hR (hN.grounded r15) (hN.avoids_center r15))).verts := fun hO =>
        Set.disjoint_left.mp (T.lemma_10_3_part1 hR hCyl arcChoice hN hlt).1 (Or.inr hC) (Or.inl hO)
      have hv_lt := (hN.grounded r).1.2.2.2.2.1 v hC
      have hpart : v ∈ (T.innerSubgraph arcChoice (T.fullTrace hR (hN.grounded r15) (hN.avoids_center r15))).verts ∪
          (T.outerSubgraph arcChoice (T.fullTrace hR (hN.grounded r15) (hN.avoids_center r15))).verts := by
        rw [(T.inner_outer_partition hR hCyl arcChoice
          (T.fullTrace_isCycle hR (hN.grounded r15) (hN.avoids_center r15)) (hN.separates r15)).2.2.2.1]
        exact hv_lt
      exact Or.inl (hpart.resolve_right hnotO)

private lemma build_nonFlat_detourL {S : Society} {R : Rendition} {T : TracedMap S R}
    {hR : R.IsRendition S} {arcChoice : Fin R.cells.length → Bool}
    {s : ℕ} {hs : 0 < s} (hs17 : 17 ≤ s) {C : Fin s → Cycle} {hN : T.IsNest hR C}
    {P : Transaction} {X Y : List ℕ} {w : ℕ}
    (D : OrthTransData T hR arcChoice hs hN P X Y w)
    {𝒴 : Finset (Fin w)} {sk w' : ℕ} (hsk_hi : sk + w' + 40 ≤ w)
    (hclean : ∀ d : ℕ, d < w' + 40 → ∀ hlt : sk + d < w, (⟨sk + d, hlt⟩ : Fin w) ∉ 𝒴)
    {stripVerts : Set ℕ}
    (hpO_out_strip : ∀ col : Fin w, col ∉ 𝒴 →
      (col.1 < sk + 20 ∨ sk + 20 + w' - 1 < col.1) → ∀ v ∈ (D.pO col).verts, v ∉ stripVerts)
    (hOpenL_out_strip : ∀ m : Fin 15, ∀ v,
      (∃ (t : ℕ) (ht : t < ((D.ringCyc ⟨m.1 + 1, by omega⟩).verts.rotate (D.rot ⟨m.1 + 1, by omega⟩)).length),
        ((D.ringCyc ⟨m.1 + 1, by omega⟩).verts.rotate (D.rot ⟨m.1 + 1, by omega⟩))[t]'ht = v ∧
        (t < D.cLo ⟨m.1 + 1, by omega⟩ ⟨sk + 17, by omega⟩ ∨
         D.cHi ⟨m.1 + 1, by omega⟩ ⟨2 * w - 1 - (sk + 17), by omega⟩ < t)) →
      v ∉ stripVerts)
    (m : Fin 15) :
    let colL0 : Fin w := ⟨sk + 17, by omega⟩
    let colR0 : Fin w := ⟨sk + 20 + w' + 1, by omega⟩
    let radCol : Fin 5 → Fin w := fun i => match i.1 with
      | 0 => colL0 | 1 => ⟨sk + 18, by omega⟩ | 2 => ⟨sk + 19, by omega⟩
      | 3 => ⟨sk + 20 + w', by omega⟩ | _ => colR0
    let ringOf (m : Fin 15) : Fin s := ⟨m.1 + 1, by omega⟩
    let r := ringOf m
    let col : Fin w := ⟨sk + 16 - m.1, by omega⟩
    let CIr := T.closedInnerSubgraph arcChoice (T.fullTrace hR (hN.grounded r) (hN.avoids_center r)) (C r)
    let OpenArcL (m' : Fin 15) : Set ℕ :=
      let r' := ringOf m'
      let ov' := (D.ringCyc r').verts.rotate (D.rot r')
      {v | ∃ (t : ℕ) (ht : t < ov'.length), ov'[t]'ht = v ∧
        (t < D.cLo r' ⟨colL0.1, by omega⟩ ∨ D.cHi r' ⟨2 * w - 1 - colL0.1, by omega⟩ < t)}
    let uLm : ℕ := ((D.ringCyc r).verts.rotate (D.rot r))[D.cLo r ⟨colL0.1, by omega⟩]'(by
      rw [List.length_rotate]; have := D.hc_bounds r ⟨colL0.1, by omega⟩; omega)
    let vLm : ℕ := ((D.ringCyc r).verts.rotate (D.rot r))[D.cHi r ⟨2 * w - 1 - colL0.1, by omega⟩]'(by
      rw [List.length_rotate]; exact (D.hc_bounds r ⟨2 * w - 1 - colL0.1, by omega⟩).2)
    ∃ Det : List ℕ, IsSimplePath S.graph.adj Det ∧ Det.head? = some uLm ∧ Det.getLast? = some vLm ∧
      (∀ v ∈ Det, v ∈ CIr.verts ∧ v < S.graph.n) ∧
      (∀ v ∈ Det, v ∈ (D.pO col).verts ∨
        ∃ (t : ℕ) (ht : t < ((D.ringCyc r).verts.rotate (D.rot r)).length),
          ((D.ringCyc r).verts.rotate (D.rot r))[t]'ht = v ∧
          ((D.cLo r ⟨col.1, by omega⟩ ≤ t ∧ t ≤ D.cLo r ⟨colL0.1, by omega⟩) ∨
           (D.cHi r ⟨2 * w - 1 - colL0.1, by omega⟩ ≤ t ∧ t ≤ D.cHi r ⟨2 * w - 1 - col.1, by omega⟩))) ∧
      (∀ v ∈ pathInner Det, v ∉ stripVerts ∧
        (∀ i : Fin 5, v ∉ (D.pO (radCol i)).verts) ∧
        (∀ m' : Fin 15, v ∈ (C (ringOf m')).verts → v ∈ OpenArcL m')) := by
  intro colL0 colR0 radCol ringOf r col CIr OpenArcL uLm vLm
  let ov := (D.ringCyc r).verts.rotate (D.rot r)
  have hord := D.hxy_ord col r
  have hlen_ov : ov.length = (D.ringCyc r).verts.length := by simp [ov]
  obtain ⟨t1, ht1_lo, ht1_hi, ht1_lt, ht1_eq⟩ :=
    (D.hc_mem_X r col _).mp ⟨D.xHi col r, hord.1, le_rfl, by omega, rfl⟩
  obtain ⟨t2, ht2_lo, ht2_hi, ht2_lt, ht2_eq⟩ :=
    (D.hc_mem_Y r col _).mp ⟨D.yLo col r, le_rfl, hord.2.2.2.1, by omega, rfl⟩
  have h1 := orth_c_lt D r (i := col.1) (j := colL0.1) (by dsimp only [col, colL0]; omega) (by omega)
  have h2 := orth_c_lt D r (i := colL0.1) (j := 2 * w - 1 - colL0.1) (by dsimp only [colL0]; omega) (by omega)
  have h3 := orth_c_lt D r (i := 2 * w - 1 - colL0.1) (j := 2 * w - 1 - col.1) (by dsimp only [col, colL0]; omega) (by omega)
  have hbL := D.hc_bounds r ⟨colL0.1, by omega⟩
  have hbR := D.hc_bounds r ⟨2 * w - 1 - colL0.1, by omega⟩
  obtain ⟨hA1p, hA1h, hA1t, hA1m⟩ := cycle_arc_simplePath (D.hringCyc_isCycle r) (orth_ring_len2 D r) (D.rot r)
    t1 (D.cLo r ⟨colL0.1, by omega⟩) (by omega) (by omega)
  obtain ⟨hA2p, hA2h, hA2t, hA2m⟩ := cycle_arc_simplePath (D.hringCyc_isCycle r) (orth_ring_len2 D r) (D.rot r)
    (D.cHi r ⟨2 * w - 1 - colL0.1, by omega⟩) t2 (by omega) (by rw [← hlen_ov]; exact ht2_lt)
  obtain ⟨Det, hDp, hDh, hDt, hCI, hloc, hinner⟩ := splice_orth_detour_core D r col
    (lo1 := t1) (hi1 := D.cLo r ⟨colL0.1, by omega⟩)
    (lo2 := D.cHi r ⟨2 * w - 1 - colL0.1, by omega⟩) (hi2 := t2)
    (u := uLm) (v := vLm) (by omega)
    ⟨t1, ht1_lt, le_rfl, by omega, ht1_eq⟩ ⟨t2, ht2_lt, by omega, le_rfl, ht2_eq⟩
    (isSimplePath_reverse_nf hA1p) (by rw [List.head?_reverse, hA1t])
    ((List.getLast?_reverse.trans hA1h).trans (congrArg some ht1_eq))
    (fun x => (List.mem_reverse.trans (hA1m x)).trans ⟨fun ⟨t, a, b, c, d⟩ => ⟨t, c, a, b, d⟩, fun ⟨t, c, a, b, d⟩ => ⟨t, a, b, c, d⟩⟩)
    (isSimplePath_reverse_nf hA2p) ((List.head?_reverse.trans hA2t).trans (congrArg some ht2_eq))
    (by rw [List.getLast?_reverse, hA2h])
    (fun x => (List.mem_reverse.trans (hA2m x)).trans ⟨fun ⟨t, a, b, c, d⟩ => ⟨t, c, a, b, d⟩, fun ⟨t, c, a, b, d⟩ => ⟨t, a, b, c, d⟩⟩)
  refine ⟨Det, hDp, hDh, hDt, hCI, ?_, ?_⟩
  · intro v hv
    rcases hloc v hv with hP | ⟨t, ht, rfl, ⟨a, b⟩ | ⟨a, b⟩⟩
    · exact Or.inl hP
    · exact Or.inr ⟨t, ht, rfl, Or.inl ⟨by omega, b⟩⟩
    · exact Or.inr ⟨t, ht, rfl, Or.inr ⟨a, by omega⟩⟩
  · intro v hv
    have hv_case : v ∈ (D.pO col).verts ∨ v ∈ OpenArcL m := by
      rcases hinner v hv with hP | ⟨t, ht, rfl, ⟨_, b, hne⟩ | ⟨a, _, hne⟩⟩
      · exact Or.inl hP
      · exact Or.inr ⟨t, ht, rfl, Or.inl (lt_of_le_of_ne b fun heq => hne (by dsimp only [uLm, r]; congr 1))⟩
      · exact Or.inr ⟨t, ht, rfl, Or.inr (lt_of_le_of_ne a fun heq => hne (by dsimp only [vLm, r]; congr 1; exact heq.symm))⟩
    have hrad_b : ∀ i : Fin 5, colL0.1 ≤ (radCol i).1 ∧ (radCol i).1 ≤ colR0.1 := by
      intro i; fin_cases i <;> simp [radCol, colL0, colR0] <;> omega
    refine ⟨?_, ?_, ?_⟩
    · rcases hv_case with hP | hO
      · have hcol_c : col ∉ 𝒴 := by
          have heq : col = ⟨sk + (16 - m.1), by omega⟩ := Fin.ext (by dsimp only [col]; omega)
          rw [heq]; exact hclean (16 - m.1) (by omega) (by omega)
        exact hpO_out_strip col hcol_c (Or.inl (by dsimp only [col]; omega)) v hP
      · exact hOpenL_out_strip m v hO
    · intro i hvR
      rcases hv_case with hP | ⟨t, ht, rfl, hts⟩
      · have hne : col ≠ radCol i := fun h => by have hval := congrArg Fin.val h; have hb := hrad_b i; dsimp only [col, colL0] at hval hb; omega
        exact Set.disjoint_left.mp (D.hpO_disj col (radCol i) hne) hP hvR
      · have hb := hrad_b i
        have hlo1 := (orth_c_le D r hb.1 (by omega)).1
        have hhi1 := lt_of_lt_of_le (orth_c_lt D r (i := (radCol i).1) (j := 2 * w - 1 - colL0.1) (by have := (radCol i).2; omega) (by omega)) hbR.1
        have hlo2 := lt_of_le_of_lt hbL.1 (orth_c_lt D r (i := colL0.1) (j := 2 * w - 1 - (radCol i).1) (by have := (radCol i).2; omega) (by omega))
        have hhi2 := (orth_c_le D r (i := 2 * w - 1 - (radCol i).1) (j := 2 * w - 1 - colL0.1) (by omega) (by omega)).2
        exact disj_ivl_out (orth_ring_col_idx_eq D r (radCol i) ht hvR) hts hlo1 hhi1 hlo2 hhi2
    · intro m' hvC'
      rcases hv_case with hP | hO
      · obtain ⟨t', ht', heq, ⟨a, b⟩ | ⟨a, b⟩⟩ := orth_ring_col_idx D (ringOf m') col hP hvC'
        · have := orth_c_lt D (ringOf m') (i := col.1) (j := colL0.1) (by dsimp only [col, colL0]; omega) (by omega)
          exact ⟨t', ht', heq, Or.inl (by omega)⟩
        · have := orth_c_lt D (ringOf m') (i := 2 * w - 1 - colL0.1) (j := 2 * w - 1 - col.1) (by dsimp only [col, colL0]; omega) (by omega)
          exact ⟨t', ht', heq, Or.inr (by omega)⟩
      · have hm'_eq : m' = m := by
          by_contra hne
          rcases hO with ⟨t, ht, rfl, _⟩
          have hvC : ov[t]'ht ∈ (C r).verts := (D.hringCyc_verts r _).mp (List.mem_rotate.mp (List.getElem_mem ht))
          exact Set.disjoint_left.mp (hN.disjoint r (ringOf m') (fun h => hne (Fin.ext (by have := congrArg Fin.val h; dsimp only [r, ringOf] at this; omega)))) hvC hvC'
        exact hm'_eq ▸ hO

private lemma build_nonFlat_detourR {S : Society} {R : Rendition} {T : TracedMap S R}
    {hR : R.IsRendition S} {arcChoice : Fin R.cells.length → Bool}
    {s : ℕ} {hs : 0 < s} (hs17 : 17 ≤ s) {C : Fin s → Cycle} {hN : T.IsNest hR C}
    {P : Transaction} {X Y : List ℕ} {w : ℕ}
    (D : OrthTransData T hR arcChoice hs hN P X Y w)
    {𝒴 : Finset (Fin w)} {sk w' : ℕ} (hw' : 2 ≤ w') (hsk_hi : sk + w' + 40 ≤ w)
    (hclean : ∀ d : ℕ, d < w' + 40 → ∀ hlt : sk + d < w, (⟨sk + d, hlt⟩ : Fin w) ∉ 𝒴)
    {stripVerts : Set ℕ}
    (hpO_out_strip : ∀ col : Fin w, col ∉ 𝒴 →
      (col.1 < sk + 20 ∨ sk + 20 + w' - 1 < col.1) → ∀ v ∈ (D.pO col).verts, v ∉ stripVerts)
    (hOpenR_out_strip : ∀ m : Fin 15, ∀ v,
      (∃ (t : ℕ) (ht : t < ((D.ringCyc ⟨m.1 + 1, by omega⟩).verts.rotate (D.rot ⟨m.1 + 1, by omega⟩)).length),
        ((D.ringCyc ⟨m.1 + 1, by omega⟩).verts.rotate (D.rot ⟨m.1 + 1, by omega⟩))[t]'ht = v ∧
        D.cHi ⟨m.1 + 1, by omega⟩ ⟨sk + 20 + w' + 1, by omega⟩ < t ∧
        t < D.cLo ⟨m.1 + 1, by omega⟩ ⟨2 * w - 1 - (sk + 20 + w' + 1), by omega⟩) →
      v ∉ stripVerts)
    (m : Fin 15) :
    let colL0 : Fin w := ⟨sk + 17, by omega⟩
    let colR0 : Fin w := ⟨sk + 20 + w' + 1, by omega⟩
    let radCol : Fin 5 → Fin w := fun i => match i.1 with
      | 0 => colL0 | 1 => ⟨sk + 18, by omega⟩ | 2 => ⟨sk + 19, by omega⟩
      | 3 => ⟨sk + 20 + w', by omega⟩ | _ => colR0
    let ringOf (m : Fin 15) : Fin s := ⟨m.1 + 1, by omega⟩
    let r := ringOf m
    let col : Fin w := ⟨sk + 20 + w' + 2 + m.1, by omega⟩
    let CIr := T.closedInnerSubgraph arcChoice (T.fullTrace hR (hN.grounded r) (hN.avoids_center r)) (C r)
    let OpenArcR (m' : Fin 15) : Set ℕ :=
      let r' := ringOf m'
      let ov' := (D.ringCyc r').verts.rotate (D.rot r')
      {v | ∃ (t : ℕ) (ht : t < ov'.length), ov'[t]'ht = v ∧
        D.cHi r' ⟨colR0.1, by omega⟩ < t ∧ t < D.cLo r' ⟨2 * w - 1 - colR0.1, by omega⟩}
    let uRm : ℕ := ((D.ringCyc r).verts.rotate (D.rot r))[D.cHi r ⟨colR0.1, by omega⟩]'(by
      rw [List.length_rotate]; exact (D.hc_bounds r ⟨colR0.1, by omega⟩).2)
    let vRm : ℕ := ((D.ringCyc r).verts.rotate (D.rot r))[D.cLo r ⟨2 * w - 1 - colR0.1, by omega⟩]'(by
      rw [List.length_rotate]; have := D.hc_bounds r ⟨2 * w - 1 - colR0.1, by omega⟩; omega)
    ∃ Det : List ℕ, IsSimplePath S.graph.adj Det ∧ Det.head? = some uRm ∧ Det.getLast? = some vRm ∧
      (∀ v ∈ Det, v ∈ CIr.verts ∧ v < S.graph.n) ∧
      (∀ v ∈ Det, v ∈ (D.pO col).verts ∨
        ∃ (t : ℕ) (ht : t < ((D.ringCyc r).verts.rotate (D.rot r)).length),
          ((D.ringCyc r).verts.rotate (D.rot r))[t]'ht = v ∧
          ((D.cHi r ⟨colR0.1, by omega⟩ ≤ t ∧ t ≤ D.cHi r ⟨col.1, by omega⟩) ∨
           (D.cLo r ⟨2 * w - 1 - col.1, by omega⟩ ≤ t ∧ t ≤ D.cLo r ⟨2 * w - 1 - colR0.1, by omega⟩))) ∧
      (∀ v ∈ pathInner Det, v ∉ stripVerts ∧
        (∀ i : Fin 5, v ∉ (D.pO (radCol i)).verts) ∧
        (∀ m' : Fin 15, v ∈ (C (ringOf m')).verts → v ∈ OpenArcR m')) := by
  intro colL0 colR0 radCol ringOf r col CIr OpenArcR uRm vRm
  let ov := (D.ringCyc r).verts.rotate (D.rot r)
  have hord := D.hxy_ord col r
  have hlen_ov : ov.length = (D.ringCyc r).verts.length := by simp [ov]
  obtain ⟨t1, ht1_lo, ht1_hi, ht1_lt, ht1_eq⟩ :=
    (D.hc_mem_X r col _).mp ⟨D.xHi col r, hord.1, le_rfl, by omega, rfl⟩
  obtain ⟨t2, ht2_lo, ht2_hi, ht2_lt, ht2_eq⟩ :=
    (D.hc_mem_Y r col _).mp ⟨D.yLo col r, le_rfl, hord.2.2.2.1, by omega, rfl⟩
  have h1 := orth_c_lt D r (i := colR0.1) (j := col.1) (by dsimp only [col, colR0]; omega) (by omega)
  have h2 := orth_c_lt D r (i := col.1) (j := 2 * w - 1 - col.1) (by have := col.2; omega) (by omega)
  have h3 := orth_c_lt D r (i := 2 * w - 1 - col.1) (j := 2 * w - 1 - colR0.1) (by dsimp only [col, colR0]; omega) (by omega)
  have hb_col := D.hc_bounds r ⟨col.1, by omega⟩
  have hb_colY := D.hc_bounds r ⟨2 * w - 1 - col.1, by omega⟩
  have hbR := D.hc_bounds r ⟨2 * w - 1 - colR0.1, by omega⟩
  have hcR_lt_t1 : D.cHi r ⟨colR0.1, by omega⟩ < t1 := by omega
  have ht1_lt_t2 : t1 < t2 := by omega
  have ht2_lt_cR : t2 < D.cLo r ⟨2 * w - 1 - colR0.1, by omega⟩ := by omega
  obtain ⟨hA1p, hA1h, hA1t, hA1m⟩ := cycle_arc_simplePath (D.hringCyc_isCycle r) (orth_ring_len2 D r) (D.rot r)
    (D.cHi r ⟨colR0.1, by omega⟩) t1 (by omega) (by rw [← hlen_ov]; exact ht1_lt)
  obtain ⟨hA2p, hA2h, hA2t, hA2m⟩ := cycle_arc_simplePath (D.hringCyc_isCycle r) (orth_ring_len2 D r) (D.rot r)
    t2 (D.cLo r ⟨2 * w - 1 - colR0.1, by omega⟩) (by omega) (by omega)
  obtain ⟨Det, hDp, hDh, hDt, hCI, hloc, hinner⟩ := splice_orth_detour_core D r col
    (lo1 := D.cHi r ⟨colR0.1, by omega⟩) (hi1 := t1)
    (lo2 := t2) (hi2 := D.cLo r ⟨2 * w - 1 - colR0.1, by omega⟩)
    (u := uRm) (v := vRm) (by omega)
    ⟨t1, ht1_lt, by omega, le_rfl, ht1_eq⟩ ⟨t2, ht2_lt, le_rfl, by omega, ht2_eq⟩
    hA1p hA1h (hA1t.trans (congrArg some ht1_eq))
    (fun x => (hA1m x).trans ⟨fun ⟨t, a, b, c, d⟩ => ⟨t, c, a, b, d⟩, fun ⟨t, c, a, b, d⟩ => ⟨t, a, b, c, d⟩⟩)
    hA2p (hA2h.trans (congrArg some ht2_eq)) hA2t
    (fun x => (hA2m x).trans ⟨fun ⟨t, a, b, c, d⟩ => ⟨t, c, a, b, d⟩, fun ⟨t, c, a, b, d⟩ => ⟨t, a, b, c, d⟩⟩)
  refine ⟨Det, hDp, hDh, hDt, hCI, ?_, ?_⟩
  · intro v hv
    rcases hloc v hv with hP | ⟨t, ht, rfl, ⟨a, b⟩ | ⟨a, b⟩⟩
    · exact Or.inl hP
    · exact Or.inr ⟨t, ht, rfl, Or.inl ⟨a, by omega⟩⟩
    · exact Or.inr ⟨t, ht, rfl, Or.inr ⟨by omega, b⟩⟩
  · intro v hv
    have hv_case : v ∈ (D.pO col).verts ∨ v ∈ OpenArcR m := by
      rcases hinner v hv with hP | ⟨t, ht, rfl, ⟨a, b, hne⟩ | ⟨a, b, hne⟩⟩
      · exact Or.inl hP
      · exact Or.inr ⟨t, ht, rfl, lt_of_le_of_ne a fun heq => hne (by congr 1; exact heq.symm),
          lt_of_le_of_lt b (lt_trans ht1_lt_t2 ht2_lt_cR)⟩
      · exact Or.inr ⟨t, ht, rfl, lt_of_lt_of_le (lt_trans hcR_lt_t1 ht1_lt_t2) a,
          lt_of_le_of_ne b fun heq => hne (by congr 1)⟩
    have hrad_b : ∀ i : Fin 5, colL0.1 ≤ (radCol i).1 ∧ (radCol i).1 ≤ colR0.1 := by
      intro i; fin_cases i <;> simp [radCol, colL0, colR0] <;> omega
    refine ⟨?_, ?_, ?_⟩
    · rcases hv_case with hP | hO
      · have hcol_c : col ∉ 𝒴 := by
          have heq : col = ⟨sk + (20 + w' + 2 + m.1), by omega⟩ := Fin.ext (by dsimp only [col]; omega)
          rw [heq]; exact hclean (20 + w' + 2 + m.1) (by omega) (by omega)
        exact hpO_out_strip col hcol_c (Or.inr (by dsimp only [col]; omega)) v hP
      · exact hOpenR_out_strip m v hO
    · intro i hvR
      rcases hv_case with hP | ⟨t, ht, rfl, ht1', ht2'⟩
      · have hne : col ≠ radCol i := fun h => by have hval := congrArg Fin.val h; have hb := hrad_b i; dsimp only [col, colR0] at hval hb; omega
        exact Set.disjoint_left.mp (D.hpO_disj col (radCol i) hne) hP hvR
      · have hb := hrad_b i
        have hhi := (orth_c_le D r hb.2 (by omega)).2
        have hlo := (orth_c_le D r (i := 2 * w - 1 - colR0.1) (j := 2 * w - 1 - (radCol i).1) (by omega) (by omega)).1
        exact disj_ivl_in (orth_ring_col_idx_eq D r (radCol i) ht hvR) ⟨ht1', ht2'⟩ hhi hlo
    · intro m' hvC'
      rcases hv_case with hP | hO
      · obtain ⟨t', ht', heq, ⟨a, b⟩ | ⟨a, b⟩⟩ := orth_ring_col_idx D (ringOf m') col hP hvC'
        · have := orth_c_lt D (ringOf m') (i := colR0.1) (j := col.1) (by dsimp only [col, colR0]; omega) (by omega)
          have := orth_c_lt D (ringOf m') (i := col.1) (j := 2 * w - 1 - colR0.1) (by have := col.2; omega) (by omega)
          exact ⟨t', ht', heq, by omega, by omega⟩
        · have := orth_c_lt D (ringOf m') (i := colR0.1) (j := 2 * w - 1 - col.1) (by have := col.2; omega) (by omega)
          have := orth_c_lt D (ringOf m') (i := 2 * w - 1 - col.1) (j := 2 * w - 1 - colR0.1) (by dsimp only [col, colR0]; omega) (by omega)
          exact ⟨t', ht', heq, by omega, by omega⟩
      · have hm'_eq : m' = m := by
          by_contra hne
          rcases hO with ⟨t, ht, rfl, _⟩
          have hvC : ov[t]'ht ∈ (C r).verts := (D.hringCyc_verts r _).mp (List.mem_rotate.mp (List.getElem_mem ht))
          exact Set.disjoint_left.mp (hN.disjoint r (ringOf m') (fun h => hne (Fin.ext (by have := congrArg Fin.val h; dsimp only [r, ringOf] at this; omega)))) hvC hvC'
        exact hm'_eq ▸ hO

private lemma nonFlat_detours_disjoint {S : Society} {R : Rendition} {T : TracedMap S R}
    {hR : R.IsRendition S} {arcChoice : Fin R.cells.length → Bool}
    {s : ℕ} {hs : 0 < s} (hs17 : 17 ≤ s) {C : Fin s → Cycle} {hN : T.IsNest hR C}
    {P : Transaction} {X Y : List ℕ} {w : ℕ}
    (D : OrthTransData T hR arcChoice hs hN P X Y w)
    {sk w' : ℕ} (hsk_hi : sk + w' + 40 ≤ w)
    (hCI_disj_C : ∀ {r₁ r₂ : Fin s}, r₁ < r₂ →
      ∀ v ∈ (T.closedInnerSubgraph arcChoice (T.fullTrace hR (hN.grounded r₁) (hN.avoids_center r₁)) (C r₁)).verts,
      v ∉ (C r₂).verts)
    {DetL DetR : Fin 15 → List ℕ}
    (hL_CI : ∀ m : Fin 15, ∀ v ∈ DetL m,
      v ∈ (T.closedInnerSubgraph arcChoice
        (T.fullTrace hR (hN.grounded ⟨m.1 + 1, by omega⟩) (hN.avoids_center ⟨m.1 + 1, by omega⟩))
        (C ⟨m.1 + 1, by omega⟩)).verts)
    (hR_CI : ∀ m : Fin 15, ∀ v ∈ DetR m,
      v ∈ (T.closedInnerSubgraph arcChoice
        (T.fullTrace hR (hN.grounded ⟨m.1 + 1, by omega⟩) (hN.avoids_center ⟨m.1 + 1, by omega⟩))
        (C ⟨m.1 + 1, by omega⟩)).verts)
    (hL_loc : ∀ m : Fin 15, ∀ v ∈ DetL m, v ∈ (D.pO ⟨sk + 16 - m.1, by omega⟩).verts ∨
      ∃ (t : ℕ) (ht : t < ((D.ringCyc ⟨m.1 + 1, by omega⟩).verts.rotate (D.rot ⟨m.1 + 1, by omega⟩)).length),
        ((D.ringCyc ⟨m.1 + 1, by omega⟩).verts.rotate (D.rot ⟨m.1 + 1, by omega⟩))[t]'ht = v ∧
        ((D.cLo ⟨m.1 + 1, by omega⟩ ⟨sk + 16 - m.1, by omega⟩ ≤ t ∧ t ≤ D.cLo ⟨m.1 + 1, by omega⟩ ⟨sk + 17, by omega⟩) ∨
         (D.cHi ⟨m.1 + 1, by omega⟩ ⟨2 * w - 1 - (sk + 17), by omega⟩ ≤ t ∧ t ≤ D.cHi ⟨m.1 + 1, by omega⟩ ⟨2 * w - 1 - (sk + 16 - m.1), by omega⟩)))
    (hR_loc : ∀ m : Fin 15, ∀ v ∈ DetR m, v ∈ (D.pO ⟨sk + 20 + w' + 2 + m.1, by omega⟩).verts ∨
      ∃ (t : ℕ) (ht : t < ((D.ringCyc ⟨m.1 + 1, by omega⟩).verts.rotate (D.rot ⟨m.1 + 1, by omega⟩)).length),
        ((D.ringCyc ⟨m.1 + 1, by omega⟩).verts.rotate (D.rot ⟨m.1 + 1, by omega⟩))[t]'ht = v ∧
        ((D.cHi ⟨m.1 + 1, by omega⟩ ⟨sk + 20 + w' + 1, by omega⟩ ≤ t ∧ t ≤ D.cHi ⟨m.1 + 1, by omega⟩ ⟨sk + 20 + w' + 2 + m.1, by omega⟩) ∨
         (D.cLo ⟨m.1 + 1, by omega⟩ ⟨2 * w - 1 - (sk + 20 + w' + 2 + m.1), by omega⟩ ≤ t ∧ t ≤ D.cLo ⟨m.1 + 1, by omega⟩ ⟨2 * w - 1 - (sk + 20 + w' + 1), by omega⟩))) :
    (∀ m₁ m₂ : Fin 15, m₁ ≠ m₂ → ∀ v ∈ DetL m₁, v ∉ DetL m₂) ∧
    (∀ m₁ m₂ : Fin 15, m₁ ≠ m₂ → ∀ v ∈ DetR m₁, v ∉ DetR m₂) ∧
    (∀ m₁ m₂ : Fin 15, ∀ v ∈ DetL m₁, v ∉ DetR m₂) := by
  let colL0 : Fin w := ⟨sk + 17, by omega⟩
  let colR0 : Fin w := ⟨sk + 20 + w' + 1, by omega⟩
  let ringOf (m : Fin 15) : Fin s := ⟨m.1 + 1, by omega⟩
  let colL (m : Fin 15) : Fin w := ⟨sk + 16 - m.1, by omega⟩
  let colR (m : Fin 15) : Fin w := ⟨sk + 20 + w' + 2 + m.1, by omega⟩
  have hLL_lt : ∀ a b : Fin 15, a.1 < b.1 → ∀ v ∈ DetL a, v ∉ DetL b := by
    intro a b hab v hva hvb
    rcases hL_loc b v hvb with hvPb | ⟨t, ht, rfl, _⟩
    · rcases hL_loc a v hva with hvPa | ⟨t, ht, rfl, htr⟩
      · exact Set.disjoint_left.mp (D.hpO_disj (colL a) (colL b) (fun h => by have := congrArg Fin.val h; dsimp only [colL] at this; omega)) hvPa hvPb
      · have h1 := orth_c_lt D (ringOf a) (i := (colL b).1) (j := (colL a).1) (by dsimp only [colL]; omega) (by omega)
        have h2 := lt_of_lt_of_le (orth_c_lt D (ringOf a) (i := (colL b).1) (j := 2 * w - 1 - colL0.1) (by dsimp only [colL, colL0]; omega) (by omega))
          (D.hc_bounds (ringOf a) ⟨2 * w - 1 - colL0.1, by omega⟩).1
        have h3 := lt_of_le_of_lt (D.hc_bounds (ringOf a) ⟨colL0.1, by omega⟩).1
          (orth_c_lt D (ringOf a) (i := colL0.1) (j := 2 * w - 1 - (colL b).1) (by dsimp only [colL, colL0]; omega) (by omega))
        have h4 := orth_c_lt D (ringOf a) (i := 2 * w - 1 - (colL a).1) (j := 2 * w - 1 - (colL b).1) (by dsimp only [colL]; omega) (by omega)
        exact disj_ivl_2x2 (orth_ring_col_idx_eq D (ringOf a) (colL b) ht hvPb) htr
          (Or.inl h1) (Or.inl h2) (Or.inr h3) (Or.inr h4)
    · exact hCI_disj_C (show ringOf a < ringOf b from Fin.mk_lt_mk.mpr (by omega)) _ (hL_CI a _ hva)
        ((D.hringCyc_verts _ _).mp (List.mem_rotate.mp (List.getElem_mem ht)))
  have hRR_lt : ∀ a b : Fin 15, a.1 < b.1 → ∀ v ∈ DetR a, v ∉ DetR b := by
    intro a b hab v hva hvb
    rcases hR_loc b v hvb with hvPb | ⟨t, ht, rfl, _⟩
    · rcases hR_loc a v hva with hvPa | ⟨t, ht, rfl, htr⟩
      · exact Set.disjoint_left.mp (D.hpO_disj (colR a) (colR b) (fun h => by have := congrArg Fin.val h; dsimp only [colR] at this; omega)) hvPa hvPb
      · have h1 := orth_c_lt D (ringOf a) (i := (colR a).1) (j := (colR b).1) (by dsimp only [colR]; omega) (by omega)
        have h2 := orth_c_lt D (ringOf a) (i := (colR b).1) (j := 2 * w - 1 - (colR a).1) (by dsimp only [colR]; omega) (by omega)
        have h3 := orth_c_lt D (ringOf a) (i := (colR a).1) (j := 2 * w - 1 - (colR b).1) (by dsimp only [colR]; omega) (by omega)
        have h4 := orth_c_lt D (ringOf a) (i := 2 * w - 1 - (colR b).1) (j := 2 * w - 1 - (colR a).1) (by dsimp only [colR]; omega) (by omega)
        exact disj_ivl_2x2 (orth_ring_col_idx_eq D (ringOf a) (colR b) ht hvPb) htr
          (Or.inr h1) (Or.inl h2) (Or.inr h3) (Or.inl h4)
    · exact hCI_disj_C (show ringOf a < ringOf b from Fin.mk_lt_mk.mpr (by omega)) _ (hR_CI a _ hva)
        ((D.hringCyc_verts _ _).mp (List.mem_rotate.mp (List.getElem_mem ht)))
  refine ⟨fun m₁ m₂ hne v h1 h2 => (lt_or_gt_of_ne (Fin.val_ne_of_ne hne)).elim (fun h => hLL_lt _ _ h v h1 h2) (fun h => hLL_lt _ _ h v h2 h1),
    fun m₁ m₂ hne v h1 h2 => (lt_or_gt_of_ne (Fin.val_ne_of_ne hne)).elim (fun h => hRR_lt _ _ h v h1 h2) (fun h => hRR_lt _ _ h v h2 h1), ?_⟩
  intro m₁ m₂ v h1 h2
  rcases hL_loc m₁ v h1 with hvPL | ⟨t1, ht1, rfl, hr1⟩
  · rcases hR_loc m₂ v h2 with hvPR | ⟨t2, ht2, rfl, hr2⟩
    · exact Set.disjoint_left.mp (D.hpO_disj (colL m₁) (colR m₂) (fun h => by have := congrArg Fin.val h; dsimp only [colL, colR] at this; omega)) hvPL hvPR
    · have h1' := lt_of_lt_of_le (orth_c_lt D (ringOf m₂) (i := (colL m₁).1) (j := colR0.1) (by dsimp only [colL, colR0]; omega) (by omega))
        (D.hc_bounds (ringOf m₂) ⟨colR0.1, by omega⟩).1
      have h2' := orth_c_lt D (ringOf m₂) (i := (colL m₁).1) (j := 2 * w - 1 - (colR m₂).1) (by dsimp only [colL, colR]; omega) (by omega)
      have h3' := orth_c_lt D (ringOf m₂) (i := (colR m₂).1) (j := 2 * w - 1 - (colL m₁).1) (by dsimp only [colL, colR]; omega) (by omega)
      have h4' := lt_of_le_of_lt (D.hc_bounds (ringOf m₂) ⟨2 * w - 1 - colR0.1, by omega⟩).1
        (orth_c_lt D (ringOf m₂) (i := 2 * w - 1 - colR0.1) (j := 2 * w - 1 - (colL m₁).1) (by dsimp only [colL, colR0]; omega) (by omega))
      exact disj_ivl_2x2 (orth_ring_col_idx_eq D (ringOf m₂) (colL m₁) ht2 hvPL) hr2
        (Or.inl h1') (Or.inl h2') (Or.inr h3') (Or.inr h4')
  · rcases hR_loc m₂ _ h2 with hvPR | ⟨t2, ht2, heq2, hr2⟩
    · have h1' := lt_of_le_of_lt (D.hc_bounds (ringOf m₁) ⟨colL0.1, by omega⟩).1
        (orth_c_lt D (ringOf m₁) (i := colL0.1) (j := (colR m₂).1) (by dsimp only [colL0, colR]; omega) (by omega))
      have h2' := lt_of_lt_of_le (orth_c_lt D (ringOf m₁) (i := (colR m₂).1) (j := 2 * w - 1 - colL0.1) (by dsimp only [colL0, colR]; omega) (by omega))
        (D.hc_bounds (ringOf m₁) ⟨2 * w - 1 - colL0.1, by omega⟩).1
      have h3' := lt_of_le_of_lt (D.hc_bounds (ringOf m₁) ⟨colL0.1, by omega⟩).1
        (orth_c_lt D (ringOf m₁) (i := colL0.1) (j := 2 * w - 1 - (colR m₂).1) (by dsimp only [colL0, colR]; omega) (by omega))
      have h4' := lt_of_lt_of_le (orth_c_lt D (ringOf m₁) (i := 2 * w - 1 - (colR m₂).1) (j := 2 * w - 1 - colL0.1) (by dsimp only [colL0, colR]; omega) (by omega))
        (D.hc_bounds (ringOf m₁) ⟨2 * w - 1 - colL0.1, by omega⟩).1
      exact disj_ivl_2x2 (orth_ring_col_idx_eq D (ringOf m₁) (colR m₂) ht1 hvPR) hr1
        (Or.inr h1') (Or.inl h2') (Or.inr h3') (Or.inl h4')
    · have hm_eq : m₁ = m₂ := by
        by_contra hne
        have hc1 := (D.hringCyc_verts (ringOf m₁) _).mp (List.mem_rotate.mp (List.getElem_mem ht1))
        have hc2 := heq2 ▸ (D.hringCyc_verts (ringOf m₂) _).mp (List.mem_rotate.mp (List.getElem_mem ht2))
        exact Set.disjoint_left.mp (hN.disjoint (ringOf m₁) (ringOf m₂) (fun h => hne (Fin.ext (by have := congrArg Fin.val h; dsimp only [ringOf] at this; omega)))) hc1 hc2
      subst hm_eq
      have hnd : ((D.ringCyc (ringOf m₁)).verts.rotate (D.rot (ringOf m₁))).Nodup :=
        List.nodup_rotate.mpr (D.hringCyc_isCycle (ringOf m₁)).2.2.1
      have hteq : t2 = t1 := (hnd.getElem_inj_iff).mp heq2
      have h1' := lt_of_le_of_lt (D.hc_bounds (ringOf m₁) ⟨colL0.1, by omega⟩).1
        (lt_of_lt_of_le (orth_c_lt D (ringOf m₁) (i := colL0.1) (j := colR0.1) (by dsimp only [colL0, colR0]; omega) (by omega))
          (D.hc_bounds (ringOf m₁) ⟨colR0.1, by omega⟩).1)
      have h2' := lt_of_le_of_lt (D.hc_bounds (ringOf m₁) ⟨colL0.1, by omega⟩).1
        (orth_c_lt D (ringOf m₁) (i := colL0.1) (j := 2 * w - 1 - (colR m₁).1) (by dsimp only [colL0, colR]; omega) (by omega))
      have h3' := lt_of_lt_of_le (orth_c_lt D (ringOf m₁) (i := (colR m₁).1) (j := 2 * w - 1 - colL0.1) (by dsimp only [colL0, colR]; omega) (by omega))
        (D.hc_bounds (ringOf m₁) ⟨2 * w - 1 - colL0.1, by omega⟩).1
      have h4' := lt_of_le_of_lt (D.hc_bounds (ringOf m₁) ⟨2 * w - 1 - colR0.1, by omega⟩).1
        (lt_of_lt_of_le (orth_c_lt D (ringOf m₁) (i := 2 * w - 1 - colR0.1) (j := 2 * w - 1 - colL0.1) (by dsimp only [colL0, colR0]; omega) (by omega))
          (D.hc_bounds (ringOf m₁) ⟨2 * w - 1 - colL0.1, by omega⟩).1)
      exact disj_ivl_2x2 hr1 (hteq ▸ hr2) (Or.inl h1') (Or.inl h2') (Or.inr h3') (Or.inr h4')

open scoped Classical in
public lemma nonFlat_detour_package {S : Society} {R : Rendition} {T : TracedMap S R}
    (hS : S.IsValid) {hR : R.IsRendition S} (hCyl : R.IsCylindrical)
    {arcChoice : Fin R.cells.length → Bool}
    {s : ℕ} {hs : 0 < s} (hs17 : 17 ≤ s) {C : Fin s → Cycle} {hN : T.IsNest hR C}
    {P : Transaction} {X Y : List ℕ} {w : ℕ}
    (hP : IsPlanarWithSegments S P X Y)
    (D : OrthTransData T hR arcChoice hs hN P X Y w)
    {Z : Finset ℕ} {𝒴 : Finset (Fin w)}
    (hZ_CI0 : ∀ z ∈ Z, z ∈ (T.closedInnerSubgraph arcChoice
      (T.fullTrace hR (hN.grounded ⟨0, hs⟩) (hN.avoids_center ⟨0, hs⟩)) (C ⟨0, hs⟩)).verts)
    (hpO_noZ : ∀ i : Fin w, i ∉ 𝒴 → ∀ v ∈ (D.pO i).verts, v ∉ Z)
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
    (hIso : IsIsolatedTransaction (deleteVertsSociety S Z) Q
      (D.subBankX ⟨sk + 20, by omega⟩ ⟨sk + 20 + w' - 1, by omega⟩)
      (D.subBankY ⟨sk + 20, by omega⟩ ⟨sk + 20 + w' - 1, by omega⟩)) :
    let r15 : Fin s := ⟨15, by omega⟩
    let CI15 := T.closedInnerSubgraph arcChoice (T.fullTrace hR (hN.grounded r15) (hN.avoids_center r15)) (C r15)
    let colL0 : Fin w := ⟨sk + 17, by omega⟩
    let colR0 : Fin w := ⟨sk + 20 + w' + 1, by omega⟩
    let SZ := deleteVertsSociety S Z
    let XQ := D.subBankX ⟨sk + 20, by omega⟩ ⟨sk + 20 + w' - 1, by omega⟩
    let YQ := D.subBankY ⟨sk + 20, by omega⟩ ⟨sk + 20 + w' - 1, by omega⟩
    let radCol : Fin 5 → Fin w := fun i => match i.1 with
      | 0 => colL0 | 1 => ⟨sk + 18, by omega⟩ | 2 => ⟨sk + 19, by omega⟩
      | 3 => ⟨sk + 20 + w', by omega⟩ | _ => colR0
    let keep : Fin S.graph.m → Bool := fun j =>
      decide (
        (∃ idx : Fin SZ.graph.m, idx.1 ∈ (stripSubgraph SZ Q XQ YQ).edges ∧ S.graph.edge j = SZ.graph.edge idx) ∨
        (∃ m : Fin 16, j.1 ∈ (C ⟨m.1 + 1, by omega⟩).edges) ∨
        (∃ i : Fin 5, j.1 ∈ (truncX1 hs17 D (radCol i)).edges ∨ j.1 ∈ (truncY1 hs17 D (radCol i)).edges))
    let ringOf (m : Fin 15) : Fin s := ⟨m.1 + 1, by omega⟩
    let colL (m : Fin 15) : Fin w := ⟨sk + 16 - m.1, by omega⟩
    let colR (m : Fin 15) : Fin w := ⟨sk + 20 + w' + 2 + m.1, by omega⟩
    let OpenArcL (m : Fin 15) : Set ℕ :=
      let r := ringOf m
      let ov := (D.ringCyc r).verts.rotate (D.rot r)
      {v | ∃ (t : ℕ) (ht : t < ov.length), ov[t]'ht = v ∧
        (t < D.cLo r ⟨colL0.1, by omega⟩ ∨ D.cHi r ⟨2 * w - 1 - colL0.1, by omega⟩ < t)}
    let OpenArcR (m : Fin 15) : Set ℕ :=
      let r := ringOf m
      let ov := (D.ringCyc r).verts.rotate (D.rot r)
      {v | ∃ (t : ℕ) (ht : t < ov.length), ov[t]'ht = v ∧
        D.cHi r ⟨colR0.1, by omega⟩ < t ∧ t < D.cLo r ⟨2 * w - 1 - colR0.1, by omega⟩}
    let uL (m : Fin 15) : ℕ :=
      let r := ringOf m
      ((D.ringCyc r).verts.rotate (D.rot r))[D.cLo r ⟨colL0.1, by omega⟩]'(by
        rw [List.length_rotate]; have := D.hc_bounds r ⟨colL0.1, by omega⟩; omega)
    let vL (m : Fin 15) : ℕ :=
      let r := ringOf m
      ((D.ringCyc r).verts.rotate (D.rot r))[D.cHi r ⟨2 * w - 1 - colL0.1, by omega⟩]'(by
        rw [List.length_rotate]; exact (D.hc_bounds r ⟨2 * w - 1 - colL0.1, by omega⟩).2)
    let uR (m : Fin 15) : ℕ :=
      let r := ringOf m
      ((D.ringCyc r).verts.rotate (D.rot r))[D.cHi r ⟨colR0.1, by omega⟩]'(by
        rw [List.length_rotate]; exact (D.hc_bounds r ⟨colR0.1, by omega⟩).2)
    let vR (m : Fin 15) : ℕ :=
      let r := ringOf m
      ((D.ringCyc r).verts.rotate (D.rot r))[D.cLo r ⟨2 * w - 1 - colR0.1, by omega⟩]'(by
        rw [List.length_rotate]; have := D.hc_bounds r ⟨2 * w - 1 - colR0.1, by omega⟩; omega)
    (∀ (m : Fin 15) (e : Fin S.graph.m), keep e = true →
      ∀ x y, Joins (S.graph.edge e) x y → x ∈ OpenArcL m → y ∉ OpenArcL m → y = uL m ∨ y = vL m) ∧
    (∀ (m : Fin 15) (e : Fin S.graph.m), keep e = true →
      ∀ x y, Joins (S.graph.edge e) x y → x ∈ OpenArcR m → y ∉ OpenArcR m → y = uR m ∨ y = vR m) ∧
    (∀ (r : Fin s), r.1 ≤ 15 →
      (T.closedInnerSubgraph arcChoice (T.fullTrace hR (hN.grounded r) (hN.avoids_center r)) (C r)).verts ⊆ CI15.verts) ∧
    (∀ {r₁ r₂ : Fin s}, r₁ < r₂ →
      ∀ v ∈ (T.closedInnerSubgraph arcChoice (T.fullTrace hR (hN.grounded r₁) (hN.avoids_center r₁)) (C r₁)).verts,
      v ∉ (C r₂).verts) ∧
    ∃ (DetL DetR : Fin 15 → List ℕ),
      (∀ m : Fin 15,
        let r := ringOf m
        let col := colL m
        let CIr := T.closedInnerSubgraph arcChoice (T.fullTrace hR (hN.grounded r) (hN.avoids_center r)) (C r)
        IsSimplePath S.graph.adj (DetL m) ∧ (DetL m).head? = some (uL m) ∧ (DetL m).getLast? = some (vL m) ∧
        (∀ v ∈ DetL m, v ∈ CIr.verts ∧ v < S.graph.n) ∧
        (∀ v ∈ DetL m, v ∈ (D.pO col).verts ∨
          ∃ (t : ℕ) (ht : t < ((D.ringCyc r).verts.rotate (D.rot r)).length),
            ((D.ringCyc r).verts.rotate (D.rot r))[t]'ht = v ∧
            ((D.cLo r ⟨col.1, by omega⟩ ≤ t ∧ t ≤ D.cLo r ⟨colL0.1, by omega⟩) ∨
             (D.cHi r ⟨2 * w - 1 - colL0.1, by omega⟩ ≤ t ∧ t ≤ D.cHi r ⟨2 * w - 1 - col.1, by omega⟩))) ∧
        (∀ v ∈ pathInner (DetL m), v ∉ (stripSubgraph SZ Q XQ YQ).verts ∧
          (∀ i : Fin 5, v ∉ (D.pO (radCol i)).verts) ∧
          (∀ m' : Fin 15, v ∈ (C (ringOf m')).verts → v ∈ OpenArcL m'))) ∧
      (∀ m : Fin 15,
        let r := ringOf m
        let col := colR m
        let CIr := T.closedInnerSubgraph arcChoice (T.fullTrace hR (hN.grounded r) (hN.avoids_center r)) (C r)
        IsSimplePath S.graph.adj (DetR m) ∧ (DetR m).head? = some (uR m) ∧ (DetR m).getLast? = some (vR m) ∧
        (∀ v ∈ DetR m, v ∈ CIr.verts ∧ v < S.graph.n) ∧
        (∀ v ∈ DetR m, v ∈ (D.pO col).verts ∨
          ∃ (t : ℕ) (ht : t < ((D.ringCyc r).verts.rotate (D.rot r)).length),
            ((D.ringCyc r).verts.rotate (D.rot r))[t]'ht = v ∧
            ((D.cHi r ⟨colR0.1, by omega⟩ ≤ t ∧ t ≤ D.cHi r ⟨col.1, by omega⟩) ∨
             (D.cLo r ⟨2 * w - 1 - col.1, by omega⟩ ≤ t ∧ t ≤ D.cLo r ⟨2 * w - 1 - colR0.1, by omega⟩))) ∧
        (∀ v ∈ pathInner (DetR m), v ∉ (stripSubgraph SZ Q XQ YQ).verts ∧
          (∀ i : Fin 5, v ∉ (D.pO (radCol i)).verts) ∧
          (∀ m' : Fin 15, v ∈ (C (ringOf m')).verts → v ∈ OpenArcR m'))) ∧
      (∀ m₁ m₂ : Fin 15, m₁ ≠ m₂ → ∀ v ∈ DetL m₁, v ∉ DetL m₂) ∧
      (∀ m₁ m₂ : Fin 15, m₁ ≠ m₂ → ∀ v ∈ DetR m₁, v ∉ DetR m₂) ∧
      (∀ m₁ m₂ : Fin 15, ∀ v ∈ DetL m₁, v ∉ DetR m₂) := by
  classical
  intro r15 CI15 colL0 colR0 SZ XQ YQ radCol keep ringOf colL colR OpenArcL OpenArcR uL vL uR vR
  obtain ⟨hpO_out_strip, hOpenL_out_strip, hOpenR_out_strip, hkeep_edge_OpenL, hkeep_edge_OpenR⟩ :=
    nonFlat_openArc_props hS hCyl hs17 hP D hZ_CI0 hpO_noZ hw' hsk_hi hclean hQ_len hQ_props hQ_planar hIso
  obtain ⟨hCI_sub_CI15, hCI_disj_C⟩ := detour_CI_facts (hN := hN) (hs := hs) hCyl hs17 (arcChoice := arcChoice)
  have hbuild_DetourL := build_nonFlat_detourL hs17 D hsk_hi hclean hpO_out_strip hOpenL_out_strip
  have hbuild_DetourR := build_nonFlat_detourR hs17 D hw' hsk_hi hclean hpO_out_strip hOpenR_out_strip
  let DetL : Fin 15 → List ℕ := fun m => (hbuild_DetourL m).choose
  let DetR : Fin 15 → List ℕ := fun m => (hbuild_DetourR m).choose
  obtain ⟨hLL, hRR, hLR⟩ := nonFlat_detours_disjoint hs17 D hsk_hi hCI_disj_C
    (fun m v hv => ((hbuild_DetourL m).choose_spec.2.2.2.1 v hv).1)
    (fun m v hv => ((hbuild_DetourR m).choose_spec.2.2.2.1 v hv).1)
    (fun m => (hbuild_DetourL m).choose_spec.2.2.2.2.1)
    (fun m => (hbuild_DetourR m).choose_spec.2.2.2.2.1)
  exact ⟨hkeep_edge_OpenL, hkeep_edge_OpenR, hCI_sub_CI15, hCI_disj_C, DetL, DetR,
    fun m => (hbuild_DetourL m).choose_spec, fun m => (hbuild_DetourR m).choose_spec,
    hLL, hRR, hLR⟩


end Wall

end MinorDecomp
