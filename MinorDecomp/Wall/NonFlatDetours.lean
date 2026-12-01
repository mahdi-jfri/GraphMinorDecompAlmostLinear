module

public import MinorDecomp.Wall.JumpElim
public import MinorDecomp.Wall.BlockSubtrans
public import MinorDecomp.Wall.NonFlatRawCross
import MinorDecomp.Wall.NonFlatOpenArcs
import Mathlib.Data.List.GetD
import Mathlib.Data.List.OfFn

namespace MinorDecomp

namespace Wall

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
  let r0 : Fin s := ⟨0, hs⟩
  let r1 : Fin s := ⟨1, by omega⟩
  let CI0 := T.closedInnerSubgraph arcChoice (T.fullTrace hR (hN.grounded r0) (hN.avoids_center r0)) (C r0)
  let L : Fin w := ⟨sk + 20, by omega⟩
  let Rf : Fin w := ⟨sk + 20 + w' - 1, by omega⟩
  have hSZ_valid : SZ.IsValid := deleteVertsSociety_isValid hS Z
  have hL2 : ∀ r : Fin s, 2 ≤ (D.ringCyc r).verts.length := fun r => by
    have h0 := D.hc_bounds r ⟨0, by have := D.hw_pos; omega⟩
    have h1 := D.hc_bounds r ⟨1, by have := D.hw_pos; omega⟩
    have hs01 := D.hc_strict r (show (⟨0, by have := D.hw_pos; omega⟩ : Fin (2 * w)) < ⟨1, by have := D.hw_pos; omega⟩ from
      Fin.mk_lt_mk.mpr (by omega))
    omega
  have hradCol_bounds : ∀ i : Fin 5, colL0.1 ≤ (radCol i).1 ∧ (radCol i).1 ≤ colR0.1 := by
    intro i; fin_cases i <;> simp [radCol, colL0, colR0] <;> omega
  obtain ⟨hpO_out_strip, hOpenL_out_strip, hOpenR_out_strip, hkeep_edge_OpenL, hkeep_edge_OpenR⟩ :=
    nonFlat_openArc_props hS hCyl hs17 hP D hZ_CI0 hpO_noZ hw' hsk_hi hclean hQ_len hQ_props hQ_planar hIso
  -- Construct the 30 detours `DetourL m` (from `uL m` to `vL m`) and `DetourR m` (from `uR m` to `vR m`)!
  have hbuild_DetourL : ∀ m : Fin 15,
      let r := ringOf m
      let col := colL m
      let CIr := T.closedInnerSubgraph arcChoice (T.fullTrace hR (hN.grounded r) (hN.avoids_center r)) (C r)
      ∃ Det : List ℕ, IsSimplePath S.graph.adj Det ∧ Det.head? = some (uL m) ∧ Det.getLast? = some (vL m) ∧
        (∀ v ∈ Det, v ∈ CIr.verts ∧ v < S.graph.n) ∧
        (∀ v ∈ Det, v ∈ (D.pO col).verts ∨
          ∃ (t : ℕ) (ht : t < ((D.ringCyc r).verts.rotate (D.rot r)).length),
            ((D.ringCyc r).verts.rotate (D.rot r))[t]'ht = v ∧
            ((D.cLo r ⟨col.1, by omega⟩ ≤ t ∧ t ≤ D.cLo r ⟨colL0.1, by omega⟩) ∨
             (D.cHi r ⟨2 * w - 1 - colL0.1, by omega⟩ ≤ t ∧ t ≤ D.cHi r ⟨2 * w - 1 - col.1, by omega⟩))) ∧
        (∀ v ∈ pathInner Det, v ∉ (stripSubgraph SZ Q XQ YQ).verts ∧
          (∀ i : Fin 5, v ∉ (D.pO (radCol i)).verts) ∧
          (∀ m' : Fin 15, v ∈ (C (ringOf m')).verts → v ∈ OpenArcL m')) := by
    intro m r col CIr
    let ov := (D.ringCyc r).verts.rotate (D.rot r)
    have hnd : ov.Nodup := List.nodup_rotate.mpr (D.hringCyc_isCycle r).2.2.1
    have hord := D.hxy_ord col r
    have hcol_lt_L0 : col.1 < colL0.1 := by dsimp only [col, colL, colL0]; omega
    -- Locate `t1 ∈ [cLo r col, cHi r col]` for `(pO col)[xHi col r]` and `t2 ∈ [cLo r (2w-1-col), cHi r (2w-1-col)]` for `(pO col)[yLo col r]`.
    obtain ⟨t1, ht1_lo, ht1_hi, ht1_lt, ht1_eq⟩ :=
      (D.hc_mem_X r col _).mp ⟨D.xHi col r, hord.1, le_rfl, by omega, rfl⟩
    obtain ⟨t2, ht2_lo, ht2_hi, ht2_lt, ht2_eq⟩ :=
      (D.hc_mem_Y r col _).mp ⟨D.yLo col r, le_rfl, hord.2.2.2.1, by omega, rfl⟩
    have hlen_ov : ov.length = (D.ringCyc r).verts.length := by simp [ov]
    have ht1_lt_cL0 : t1 < D.cLo r ⟨colL0.1, by omega⟩ := by
      have := D.hc_strict r (show (⟨col.1, by omega⟩ : Fin (2 * w)) < ⟨colL0.1, by omega⟩ from Fin.mk_lt_mk.mpr hcol_lt_L0); omega
    have hcL0_lt_t2 : D.cHi r ⟨2 * w - 1 - colL0.1, by omega⟩ < t2 := by
      have := D.hc_strict r (show (⟨2 * w - 1 - colL0.1, by omega⟩ : Fin (2 * w)) < ⟨2 * w - 1 - col.1, by omega⟩ from Fin.mk_lt_mk.mpr (by omega)); omega
    obtain ⟨hA1p, hA1h, hA1t, hA1m⟩ := cycle_arc_simplePath (D.hringCyc_isCycle r) (hL2 r) (D.rot r)
      t1 (D.cLo r ⟨colL0.1, by omega⟩) (by omega) (by have := D.hc_bounds r ⟨colL0.1, by omega⟩; omega)
    obtain ⟨hA2p, hA2h, hA2t, hA2m⟩ := cycle_arc_simplePath (D.hringCyc_isCycle r) (hL2 r) (D.rot r)
      (D.cHi r ⟨2 * w - 1 - colL0.1, by omega⟩) t2 (by omega) (by rw [← hlen_ov]; exact ht2_lt)
    let Arc1 := (List.ofFn fun d : Fin (D.cLo r ⟨colL0.1, by omega⟩ - t1 + 1) =>
      ov[t1 + d.1]'(by rw [hlen_ov]; have := D.hc_bounds r ⟨colL0.1, by omega⟩; omega)).reverse
    let Mid := (pathSlice (D.pO col) (D.xHi col r) (D.yLo col r) (by omega) (by omega)).verts
    let Arc2 := (List.ofFn fun d : Fin (t2 - D.cHi r ⟨2 * w - 1 - colL0.1, by omega⟩ + 1) =>
      ov[D.cHi r ⟨2 * w - 1 - colL0.1, by omega⟩ + d.1]'(by rw [hlen_ov]; have := ht2_lt; rw [hlen_ov] at this; omega)).reverse
    have hArc1p := isSimplePath_reverse_nf hA1p
    have hArc2p := isSimplePath_reverse_nf hA2p
    have hMidp : IsSimplePath S.graph.adj Mid := path_isSimplePath_nf (pathSlice_isPathIn (D.hpO_path col).1 _ _)
    have hMidh : Mid.head? = some ((D.pO col).verts[D.xHi col r]'(by omega)) :=
      (path_head_eq_nf hMidp.1).trans (congrArg some (pathSlice_first _ _))
    have hMidt : Mid.getLast? = some ((D.pO col).verts[D.yLo col r]'(by omega)) :=
      (path_getLast_eq_nf hMidp.1).trans (congrArg some (pathSlice_last _ _))
    have hArc1h : Arc1.head? = some (uL m) := by rw [List.head?_reverse, hA1t]
    have hArc1t : Arc1.getLast? = some ((D.pO col).verts[D.xHi col r]'(by omega)) := by rw [List.getLast?_reverse, hA1h, ht1_eq]
    have hArc2h : Arc2.head? = some ((D.pO col).verts[D.yLo col r]'(by omega)) := by rw [List.head?_reverse, hA2t, ht2_eq]
    have hArc2t : Arc2.getLast? = some (vL m) := by rw [List.getLast?_reverse, hA2h]
    have hMid_C : ∀ x ∈ Mid, x ∈ (C r).verts → x = (D.pO col).verts[D.xHi col r]'(by omega) ∨ x = (D.pO col).verts[D.yLo col r]'(by omega) := by
      intro x hx hxC
      rcases (pathSlice_verts_mem _ _ x).mp hx with ⟨k, hk1, hk2, hklt, rfl⟩
      rcases (D.hxy_mem_C col r k hklt).mp hxC with hX | hY
      · left; congr 1; omega
      · right; congr 1; omega
    have hA1_Mid : ∀ x ∈ Arc1, x ∈ Mid → x = (D.pO col).verts[D.xHi col r]'(by omega) := by
      intro x hx1 hxM
      obtain ⟨t, ht1', ht2', ht_lt, rfl⟩ := (hA1m x).mp (List.mem_reverse.mp hx1)
      have hxC : ov[t]'ht_lt ∈ (C r).verts := (D.hringCyc_verts r _).mp (List.mem_rotate.mp (List.getElem_mem ht_lt))
      rcases hMid_C _ hxM hxC with h | h
      · exact h
      · exfalso; have := (hnd.getElem_inj_iff).mp (h.trans ht2_eq.symm)
        have := D.hc_strict r (show (⟨colL0.1, by omega⟩ : Fin (2 * w)) < ⟨2 * w - 1 - colL0.1, by omega⟩ from Fin.mk_lt_mk.mpr (by dsimp only [colL0]; omega))
        have := (D.hc_bounds r ⟨colL0.1, by omega⟩).1
        have := (D.hc_bounds r ⟨2 * w - 1 - colL0.1, by omega⟩).1; omega
    obtain ⟨hAMp, hAMh, hAMt, hAMm, _⟩ := simplePath_splice_nf hArc1p hMidp hArc1t hMidh hA1_Mid
    have hAM_A2 : ∀ x ∈ Arc1 ++ Mid.tail, x ∈ Arc2 → x = (D.pO col).verts[D.yLo col r]'(by omega) := by
      intro x hxAM hx2
      obtain ⟨t, ht1', ht2', ht_lt, rfl⟩ := (hA2m x).mp (List.mem_reverse.mp hx2)
      rcases (hAMm _).mp hxAM with hx1 | hxM
      · exfalso
        obtain ⟨t', ht1'', ht2'', _, heq⟩ := (hA1m _).mp (List.mem_reverse.mp hx1)
        have := (hnd.getElem_inj_iff).mp heq
        have := D.hc_strict r (show (⟨colL0.1, by omega⟩ : Fin (2 * w)) < ⟨2 * w - 1 - colL0.1, by omega⟩ from Fin.mk_lt_mk.mpr (by dsimp only [colL0]; omega))
        have := (D.hc_bounds r ⟨colL0.1, by omega⟩).1
        have := (D.hc_bounds r ⟨2 * w - 1 - colL0.1, by omega⟩).1; omega
      · have hxC : ov[t]'ht_lt ∈ (C r).verts := (D.hringCyc_verts r _).mp (List.mem_rotate.mp (List.getElem_mem ht_lt))
        rcases hMid_C _ hxM hxC with h | h
        · exfalso; have := (hnd.getElem_inj_iff).mp (h.trans ht1_eq.symm)
          have := D.hc_strict r (show (⟨colL0.1, by omega⟩ : Fin (2 * w)) < ⟨2 * w - 1 - colL0.1, by omega⟩ from Fin.mk_lt_mk.mpr (by dsimp only [colL0]; omega))
          have := (D.hc_bounds r ⟨colL0.1, by omega⟩).1
          have := (D.hc_bounds r ⟨2 * w - 1 - colL0.1, by omega⟩).1; omega
        · exact h
    obtain ⟨hDp, hDh, hDt, hDm, _⟩ := simplePath_splice_nf hAMp hArc2p (hAMt.trans hMidt) hArc2h hAM_A2
    let Det := (Arc1 ++ Mid.tail) ++ Arc2.tail
    refine ⟨Det, hDp, hDh.trans (hAMh.trans hArc1h), hDt.trans hArc2t, fun v hv => ?_, fun v hv => ?_, fun v hv => ?_⟩
    · rcases (hDm v).mp hv with hvAM | hv2
      · rcases (hAMm v).mp hvAM with hv1 | hvM
        · obtain ⟨t, _, _, ht_lt, rfl⟩ := (hA1m v).mp (List.mem_reverse.mp hv1)
          have hvC := (D.hringCyc_verts r _).mp (List.mem_rotate.mp (List.getElem_mem ht_lt))
          exact ⟨Or.inr hvC, (hN.grounded r).1.2.2.2.2.1 _ hvC⟩
        · rcases (pathSlice_verts_mem _ _ v).mp hvM with ⟨k, hk1, hk2, hklt, rfl⟩
          exact ⟨D.hxy_closedInner col r k hklt ⟨by omega, by omega⟩, (D.hpO_path col).1.2.2.2.1 _ (List.getElem_mem hklt)⟩
      · obtain ⟨t, _, _, ht_lt, rfl⟩ := (hA2m v).mp (List.mem_reverse.mp hv2)
        have hvC := (D.hringCyc_verts r _).mp (List.mem_rotate.mp (List.getElem_mem ht_lt))
        exact ⟨Or.inr hvC, (hN.grounded r).1.2.2.2.2.1 _ hvC⟩
    · rcases (hDm v).mp hv with hvAM | hv2
      · rcases (hAMm v).mp hvAM with hv1 | hvM
        · right; obtain ⟨t, h1, h2, ht, rfl⟩ := (hA1m v).mp (List.mem_reverse.mp hv1)
          exact ⟨t, ht, rfl, Or.inl ⟨by omega, h2⟩⟩
        · left; rcases (pathSlice_verts_mem _ _ v).mp hvM with ⟨_, _, _, hklt, rfl⟩; exact List.getElem_mem hklt
      · right; obtain ⟨t, h1, h2, ht, rfl⟩ := (hA2m v).mp (List.mem_reverse.mp hv2)
        exact ⟨t, ht, rfl, Or.inr ⟨h1, by omega⟩⟩
    · obtain ⟨hvD, hvu, hvv⟩ := (mem_pathInner_iff_nf hDp.2.1 (hDh.trans (hAMh.trans hArc1h)) (hDt.trans hArc2t) v).mp hv
      have hcol_c : col ∉ 𝒴 := by
        have heq : col = ⟨sk + (16 - m.1), by omega⟩ := Fin.ext (by dsimp only [col, colL]; omega)
        rw [heq]; exact hclean (16 - m.1) (by omega) (by omega)
      have hcol_out : col.1 < L.1 ∨ Rf.1 < col.1 := Or.inl (by dsimp only [col, colL, L]; omega)
      have hv_case : v ∈ (D.pO col).verts ∨ v ∈ OpenArcL m := by
        rcases (hDm v).mp hvD with hvAM | hv2
        · rcases (hAMm v).mp hvAM with hv1 | hvM
          · right; obtain ⟨t, h1, h2, ht, rfl⟩ := (hA1m v).mp (List.mem_reverse.mp hv1)
            have hlt : t < D.cLo r ⟨colL0.1, by omega⟩ := lt_of_le_of_ne h2 fun heq => hvu (by dsimp only [uL, r]; congr 1)
            exact ⟨t, ht, rfl, Or.inl hlt⟩
          · left; rcases (pathSlice_verts_mem _ _ v).mp hvM with ⟨_, _, _, hklt, rfl⟩; exact List.getElem_mem hklt
        · right; obtain ⟨t, h1, h2, ht, rfl⟩ := (hA2m v).mp (List.mem_reverse.mp hv2)
          have hgt : D.cHi r ⟨2 * w - 1 - colL0.1, by omega⟩ < t := lt_of_le_of_ne h1 fun heq => hvv (by dsimp only [vL, r]; congr 1; exact heq.symm)
          exact ⟨t, ht, rfl, Or.inr hgt⟩
      refine ⟨?_, ?_, ?_⟩
      · rcases hv_case with hP_v | hO_v
        · exact hpO_out_strip col hcol_c hcol_out v hP_v
        · exact hOpenL_out_strip m v hO_v
      · intro i hvR
        rcases hv_case with hP_v | hO_v
        · have hne : col ≠ radCol i := fun h => by have := congrArg Fin.val h; have := hradCol_bounds i; omega
          exact Set.disjoint_left.mp (D.hpO_disj col (radCol i) hne) hP_v hvR
        · rcases hO_v with ⟨t, ht, rfl, hts⟩
          have hts' : t < D.cLo r ⟨colL0.1, by omega⟩ ∨ D.cHi r ⟨2 * w - 1 - colL0.1, by omega⟩ < t := hts
          have hxC : ov[t]'ht ∈ (C r).verts := (D.hringCyc_verts r _).mp (List.mem_rotate.mp (List.getElem_mem ht))
          rcases List.mem_iff_getElem.mp hvR with ⟨k, hk, heq⟩
          have hb := hradCol_bounds i
          rcases (D.hxy_mem_C (radCol i) r k hk).mp (heq ▸ hxC) with hX | hY
          · obtain ⟨t', ht1', ht2', _, heqt⟩ := (D.hc_mem_X r (radCol i) _).mp ⟨k, hX.1, hX.2, hk, heq⟩
            have := (hnd.getElem_inj_iff).mp heqt
            have h1 : D.cLo r ⟨colL0.1, by omega⟩ ≤ D.cLo r ⟨(radCol i).1, by omega⟩ := by
              by_cases h : colL0.1 = (radCol i).1
              · have : (⟨colL0.1, by omega⟩ : Fin (2 * w)) = ⟨(radCol i).1, by omega⟩ := Fin.ext h; rw [this]
              · have := D.hc_strict r (show (⟨colL0.1, by omega⟩ : Fin (2 * w)) < ⟨(radCol i).1, by omega⟩ from Fin.mk_lt_mk.mpr (by omega))
                have := (D.hc_bounds r ⟨colL0.1, by omega⟩).1; omega
            have h2 := D.hc_strict r (show (⟨(radCol i).1, by omega⟩ : Fin (2 * w)) < ⟨2 * w - 1 - colL0.1, by omega⟩ from
              Fin.mk_lt_mk.mpr (by have := (radCol i).2; omega))
            have := (D.hc_bounds r ⟨2 * w - 1 - colL0.1, by omega⟩).1; omega
          · obtain ⟨t', ht1', ht2', _, heqt⟩ := (D.hc_mem_Y r (radCol i) _).mp ⟨k, hY.1, hY.2, hk, heq⟩
            have := (hnd.getElem_inj_iff).mp heqt
            have h1 := D.hc_strict r (show (⟨colL0.1, by omega⟩ : Fin (2 * w)) < ⟨2 * w - 1 - (radCol i).1, by omega⟩ from
              Fin.mk_lt_mk.mpr (by have := (radCol i).2; omega))
            have h2 : D.cHi r ⟨2 * w - 1 - (radCol i).1, by omega⟩ ≤ D.cHi r ⟨2 * w - 1 - colL0.1, by omega⟩ := by
              by_cases h : colL0.1 = (radCol i).1
              · have : (⟨2 * w - 1 - (radCol i).1, by omega⟩ : Fin (2 * w)) = ⟨2 * w - 1 - colL0.1, by omega⟩ := Fin.ext (by dsimp only; omega); rw [this]
              · have := D.hc_strict r (show (⟨2 * w - 1 - (radCol i).1, by omega⟩ : Fin (2 * w)) < ⟨2 * w - 1 - colL0.1, by omega⟩ from Fin.mk_lt_mk.mpr (by omega))
                have := (D.hc_bounds r ⟨2 * w - 1 - colL0.1, by omega⟩).1; omega
            have := (D.hc_bounds r ⟨colL0.1, by omega⟩).1; omega
      · intro m' hvC'
        rcases hv_case with hP_v | hO_v
        · rcases List.mem_iff_getElem.mp hP_v with ⟨k, hk, rfl⟩
          rcases (D.hxy_mem_C col (ringOf m') k hk).mp hvC' with hX | hY
          · obtain ⟨t', ht1', ht2', ht'lt, heqt⟩ := (D.hc_mem_X (ringOf m') col _).mp ⟨k, hX.1, hX.2, hk, rfl⟩
            have := D.hc_strict (ringOf m') (show (⟨col.1, by omega⟩ : Fin (2 * w)) < ⟨colL0.1, by omega⟩ from Fin.mk_lt_mk.mpr hcol_lt_L0)
            exact ⟨t', ht'lt, heqt, Or.inl (by omega)⟩
          · obtain ⟨t', ht1', ht2', ht'lt, heqt⟩ := (D.hc_mem_Y (ringOf m') col _).mp ⟨k, hY.1, hY.2, hk, rfl⟩
            have := D.hc_strict (ringOf m') (show (⟨2 * w - 1 - colL0.1, by omega⟩ : Fin (2 * w)) < ⟨2 * w - 1 - col.1, by omega⟩ from Fin.mk_lt_mk.mpr (by omega))
            exact ⟨t', ht'lt, heqt, Or.inr (by omega)⟩
        · have hm'_eq : m' = m := by
            by_contra hne
            rcases hO_v with ⟨t, ht, rfl, _⟩
            have hvC : ov[t]'ht ∈ (C r).verts := (D.hringCyc_verts r _).mp (List.mem_rotate.mp (List.getElem_mem ht))
            exact Set.disjoint_left.mp (hN.disjoint r (ringOf m') (fun h => hne (Fin.ext (by have := congrArg Fin.val h; dsimp only [r, ringOf] at this; omega)))) hvC hvC'
          exact hm'_eq ▸ hO_v
  have hbuild_DetourR : ∀ m : Fin 15,
      let r := ringOf m
      let col := colR m
      let CIr := T.closedInnerSubgraph arcChoice (T.fullTrace hR (hN.grounded r) (hN.avoids_center r)) (C r)
      ∃ Det : List ℕ, IsSimplePath S.graph.adj Det ∧ Det.head? = some (uR m) ∧ Det.getLast? = some (vR m) ∧
        (∀ v ∈ Det, v ∈ CIr.verts ∧ v < S.graph.n) ∧
        (∀ v ∈ Det, v ∈ (D.pO col).verts ∨
          ∃ (t : ℕ) (ht : t < ((D.ringCyc r).verts.rotate (D.rot r)).length),
            ((D.ringCyc r).verts.rotate (D.rot r))[t]'ht = v ∧
            ((D.cHi r ⟨colR0.1, by omega⟩ ≤ t ∧ t ≤ D.cHi r ⟨col.1, by omega⟩) ∨
             (D.cLo r ⟨2 * w - 1 - col.1, by omega⟩ ≤ t ∧ t ≤ D.cLo r ⟨2 * w - 1 - colR0.1, by omega⟩))) ∧
        (∀ v ∈ pathInner Det, v ∉ (stripSubgraph SZ Q XQ YQ).verts ∧
          (∀ i : Fin 5, v ∉ (D.pO (radCol i)).verts) ∧
          (∀ m' : Fin 15, v ∈ (C (ringOf m')).verts → v ∈ OpenArcR m')) := by
    intro m r col CIr
    let ov := (D.ringCyc r).verts.rotate (D.rot r)
    have hnd : ov.Nodup := List.nodup_rotate.mpr (D.hringCyc_isCycle r).2.2.1
    have hord := D.hxy_ord col r
    have hR0_lt_col : colR0.1 < col.1 := by dsimp only [col, colR, colR0]; omega
    obtain ⟨t1, ht1_lo, ht1_hi, ht1_lt, ht1_eq⟩ :=
      (D.hc_mem_X r col _).mp ⟨D.xHi col r, hord.1, le_rfl, by omega, rfl⟩
    obtain ⟨t2, ht2_lo, ht2_hi, ht2_lt, ht2_eq⟩ :=
      (D.hc_mem_Y r col _).mp ⟨D.yLo col r, le_rfl, hord.2.2.2.1, by omega, rfl⟩
    have hlen_ov : ov.length = (D.ringCyc r).verts.length := by simp [ov]
    have hcR0_lt_t1 : D.cHi r ⟨colR0.1, by omega⟩ < t1 := by
      have := D.hc_strict r (show (⟨colR0.1, by omega⟩ : Fin (2 * w)) < ⟨col.1, by omega⟩ from Fin.mk_lt_mk.mpr hR0_lt_col); omega
    have ht2_lt_cR0 : t2 < D.cLo r ⟨2 * w - 1 - colR0.1, by omega⟩ := by
      have := D.hc_strict r (show (⟨2 * w - 1 - col.1, by omega⟩ : Fin (2 * w)) < ⟨2 * w - 1 - colR0.1, by omega⟩ from Fin.mk_lt_mk.mpr (by omega)); omega
    have ht1_lt_t2 : t1 < t2 := by
      have := D.hc_strict r (show (⟨col.1, by omega⟩ : Fin (2 * w)) < ⟨2 * w - 1 - col.1, by omega⟩ from Fin.mk_lt_mk.mpr (by have := col.2; omega)); omega
    obtain ⟨hA1p, hA1h, hA1t, hA1m⟩ := cycle_arc_simplePath (D.hringCyc_isCycle r) (hL2 r) (D.rot r)
      (D.cHi r ⟨colR0.1, by omega⟩) t1 (by omega) (by rw [← hlen_ov]; exact ht1_lt)
    obtain ⟨hA2p, hA2h, hA2t, hA2m⟩ := cycle_arc_simplePath (D.hringCyc_isCycle r) (hL2 r) (D.rot r)
      t2 (D.cLo r ⟨2 * w - 1 - colR0.1, by omega⟩) (by omega) (by have := D.hc_bounds r ⟨2 * w - 1 - colR0.1, by omega⟩; omega)
    let Arc1 := List.ofFn fun d : Fin (t1 - D.cHi r ⟨colR0.1, by omega⟩ + 1) =>
      ov[D.cHi r ⟨colR0.1, by omega⟩ + d.1]'(by rw [hlen_ov]; have := ht1_lt; rw [hlen_ov] at this; omega)
    let Mid := (pathSlice (D.pO col) (D.xHi col r) (D.yLo col r) (by omega) (by omega)).verts
    let Arc2 := List.ofFn fun d : Fin (D.cLo r ⟨2 * w - 1 - colR0.1, by omega⟩ - t2 + 1) =>
      ov[t2 + d.1]'(by rw [hlen_ov]; have := D.hc_bounds r ⟨2 * w - 1 - colR0.1, by omega⟩; omega)
    have hMidp : IsSimplePath S.graph.adj Mid := path_isSimplePath_nf (pathSlice_isPathIn (D.hpO_path col).1 _ _)
    have hMidh : Mid.head? = some ((D.pO col).verts[D.xHi col r]'(by omega)) :=
      (path_head_eq_nf hMidp.1).trans (congrArg some (pathSlice_first _ _))
    have hMidt : Mid.getLast? = some ((D.pO col).verts[D.yLo col r]'(by omega)) :=
      (path_getLast_eq_nf hMidp.1).trans (congrArg some (pathSlice_last _ _))
    have hMid_C : ∀ x ∈ Mid, x ∈ (C r).verts → x = (D.pO col).verts[D.xHi col r]'(by omega) ∨ x = (D.pO col).verts[D.yLo col r]'(by omega) := by
      intro x hx hxC
      rcases (pathSlice_verts_mem _ _ x).mp hx with ⟨k, hk1, hk2, hklt, rfl⟩
      rcases (D.hxy_mem_C col r k hklt).mp hxC with hX | hY
      · left; congr 1; omega
      · right; congr 1; omega
    have hA1_Mid : ∀ x ∈ Arc1, x ∈ Mid → x = (D.pO col).verts[D.xHi col r]'(by omega) := by
      intro x hx1 hxM
      obtain ⟨t, _, ht2', ht_lt, rfl⟩ := (hA1m x).mp hx1
      have hxC : ov[t]'ht_lt ∈ (C r).verts := (D.hringCyc_verts r _).mp (List.mem_rotate.mp (List.getElem_mem ht_lt))
      rcases hMid_C _ hxM hxC with h | h
      · exact h
      · exfalso; have := (hnd.getElem_inj_iff).mp (h.trans ht2_eq.symm); omega
    obtain ⟨hAMp, hAMh, hAMt, hAMm, _⟩ := simplePath_splice_nf hA1p hMidp (hA1t.trans (congrArg some ht1_eq)) hMidh hA1_Mid
    have hAM_A2 : ∀ x ∈ Arc1 ++ Mid.tail, x ∈ Arc2 → x = (D.pO col).verts[D.yLo col r]'(by omega) := by
      intro x hxAM hx2
      obtain ⟨t, ht1', _, ht_lt, rfl⟩ := (hA2m x).mp hx2
      rcases (hAMm _).mp hxAM with hx1 | hxM
      · exfalso; obtain ⟨t', _, ht2'', _, heq⟩ := (hA1m _).mp hx1
        have := (hnd.getElem_inj_iff).mp heq; omega
      · have hxC : ov[t]'ht_lt ∈ (C r).verts := (D.hringCyc_verts r _).mp (List.mem_rotate.mp (List.getElem_mem ht_lt))
        rcases hMid_C _ hxM hxC with h | h
        · exfalso; have := (hnd.getElem_inj_iff).mp (h.trans ht1_eq.symm); omega
        · exact h
    obtain ⟨hDp, hDh, hDt, hDm, _⟩ := simplePath_splice_nf hAMp hA2p (hAMt.trans hMidt) (hA2h.trans (congrArg some ht2_eq)) hAM_A2
    let Det := (Arc1 ++ Mid.tail) ++ Arc2.tail
    refine ⟨Det, hDp, hDh.trans (hAMh.trans hA1h), hDt.trans hA2t, fun v hv => ?_, fun v hv => ?_, fun v hv => ?_⟩
    · rcases (hDm v).mp hv with hvAM | hv2
      · rcases (hAMm v).mp hvAM with hv1 | hvM
        · obtain ⟨t, _, _, ht_lt, rfl⟩ := (hA1m v).mp hv1
          have hvC := (D.hringCyc_verts r _).mp (List.mem_rotate.mp (List.getElem_mem ht_lt))
          exact ⟨Or.inr hvC, (hN.grounded r).1.2.2.2.2.1 _ hvC⟩
        · rcases (pathSlice_verts_mem _ _ v).mp hvM with ⟨k, hk1, hk2, hklt, rfl⟩
          exact ⟨D.hxy_closedInner col r k hklt ⟨by omega, by omega⟩, (D.hpO_path col).1.2.2.2.1 _ (List.getElem_mem hklt)⟩
      · obtain ⟨t, _, _, ht_lt, rfl⟩ := (hA2m v).mp hv2
        have hvC := (D.hringCyc_verts r _).mp (List.mem_rotate.mp (List.getElem_mem ht_lt))
        exact ⟨Or.inr hvC, (hN.grounded r).1.2.2.2.2.1 _ hvC⟩
    · rcases (hDm v).mp hv with hvAM | hv2
      · rcases (hAMm v).mp hvAM with hv1 | hvM
        · right; obtain ⟨t, h1, h2, ht, rfl⟩ := (hA1m v).mp hv1
          exact ⟨t, ht, rfl, Or.inl ⟨h1, by omega⟩⟩
        · left; rcases (pathSlice_verts_mem _ _ v).mp hvM with ⟨_, _, _, hklt, rfl⟩; exact List.getElem_mem hklt
      · right; obtain ⟨t, h1, h2, ht, rfl⟩ := (hA2m v).mp hv2
        exact ⟨t, ht, rfl, Or.inr ⟨by omega, h2⟩⟩
    · obtain ⟨hvD, hvu, hvv⟩ := (mem_pathInner_iff_nf hDp.2.1 (hDh.trans (hAMh.trans hA1h)) (hDt.trans hA2t) v).mp hv
      have hcol_c : col ∉ 𝒴 := by
        have heq : col = ⟨sk + (20 + w' + 2 + m.1), by omega⟩ := Fin.ext (by dsimp only [col, colR]; omega)
        rw [heq]; exact hclean (20 + w' + 2 + m.1) (by omega) (by omega)
      have hcol_out : col.1 < L.1 ∨ Rf.1 < col.1 := Or.inr (by dsimp only [col, colR, Rf]; omega)
      have hv_case : v ∈ (D.pO col).verts ∨ v ∈ OpenArcR m := by
        rcases (hDm v).mp hvD with hvAM | hv2
        · rcases (hAMm v).mp hvAM with hv1 | hvM
          · right; obtain ⟨t, h1, h2, ht, rfl⟩ := (hA1m v).mp hv1
            have hgt : D.cHi r ⟨colR0.1, by omega⟩ < t := lt_of_le_of_ne h1 fun heq => hvu (by congr 1; exact heq.symm)
            have hlt : t < D.cLo r ⟨2 * w - 1 - colR0.1, by omega⟩ := by omega
            exact ⟨t, ht, rfl, hgt, hlt⟩
          · left; rcases (pathSlice_verts_mem _ _ v).mp hvM with ⟨_, _, _, hklt, rfl⟩; exact List.getElem_mem hklt
        · right; obtain ⟨t, h1, h2, ht, rfl⟩ := (hA2m v).mp hv2
          have hlt : t < D.cLo r ⟨2 * w - 1 - colR0.1, by omega⟩ := lt_of_le_of_ne h2 fun heq => hvv (by congr 1)
          have hgt : D.cHi r ⟨colR0.1, by omega⟩ < t := by omega
          exact ⟨t, ht, rfl, hgt, hlt⟩
      refine ⟨?_, ?_, ?_⟩
      · rcases hv_case with hP_v | hO_v
        · exact hpO_out_strip col hcol_c hcol_out v hP_v
        · exact hOpenR_out_strip m v hO_v
      · intro i hvR
        rcases hv_case with hP_v | hO_v
        · have hne : col ≠ radCol i := fun h => by have := congrArg Fin.val h; have := hradCol_bounds i; omega
          exact Set.disjoint_left.mp (D.hpO_disj col (radCol i) hne) hP_v hvR
        · rcases hO_v with ⟨t, ht, rfl, ht1', ht2'⟩
          have ht1'' : D.cHi r ⟨colR0.1, by omega⟩ < t := ht1'
          have ht2'' : t < D.cLo r ⟨2 * w - 1 - colR0.1, by omega⟩ := ht2'
          have hxC : ov[t]'ht ∈ (C r).verts := (D.hringCyc_verts r _).mp (List.mem_rotate.mp (List.getElem_mem ht))
          rcases List.mem_iff_getElem.mp hvR with ⟨k, hk, heq⟩
          have hb := hradCol_bounds i
          rcases (D.hxy_mem_C (radCol i) r k hk).mp (heq ▸ hxC) with hX | hY
          · obtain ⟨t', _, ht2''', _, heqt⟩ := (D.hc_mem_X r (radCol i) _).mp ⟨k, hX.1, hX.2, hk, heq⟩
            have := (hnd.getElem_inj_iff).mp heqt
            have hhi : D.cHi r ⟨(radCol i).1, by omega⟩ ≤ D.cHi r ⟨colR0.1, by omega⟩ := by
              by_cases h : (radCol i).1 = colR0.1
              · have : (⟨(radCol i).1, by omega⟩ : Fin (2 * w)) = ⟨colR0.1, by omega⟩ := Fin.ext h; rw [this]
              · have := D.hc_strict r (show (⟨(radCol i).1, by omega⟩ : Fin (2 * w)) < ⟨colR0.1, by omega⟩ from Fin.mk_lt_mk.mpr (by omega))
                have := (D.hc_bounds r ⟨colR0.1, by omega⟩).1; omega
            omega
          · obtain ⟨t', ht1''', _, _, heqt⟩ := (D.hc_mem_Y r (radCol i) _).mp ⟨k, hY.1, hY.2, hk, heq⟩
            have := (hnd.getElem_inj_iff).mp heqt
            have hlo : D.cLo r ⟨2 * w - 1 - colR0.1, by omega⟩ ≤ D.cLo r ⟨2 * w - 1 - (radCol i).1, by omega⟩ := by
              by_cases h : (radCol i).1 = colR0.1
              · have : (⟨2 * w - 1 - (radCol i).1, by omega⟩ : Fin (2 * w)) = ⟨2 * w - 1 - colR0.1, by omega⟩ := Fin.ext (by dsimp only; omega); rw [this]
              · have := D.hc_strict r (show (⟨2 * w - 1 - colR0.1, by omega⟩ : Fin (2 * w)) < ⟨2 * w - 1 - (radCol i).1, by omega⟩ from Fin.mk_lt_mk.mpr (by omega))
                have := (D.hc_bounds r ⟨2 * w - 1 - colR0.1, by omega⟩).1; omega
            omega
      · intro m' hvC'
        rcases hv_case with hP_v | hO_v
        · rcases List.mem_iff_getElem.mp hP_v with ⟨k, hk, rfl⟩
          rcases (D.hxy_mem_C col (ringOf m') k hk).mp hvC' with hX | hY
          · obtain ⟨t', ht1', ht2', ht'lt, heqt⟩ := (D.hc_mem_X (ringOf m') col _).mp ⟨k, hX.1, hX.2, hk, rfl⟩
            have h1 := D.hc_strict (ringOf m') (show (⟨colR0.1, by omega⟩ : Fin (2 * w)) < ⟨col.1, by omega⟩ from Fin.mk_lt_mk.mpr hR0_lt_col)
            have h2 := D.hc_strict (ringOf m') (show (⟨col.1, by omega⟩ : Fin (2 * w)) < ⟨2 * w - 1 - colR0.1, by omega⟩ from Fin.mk_lt_mk.mpr (by have := col.2; omega))
            exact ⟨t', ht'lt, heqt, by omega, by omega⟩
          · obtain ⟨t', ht1', ht2', ht'lt, heqt⟩ := (D.hc_mem_Y (ringOf m') col _).mp ⟨k, hY.1, hY.2, hk, rfl⟩
            have h1 := D.hc_strict (ringOf m') (show (⟨colR0.1, by omega⟩ : Fin (2 * w)) < ⟨2 * w - 1 - col.1, by omega⟩ from Fin.mk_lt_mk.mpr (by have := col.2; omega))
            have h2 := D.hc_strict (ringOf m') (show (⟨2 * w - 1 - col.1, by omega⟩ : Fin (2 * w)) < ⟨2 * w - 1 - colR0.1, by omega⟩ from Fin.mk_lt_mk.mpr (by omega))
            exact ⟨t', ht'lt, heqt, by omega, by omega⟩
        · have hm'_eq : m' = m := by
            by_contra hne
            rcases hO_v with ⟨t, ht, rfl, _⟩
            have hvC : ov[t]'ht ∈ (C r).verts := (D.hringCyc_verts r _).mp (List.mem_rotate.mp (List.getElem_mem ht))
            exact Set.disjoint_left.mp (hN.disjoint r (ringOf m') (fun h => hne (Fin.ext (by have := congrArg Fin.val h; dsimp only [r, ringOf] at this; omega)))) hvC hvC'
          exact hm'_eq ▸ hO_v
  let DetL : Fin 15 → List ℕ := fun m => (hbuild_DetourL m).choose
  let DetR : Fin 15 → List ℕ := fun m => (hbuild_DetourR m).choose
  -- Helper: `CI_r ⊆ CI_{15}` for all `r ≤ r15`, and `CI_{r₁}` is disjoint from `C r₂` for `r₁ < r₂`.
  have hCI_sub_CI15 : ∀ (r : Fin s), r.1 ≤ 15 →
      (T.closedInnerSubgraph arcChoice (T.fullTrace hR (hN.grounded r) (hN.avoids_center r)) (C r)).verts ⊆ CI15.verts := by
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
  have hCI_disj_C : ∀ {r₁ r₂ : Fin s}, r₁ < r₂ →
      ∀ v ∈ (T.closedInnerSubgraph arcChoice (T.fullTrace hR (hN.grounded r₁) (hN.avoids_center r₁)) (C r₁)).verts,
      v ∉ (C r₂).verts := fun hlt v hv1 hv2 =>
    Set.disjoint_left.mp (T.lemma_10_3_part1 hR hCyl arcChoice hN hlt).1 hv1 (Or.inr hv2)
  -- Pairwise disjointness among all 30 detours (`DetL m₁, DetR m₂`)!
  have hDetL_disj_DetL : ∀ m₁ m₂ : Fin 15, m₁ ≠ m₂ → ∀ v ∈ DetL m₁, v ∉ DetL m₂ := by
    have hlt_case : ∀ a b : Fin 15, a.1 < b.1 → ∀ v ∈ DetL a, v ∉ DetL b := by
      intro a b hab v hva hvb
      have hCIa := ((hbuild_DetourL a).choose_spec.2.2.2.1 v hva).1
      rcases (hbuild_DetourL b).choose_spec.2.2.2.2.1 v hvb with hvPb | ⟨t, ht, rfl, _⟩
      · rcases (hbuild_DetourL a).choose_spec.2.2.2.2.1 v hva with hvPa | ⟨t, ht, rfl, htr⟩
        · exact Set.disjoint_left.mp (D.hpO_disj (colL a) (colL b) (fun h => by have := congrArg Fin.val h; dsimp only [colL] at this; omega)) hvPa hvPb
        · have hvCa : ((D.ringCyc (ringOf a)).verts.rotate (D.rot (ringOf a)))[t]'ht ∈ (C (ringOf a)).verts :=
            (D.hringCyc_verts _ _).mp (List.mem_rotate.mp (List.getElem_mem ht))
          have hnd : ((D.ringCyc (ringOf a)).verts.rotate (D.rot (ringOf a))).Nodup := List.nodup_rotate.mpr (D.hringCyc_isCycle (ringOf a)).2.2.1
          rcases List.mem_iff_getElem.mp hvPb with ⟨k, hk, heq⟩
          rcases (D.hxy_mem_C (colL b) (ringOf a) k hk).mp (heq ▸ hvCa) with hX | hY
          · obtain ⟨t', _, ht2', _, heqt⟩ := (D.hc_mem_X (ringOf a) (colL b) _).mp ⟨k, hX.1, hX.2, hk, heq⟩
            have := (hnd.getElem_inj_iff).mp heqt
            have h1 := D.hc_strict (ringOf a) (show (⟨(colL b).1, by omega⟩ : Fin (2 * w)) < ⟨(colL a).1, by omega⟩ from Fin.mk_lt_mk.mpr (by dsimp only [colL]; omega))
            have h2 := D.hc_strict (ringOf a) (show (⟨(colL b).1, by omega⟩ : Fin (2 * w)) < ⟨2 * w - 1 - colL0.1, by omega⟩ from Fin.mk_lt_mk.mpr (by dsimp only [colL, colL0]; omega))
            have := (D.hc_bounds (ringOf a) ⟨2 * w - 1 - colL0.1, by omega⟩).1; omega
          · obtain ⟨t', ht1', _, _, heqt⟩ := (D.hc_mem_Y (ringOf a) (colL b) _).mp ⟨k, hY.1, hY.2, hk, heq⟩
            have := (hnd.getElem_inj_iff).mp heqt
            have h1 := D.hc_strict (ringOf a) (show (⟨colL0.1, by omega⟩ : Fin (2 * w)) < ⟨2 * w - 1 - (colL b).1, by omega⟩ from Fin.mk_lt_mk.mpr (by dsimp only [colL, colL0]; omega))
            have h2 := D.hc_strict (ringOf a) (show (⟨2 * w - 1 - (colL a).1, by omega⟩ : Fin (2 * w)) < ⟨2 * w - 1 - (colL b).1, by omega⟩ from Fin.mk_lt_mk.mpr (by dsimp only [colL]; omega))
            have := (D.hc_bounds (ringOf a) ⟨colL0.1, by omega⟩).1; omega
      · exact hCI_disj_C (show ringOf a < ringOf b from Fin.mk_lt_mk.mpr (by omega)) _ hCIa
          ((D.hringCyc_verts _ _).mp (List.mem_rotate.mp (List.getElem_mem ht)))
    intro m₁ m₂ hne v h1 h2
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
    · exact hlt_case m₁ m₂ hlt v h1 h2
    · exact hlt_case m₂ m₁ hgt v h2 h1
  have hDetR_disj_DetR : ∀ m₁ m₂ : Fin 15, m₁ ≠ m₂ → ∀ v ∈ DetR m₁, v ∉ DetR m₂ := by
    have hlt_case : ∀ a b : Fin 15, a.1 < b.1 → ∀ v ∈ DetR a, v ∉ DetR b := by
      intro a b hab v hva hvb
      have hCIa := ((hbuild_DetourR a).choose_spec.2.2.2.1 v hva).1
      rcases (hbuild_DetourR b).choose_spec.2.2.2.2.1 v hvb with hvPb | ⟨t, ht, rfl, _⟩
      · rcases (hbuild_DetourR a).choose_spec.2.2.2.2.1 v hva with hvPa | ⟨t, ht, rfl, htr⟩
        · exact Set.disjoint_left.mp (D.hpO_disj (colR a) (colR b) (fun h => by have := congrArg Fin.val h; dsimp only [colR] at this; omega)) hvPa hvPb
        · have hvCa : ((D.ringCyc (ringOf a)).verts.rotate (D.rot (ringOf a)))[t]'ht ∈ (C (ringOf a)).verts :=
            (D.hringCyc_verts _ _).mp (List.mem_rotate.mp (List.getElem_mem ht))
          have hnd : ((D.ringCyc (ringOf a)).verts.rotate (D.rot (ringOf a))).Nodup := List.nodup_rotate.mpr (D.hringCyc_isCycle (ringOf a)).2.2.1
          rcases List.mem_iff_getElem.mp hvPb with ⟨k, hk, heq⟩
          rcases (D.hxy_mem_C (colR b) (ringOf a) k hk).mp (heq ▸ hvCa) with hX | hY
          · obtain ⟨t', ht1', _, _, heqt⟩ := (D.hc_mem_X (ringOf a) (colR b) _).mp ⟨k, hX.1, hX.2, hk, heq⟩
            have := (hnd.getElem_inj_iff).mp heqt
            have h1 := D.hc_strict (ringOf a) (show (⟨(colR a).1, by omega⟩ : Fin (2 * w)) < ⟨(colR b).1, by omega⟩ from Fin.mk_lt_mk.mpr (by dsimp only [colR]; omega))
            have h2 := D.hc_strict (ringOf a) (show (⟨(colR b).1, by omega⟩ : Fin (2 * w)) < ⟨2 * w - 1 - (colR a).1, by omega⟩ from Fin.mk_lt_mk.mpr (by dsimp only [colR]; omega))
            have := (D.hc_bounds (ringOf a) ⟨(colR b).1, by omega⟩).1; omega
          · obtain ⟨t', _, ht2', _, heqt⟩ := (D.hc_mem_Y (ringOf a) (colR b) _).mp ⟨k, hY.1, hY.2, hk, heq⟩
            have := (hnd.getElem_inj_iff).mp heqt
            have h1 := D.hc_strict (ringOf a) (show (⟨(colR a).1, by omega⟩ : Fin (2 * w)) < ⟨2 * w - 1 - (colR b).1, by omega⟩ from Fin.mk_lt_mk.mpr (by dsimp only [colR]; omega))
            have h2 := D.hc_strict (ringOf a) (show (⟨2 * w - 1 - (colR b).1, by omega⟩ : Fin (2 * w)) < ⟨2 * w - 1 - (colR a).1, by omega⟩ from Fin.mk_lt_mk.mpr (by dsimp only [colR]; omega))
            have := (D.hc_bounds (ringOf a) ⟨2 * w - 1 - (colR b).1, by omega⟩).1; omega
      · exact hCI_disj_C (show ringOf a < ringOf b from Fin.mk_lt_mk.mpr (by omega)) _ hCIa
          ((D.hringCyc_verts _ _).mp (List.mem_rotate.mp (List.getElem_mem ht)))
    intro m₁ m₂ hne v h1 h2
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
    · exact hlt_case m₁ m₂ hlt v h1 h2
    · exact hlt_case m₂ m₁ hgt v h2 h1
  have hDetL_disj_DetR : ∀ m₁ m₂ : Fin 15, ∀ v ∈ DetL m₁, v ∉ DetR m₂ := by
    intro m₁ m₂ v h1 h2
    rcases (hbuild_DetourL m₁).choose_spec.2.2.2.2.1 v h1 with hvPL | ⟨t1, ht1, heq1, hr1⟩
    · rcases (hbuild_DetourR m₂).choose_spec.2.2.2.2.1 v h2 with hvPR | ⟨t2, ht2, heq2, hr2⟩
      · exact Set.disjoint_left.mp (D.hpO_disj (colL m₁) (colR m₂) (fun h => by have := congrArg Fin.val h; dsimp only [colL, colR] at this; omega)) hvPL hvPR
      · have hvC2 : v ∈ (C (ringOf m₂)).verts := heq2 ▸ (D.hringCyc_verts _ _).mp (List.mem_rotate.mp (List.getElem_mem ht2))
        have hnd : ((D.ringCyc (ringOf m₂)).verts.rotate (D.rot (ringOf m₂))).Nodup := List.nodup_rotate.mpr (D.hringCyc_isCycle (ringOf m₂)).2.2.1
        rcases List.mem_iff_getElem.mp hvPL with ⟨k, hk, heqk⟩
        rcases (D.hxy_mem_C (colL m₁) (ringOf m₂) k hk).mp (heqk ▸ hvC2) with hX | hY
        · obtain ⟨t', _, ht2', _, heqt⟩ := (D.hc_mem_X (ringOf m₂) (colL m₁) _).mp ⟨k, hX.1, hX.2, hk, heqk⟩
          have := (hnd.getElem_inj_iff).mp (heqt.trans heq2.symm)
          have h1' := D.hc_strict (ringOf m₂) (show (⟨(colL m₁).1, by omega⟩ : Fin (2 * w)) < ⟨colR0.1, by omega⟩ from Fin.mk_lt_mk.mpr (by dsimp only [colL, colR0]; omega))
          have h2' := D.hc_strict (ringOf m₂) (show (⟨(colL m₁).1, by omega⟩ : Fin (2 * w)) < ⟨2 * w - 1 - (colR m₂).1, by omega⟩ from Fin.mk_lt_mk.mpr (by dsimp only [colL, colR]; omega))
          have := (D.hc_bounds (ringOf m₂) ⟨colR0.1, by omega⟩).1; omega
        · obtain ⟨t', ht1', _, _, heqt⟩ := (D.hc_mem_Y (ringOf m₂) (colL m₁) _).mp ⟨k, hY.1, hY.2, hk, heqk⟩
          have := (hnd.getElem_inj_iff).mp (heqt.trans heq2.symm)
          have h1' := D.hc_strict (ringOf m₂) (show (⟨(colR m₂).1, by omega⟩ : Fin (2 * w)) < ⟨2 * w - 1 - (colL m₁).1, by omega⟩ from Fin.mk_lt_mk.mpr (by dsimp only [colL, colR]; omega))
          have h2' := D.hc_strict (ringOf m₂) (show (⟨2 * w - 1 - colR0.1, by omega⟩ : Fin (2 * w)) < ⟨2 * w - 1 - (colL m₁).1, by omega⟩ from Fin.mk_lt_mk.mpr (by dsimp only [colL, colR0]; omega))
          have := (D.hc_bounds (ringOf m₂) ⟨2 * w - 1 - colR0.1, by omega⟩).1; omega
    · subst heq1
      rcases (hbuild_DetourR m₂).choose_spec.2.2.2.2.1 _ h2 with hvPR | ⟨t2, ht2, heq2, hr2⟩
      · have hvC1 : ((D.ringCyc (ringOf m₁)).verts.rotate (D.rot (ringOf m₁)))[t1]'ht1 ∈ (C (ringOf m₁)).verts :=
          (D.hringCyc_verts _ _).mp (List.mem_rotate.mp (List.getElem_mem ht1))
        have hnd : ((D.ringCyc (ringOf m₁)).verts.rotate (D.rot (ringOf m₁))).Nodup := List.nodup_rotate.mpr (D.hringCyc_isCycle (ringOf m₁)).2.2.1
        rcases List.mem_iff_getElem.mp hvPR with ⟨k, hk, heqk⟩
        rcases (D.hxy_mem_C (colR m₂) (ringOf m₁) k hk).mp (heqk ▸ hvC1) with hX | hY
        · obtain ⟨t', ht1', ht2', _, heqt⟩ := (D.hc_mem_X (ringOf m₁) (colR m₂) _).mp ⟨k, hX.1, hX.2, hk, heqk⟩
          have := (hnd.getElem_inj_iff).mp heqt
          have h1' := D.hc_strict (ringOf m₁) (show (⟨colL0.1, by omega⟩ : Fin (2 * w)) < ⟨(colR m₂).1, by omega⟩ from Fin.mk_lt_mk.mpr (by dsimp only [colL0, colR]; omega))
          have h2' := D.hc_strict (ringOf m₁) (show (⟨(colR m₂).1, by omega⟩ : Fin (2 * w)) < ⟨2 * w - 1 - colL0.1, by omega⟩ from Fin.mk_lt_mk.mpr (by dsimp only [colL0, colR]; omega))
          have := (D.hc_bounds (ringOf m₁) ⟨colL0.1, by omega⟩).1; have := (D.hc_bounds (ringOf m₁) ⟨2 * w - 1 - colL0.1, by omega⟩).1; omega
        · obtain ⟨t', ht1', ht2', _, heqt⟩ := (D.hc_mem_Y (ringOf m₁) (colR m₂) _).mp ⟨k, hY.1, hY.2, hk, heqk⟩
          have := (hnd.getElem_inj_iff).mp heqt
          have h1' := D.hc_strict (ringOf m₁) (show (⟨colL0.1, by omega⟩ : Fin (2 * w)) < ⟨2 * w - 1 - (colR m₂).1, by omega⟩ from Fin.mk_lt_mk.mpr (by dsimp only [colL0, colR]; omega))
          have h2' := D.hc_strict (ringOf m₁) (show (⟨2 * w - 1 - (colR m₂).1, by omega⟩ : Fin (2 * w)) < ⟨2 * w - 1 - colL0.1, by omega⟩ from Fin.mk_lt_mk.mpr (by dsimp only [colL0, colR]; omega))
          have := (D.hc_bounds (ringOf m₁) ⟨colL0.1, by omega⟩).1; have := (D.hc_bounds (ringOf m₁) ⟨2 * w - 1 - colL0.1, by omega⟩).1; omega
      · have hm_eq : m₁ = m₂ := by
          by_contra hne
          have hc1 : ((D.ringCyc (ringOf m₁)).verts.rotate (D.rot (ringOf m₁)))[t1]'ht1 ∈ (C (ringOf m₁)).verts :=
            (D.hringCyc_verts _ _).mp (List.mem_rotate.mp (List.getElem_mem ht1))
          have hc2 : ((D.ringCyc (ringOf m₁)).verts.rotate (D.rot (ringOf m₁)))[t1]'ht1 ∈ (C (ringOf m₂)).verts :=
            heq2 ▸ (D.hringCyc_verts _ _).mp (List.mem_rotate.mp (List.getElem_mem ht2))
          exact Set.disjoint_left.mp (hN.disjoint (ringOf m₁) (ringOf m₂) (fun h => hne (Fin.ext (by have := congrArg Fin.val h; dsimp only [ringOf] at this; omega)))) hc1 hc2
        subst hm_eq
        have hnd : ((D.ringCyc (ringOf m₁)).verts.rotate (D.rot (ringOf m₁))).Nodup := List.nodup_rotate.mpr (D.hringCyc_isCycle (ringOf m₁)).2.2.1
        have := (hnd.getElem_inj_iff).mp heq2
        have h1' := D.hc_strict (ringOf m₁) (show (⟨colL0.1, by omega⟩ : Fin (2 * w)) < ⟨colR0.1, by omega⟩ from Fin.mk_lt_mk.mpr (by dsimp only [colL0, colR0]; omega))
        have h2' := D.hc_strict (ringOf m₁) (show (⟨2 * w - 1 - colR0.1, by omega⟩ : Fin (2 * w)) < ⟨2 * w - 1 - colL0.1, by omega⟩ from Fin.mk_lt_mk.mpr (by dsimp only [colL0, colR0]; omega))
        have h3' := D.hc_strict (ringOf m₁) (show (⟨(colR m₁).1, by omega⟩ : Fin (2 * w)) < ⟨2 * w - 1 - colL0.1, by omega⟩ from Fin.mk_lt_mk.mpr (by dsimp only [colL0, colR]; omega))
        have h4' := D.hc_strict (ringOf m₁) (show (⟨colL0.1, by omega⟩ : Fin (2 * w)) < ⟨2 * w - 1 - (colR m₁).1, by omega⟩ from Fin.mk_lt_mk.mpr (by dsimp only [colL0, colR]; omega))
        have := (D.hc_bounds (ringOf m₁) ⟨colL0.1, by omega⟩).1
        have := (D.hc_bounds (ringOf m₁) ⟨colR0.1, by omega⟩).1
        have := (D.hc_bounds (ringOf m₁) ⟨2 * w - 1 - colR0.1, by omega⟩).1
        have := (D.hc_bounds (ringOf m₁) ⟨2 * w - 1 - colL0.1, by omega⟩).1
        omega
  exact ⟨hkeep_edge_OpenL, hkeep_edge_OpenR, hCI_sub_CI15, hCI_disj_C, DetL, DetR,
    fun m => (hbuild_DetourL m).choose_spec, fun m => (hbuild_DetourR m).choose_spec,
    hDetL_disj_DetL, hDetR_disj_DetR, hDetL_disj_DetR⟩


end Wall

end MinorDecomp
