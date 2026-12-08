module

public import MinorDecomp.Wall.CrosscapJumpElim
public import MinorDecomp.Wall.CrosscapBlockSubtrans
public import MinorDecomp.Wall.CrosscapStrip
import MinorDecomp.Wall.CrosscapNonIsolatedJump
import MinorDecomp.Wall.NonIsolatedCross
import MinorDecomp.Wram.FastArithHook

/-!
# Case 1 of `[GSW, Lemma 7.1]` for crosscap transactions: crossing pair from a non-isolated block

Thin wrapper delegating `CrosscapOrthTransData.non_isolated_block_cross` to
`ov_non_isolated_block_cross` (`MinorDecomp/Wall/NonIsolatedCross.lean`).
-/

namespace MinorDecomp

namespace Wall

public section

/-- **Case 1 of `[GSW, Lemma 7.1]` for crosscap transactions:**
If a clean block `[sk .. sk + w' + 39]` avoiding `𝒴` (`L = sk + 20`, `Rf = sk + 20 + w' - 1`,
`w' ≥ 2`, `16 ≤ s`) has its inner subtransaction `Q` **not** isolated in `deleteVertsSociety S Z`,
then there exist `topL < topR` and `botL < botR` inside `[L - 1 .. Rf + 1]` and two vertex-disjoint
simple paths `X1, X2 ⊆ CI_{15}` linking `(pO topL)[xLo 15] ↔ (pO botR)[yHi 15]` and
`(pO topR)[xLo 15] ↔ (pO botL)[yHi 15]`, together with the `CI_0`-jump `J` certifying that every
vertex of `X1 ∪ X2` lies in `(⋃_{col ∈ [L-1..Rf+1]} (pO col ∪ innerHVerts col)) ∪ pathInner J`. -/
theorem CrosscapOrthTransData.non_isolated_block_cross {S : Society} {R : Rendition} {T : TracedMap S R}
    (hS : S.IsValid) {hR : R.IsRendition S} (hCyl : R.IsCylindrical)
    {arcChoice : Fin R.cells.length → Bool}
    {s : ℕ} {hs : 0 < s} (hs16 : 16 ≤ s) {C : Fin s → Cycle} {hN : T.IsNest hR C}
    {P : Transaction} {X Y : List ℕ} {w : ℕ}
    (hP : IsCrosscapWithSegments S P X Y)
    (D : CrosscapOrthTransData T hR arcChoice hs hN P X Y w)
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
    (hQ_cc : IsCrosscapWithSegments (deleteVertsSociety S Z) Q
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
    hQ_len (fun t => (hQ_props t).1) hQ_cc.1 hQ_cc.2.2.1 hQ_cc.2.2.2.1
    (isIsolatedTransaction_of_bridges_stay_in_H'_cc (deleteVertsSociety_isValid hS Z) hQ_cc)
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
      have h1 := D.ys_idxOf_strictMono hS hP
      exact (mem_subSlice_iff (le_of_lt (h1 hLR_lt)) (List.idxOf_lt_length_iff.mpr (D.ys_mem_Y Rf)) _).mpr
        ⟨Y.idxOf (D.ys i),
         (by by_cases h : L.1 = i.1
             · exact le_of_eq (congrArg (List.idxOf · Y) (congrArg D.ys (Fin.ext h)))
             · exact le_of_lt (h1 (Fin.lt_def.mpr (by dsimp [L] at h ⊢; omega)))),
         (by by_cases h : i.1 = Rf.1
             · exact le_of_eq (congrArg (List.idxOf · Y) (congrArg D.ys (Fin.ext h)))
             · exact le_of_lt (h1 (Fin.lt_def.mpr (by dsimp [Rf] at h ⊢; omega)))),
         List.idxOf_lt_length_iff.mpr (D.ys_mem_Y i), List.getElem_idxOf _⟩)
    (fun i j h => (D.xs_idxOf_strictMono hS hP).injective (by
      have h' : D.xs i = D.xs j := by rwa [← D.hpO_first i, ← D.hpO_first j]
      rw [h']))
    (fun i j heq => by
      have h' : D.xs i = D.ys j := by rwa [← D.hpO_first i, ← D.hpO_last j]
      exact Set.disjoint_left.mp hP.2.2.2.2.1 (D.xs_mem_X i) (h' ▸ D.ys_mem_Y j))
    (fun W_ext v hWep hWe_in hWe_noZ hWe_disj haXY haNe hWe_l hvS hvNotX hvNotY => by
      have haNe' : W_ext.first ≠ D.xs L ∧ W_ext.first ≠ D.xs Rf ∧ W_ext.first ≠ D.ys L ∧ W_ext.first ≠ D.ys Rf := by
        dsimp only [CrosscapOrthTransData.toFullView] at haNe
        simpa only [D.hpO_first, D.hpO_last] using haNe
      obtain ⟨J, hJp, hJlen, hJCI, hJin, ⟨uJ, huJ_in, hJh⟩, ⟨vJ, hvJ_out, hJt⟩⟩ :=
        escape_has_strip_jump_cc hS hCyl (by omega) hP D (L := L) (Rf := Rf)
          (by dsimp only [L]; omega) hLR (by dsimp only [Rf]; omega)
          ⟨hWep, hWe_in⟩ hWe_noZ hWe_disj haXY haNe' (hWe_l ▸ hvS) (hWe_l ▸ ⟨hvNotX, hvNotY⟩)
      obtain ⟨j₁, hj1_lo, hj1_hi, huJ_H1⟩ : ∃ j₁ : Fin w, L.1 ≤ j₁.1 ∧ j₁.1 < Rf.1 ∧ uJ ∈ D.innerHVerts j₁ := by
        rcases huJ_in with ⟨j, h1, h2, hj⟩ | ⟨hX, _⟩ | ⟨hY, _⟩
        · exact ⟨j, by omega, h2, hj⟩
        · exact ⟨L, le_rfl, hLR, Or.inr (Or.inl hX)⟩
        · exact ⟨L, le_rfl, hLR, Or.inr (Or.inr hY)⟩
      obtain ⟨j₂, hj2_out, hvJ_H2⟩ : ∃ j₂ : Fin w, (j₂.1 < L.1 ∨ Rf.1 ≤ j₂.1) ∧ vJ ∈ D.innerHVerts j₂ := by
        rcases hvJ_out with ⟨j, h1, hj⟩ | ⟨hX, _⟩ | ⟨hY, _⟩
        · exact ⟨j, by omega, hj⟩
        · exact ⟨Rf, Or.inr le_rfl, Or.inr (Or.inl hX)⟩
        · exact ⟨Rf, Or.inr le_rfl, Or.inr (Or.inr hY)⟩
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
      · have hj1_eq : j₁ = L := Fin.ext (by dsimp only [L] at *; omega)
        have hj2_eq : j₂ = ⟨L.1 - 1, by dsimp only [L]; omega⟩ := Fin.ext (by dsimp only [L] at *; omega)
        refine ⟨L, J, j₁, j₂, uJ, vJ, ⟨by dsimp [L]; omega, by dsimp [L]; omega⟩, hJp, hJlen,
          fun x hx => ⟨(hJCI x hx).1, (hJCI x hx).2.1, (hJCI x hx).2.2.1⟩, hJin,
          by rw [hj1_eq]; dsimp only [L]; omega, by rw [hj1_eq]; dsimp only [L]; omega,
          by rw [hj2_eq]; dsimp only [L]; omega, by rw [hj2_eq]; dsimp only [L]; omega,
          hJh, hJt, huJ_H1, hvJ_H2, Or.inr ?_, Or.inl (hj2_eq ▸ hvJ_H2)⟩
        rcases huJ_in with ⟨j, h1, _, hj⟩ | ⟨hX, hnot⟩ | ⟨hY, hnot⟩
        · exact (hdisj j L (fun h => by have := congrArg Fin.val h; omega) uJ hj (hj1_eq ▸ huJ_H1)).elim
        · exact ⟨Or.inl hX, hnot⟩
        · exact ⟨Or.inr ⟨rfl, hY⟩, hnot⟩
      · have hj1_eq : j₁ = ⟨Rf.1 - 1, by dsimp only [Rf]; omega⟩ := Fin.ext (by dsimp only [L, Rf] at *; omega)
        have hj2_eq : j₂ = Rf := Fin.ext (by omega)
        have hJr_p := ov_isSimplePath_reverse_list hJp
        have hJr_h : J.reverse.head? = some vJ := by rw [List.head?_reverse, hJt]
        have hJr_t : J.reverse.getLast? = some uJ := by rw [List.getLast?_reverse, hJh]
        refine ⟨Rf, J.reverse, j₂, j₁, vJ, uJ, ⟨by dsimp [Rf]; omega, by dsimp [Rf]; omega⟩, hJr_p, by simp; exact hJlen,
          fun x hx => let h := hJCI x (List.mem_reverse.mp hx); ⟨h.1, h.2.1, h.2.2.2⟩,
          fun x hx j => by
            obtain ⟨hxR, hxv, hxu⟩ := (ov_mem_pathInner_iff_list hJr_p.2.1 hJr_h hJr_t).mp hx
            exact hJin x ((ov_mem_pathInner_iff_list hJp.2.1 hJh hJt).mpr ⟨List.mem_reverse.mp hxR, hxu, hxv⟩) j,
          by rw [hj2_eq]; dsimp only [Rf]; omega, by rw [hj2_eq]; dsimp only [Rf]; omega,
          by rw [hj1_eq]; dsimp only [Rf]; omega, by rw [hj1_eq]; dsimp only [Rf]; omega,
          hJr_h, hJr_t, hvJ_H2, huJ_H1, Or.inr ?_, Or.inl (hj1_eq ▸ huJ_H1)⟩
        rcases hvJ_out with ⟨j, h1, hj⟩ | ⟨hX, hnot⟩ | ⟨hY, hnot⟩
        · exact (hdisj j Rf (fun h => by have := congrArg Fin.val h; omega) vJ hj (hj2_eq ▸ hvJ_H2)).elim
        · exact ⟨Or.inl hX, hnot⟩
        · exact ⟨Or.inr ⟨rfl, hY⟩, hnot⟩)

end

end Wall

end MinorDecomp
