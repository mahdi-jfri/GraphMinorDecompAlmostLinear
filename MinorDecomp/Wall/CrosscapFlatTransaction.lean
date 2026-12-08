module

public import MinorDecomp.Wall.CrosscapOrthTrans
public import MinorDecomp.Wall.CrosscapBlockSubtrans
import MinorDecomp.Wall.FlatTransDisj
import MinorDecomp.Wall.CrosscapFlatTransDisj
import MinorDecomp.Wall.CrosscapJumpElim
import MinorDecomp.Wall.CrosscapCrossedBlocks
import MinorDecomp.Wall.NonIsolatedHelpers
import MinorDecomp.Wall.CrosscapNonIsolated
import MinorDecomp.Wall.CrosscapNonFlat
import Mathlib.Data.List.GetD
import Mathlib.Data.List.OfFn
import MinorDecomp.Wram.FastArithHook

/-!
# `[GSW, Lemma 7.1]` for crosscap transactions: extracting a flat, isolated crosscap subtransaction

This file proves the crosscap counterpart of `[GSW, Lemma 7.1]` (`lemma:findflattransaction`,
`arXiv:2504.02532v1`), as invoked by **Lemma 10.6** (`lem:strip-cuts`, Section 10)
of M. Hajiaghayi and M. JafariRaviz, *Graph Minor Decomposition in Almost-Linear Time*
(version of November 27, 2026):

Given a valid `K_p`-minor-free (`p ≥ 5`) society `S` with a cylindrical rendition `R`, a nest
`C : Fin s → Cycle` of at least `p + 16` cycles around `R.center`, and an orthogonal crosscap
transaction `P` (with end segments `X, Y`) of order at least `97 * p ^ 3 * (w' + 40)` (`w' ≥ 2`),
there exist a deletion set `Z ⊆ CI_0.verts` with `|Z| < 8 * p ^ 3` and a consecutive `w'`-path
subtransaction `Q` in `deleteVertsSociety S Z` (with boundary sub-intervals `XQ ⊆ X`, `YQ ⊆ Y`) that
is a crosscap transaction, **isolated** in `deleteVertsSociety S Z`, and **flat** on the strip
boundary `XQ ++ YQ.reverse`.
-/

namespace MinorDecomp

namespace Wall

/-- Structured crossing witness for a single clean block in a crosscap transaction. -/
private structure CcBlockCrossData {S : Society} {R : Rendition} {T : TracedMap S R}
    {hR : R.IsRendition S} {arcChoice : Fin R.cells.length → Bool}
    {s : ℕ} {hs : 0 < s} {C : Fin s → Cycle} {hN : T.IsNest hR C}
    {P : Transaction} {X Y : List ℕ} {w : ℕ}
    (D : CrosscapOrthTransData T hR arcChoice hs hN P X Y w)
    (hr15 : 15 < s) (Z : Finset ℕ) (w' sk : ℕ) (hsk : sk + w' + 40 ≤ w)
    (Q : Transaction) (Lf Rf : Fin w) where
  topL : Fin w
  topR : Fin w
  botL : Fin w
  botR : Fin w
  X1 : List ℕ
  X2 : List ℕ
  htopL_lo : sk + 17 ≤ topL.1
  htop_lt : topL < topR
  htopR_hi : topR.1 ≤ sk + 20 + w' + 1
  hbotL_lo : sk + 17 ≤ botL.1
  hbot_lt : botL < botR
  hbotR_hi : botR.1 ≤ sk + 20 + w' + 1
  hX1p : IsSimplePath S.graph.adj X1
  hX1n : ∀ v ∈ X1, v < S.graph.n
  hX1CI : ∀ v ∈ X1, v ∈ (T.closedInnerSubgraph arcChoice (T.fullTrace hR (hN.grounded ⟨15, hr15⟩) (hN.avoids_center ⟨15, hr15⟩)) (C ⟨15, hr15⟩)).verts
  hX2p : IsSimplePath S.graph.adj X2
  hX2n : ∀ v ∈ X2, v < S.graph.n
  hX2CI : ∀ v ∈ X2, v ∈ (T.closedInnerSubgraph arcChoice (T.fullTrace hR (hN.grounded ⟨15, hr15⟩) (hN.avoids_center ⟨15, hr15⟩)) (C ⟨15, hr15⟩)).verts
  hXdisj : ∀ v ∈ X1, v ∉ X2
  hX1h : X1.head? = some ((D.pO topL).verts[D.xLo topL ⟨15, hr15⟩]'(by have := D.hxy_ord topL ⟨15, hr15⟩; omega))
  hX1t : X1.getLast? = some ((D.pO botR).verts[D.yHi botR ⟨15, hr15⟩]'(D.hxy_ord botR ⟨15, hr15⟩).2.2.2.2)
  hX2h : X2.head? = some ((D.pO topR).verts[D.xLo topR ⟨15, hr15⟩]'(by have := D.hxy_ord topR ⟨15, hr15⟩; omega))
  hX2t : X2.getLast? = some ((D.pO botL).verts[D.yHi botL ⟨15, hr15⟩]'(D.hxy_ord botL ⟨15, hr15⟩).2.2.2.2)
  hloc :
    (∃ (J : List ℕ) (j₁ j₂ : Fin w),
      IsSimplePath S.graph.adj J ∧ 2 ≤ J.length ∧
      (∀ v ∈ J, v ∈ (T.closedInnerSubgraph arcChoice (T.fullTrace hR (hN.grounded ⟨0, hs⟩) (hN.avoids_center ⟨0, hs⟩)) (C ⟨0, hs⟩)).verts ∧ v ∉ Z) ∧
      (∀ v ∈ pathInner J, ∀ j : Fin w, v ∉ D.innerHVerts j) ∧
      sk + 19 ≤ j₁.1 ∧ j₁.1 ≤ sk + 20 + w' ∧
      sk + 19 ≤ j₂.1 ∧ j₂.1 ≤ sk + 20 + w' ∧
      (∃ u ∈ D.innerHVerts j₁, J.head? = some u) ∧
      (∃ v ∈ D.innerHVerts j₂, J.getLast? = some v) ∧
      ∀ v, (v ∈ X1 ∨ v ∈ X2) →
        (∃ col : Fin w, sk + 19 ≤ col.1 ∧ col.1 ≤ sk + 20 + w' ∧
          (v ∈ (D.pO col).verts ∨ v ∈ D.innerHVerts col)) ∨
        v ∈ pathInner J) ∨
    (IsIsolatedTransaction (deleteVertsSociety S Z) Q (D.subBankX Lf Rf) (D.subBankY Lf Rf) ∧
     ∀ v, (v ∈ X1 ∨ v ∈ X2) →
      v ∈ (stripSubgraph (deleteVertsSociety S Z) Q (D.subBankX Lf Rf) (D.subBankY Lf Rf)).verts ∨
      (∃ col : Fin w, sk + 1 ≤ col.1 ∧ col.1 ≤ sk + w' + 37 ∧ v ∈ (D.pO col).verts) ∨
      (∃ (m : Fin 15),
        let r : Fin s := ⟨m.1 + 1, by omega⟩
        ∃ (t : ℕ) (ht : t < ((D.ringCyc r).verts.rotate (D.rot r)).length),
          ((D.ringCyc r).verts.rotate (D.rot r))[t]'ht = v ∧
          ((D.cLo r ⟨sk + 1, by omega⟩ ≤ t ∧ t ≤ D.cHi r ⟨sk + w' + 37, by omega⟩) ∨
           (D.cLo r ⟨w + (sk + 1), by omega⟩ ≤ t ∧
            t ≤ D.cHi r ⟨w + (sk + w' + 37), by omega⟩))))

public section

/-- **Fixed `[GSW, Lemma 7.1]` (`lemma:findflattransaction`, `arXiv:2504.02532v1`) for crosscap transactions:**
In a valid `K_p`-minor-free (`p ≥ 5`) society `S` with a cylindrical rendition `R`, a nest
`C : Fin s → Cycle` of at least `p + 16` cycles around `R.center`, and an orthogonal crosscap
transaction `P` (with end segments `X, Y`) of order at least `97 * p ^ 3 * (w' + 40)` (`w' ≥ 2`),
there exist a deletion set `Z ⊆ CI_0.verts` (`|Z| < 8 * p ^ 3`) and a consecutive `w'`-path
subtransaction `Q` in `deleteVertsSociety S Z` (with boundary sub-intervals `XQ ⊆ X`, `YQ ⊆ Y`) that
is a crosscap transaction, isolated in `deleteVertsSociety S Z`, and flat on `XQ ++ YQ.reverse`. -/
theorem find_flat_transaction_crosscap {S : Society} {R : Rendition} (T : TracedMap S R)
    (hS : S.IsValid) (hR : R.IsRendition S) (hCyl : R.IsCylindrical)
    (arcChoice : Fin R.cells.length → Bool)
    {s : ℕ} (hs : 0 < s) {C : Fin s → Cycle} (hN : T.IsNest hR C)
    {P : Transaction} {X Y : List ℕ}
    (hOT : IsOrthogonalCrosscapTransaction T hR arcChoice hs hN P X Y)
    {p w' : ℕ} (hp : 5 ≤ p) (hw' : 2 ≤ w') (hps : p + 16 ≤ s)
    (horder : 97 * p ^ 3 * (w' + 40) ≤ P.paths.length)
    (hnoKp : ¬ (completeGraph p).HasMinor S.graph) :
    let r0 : Fin s := ⟨0, hs⟩
    let CI0 := T.closedInnerSubgraph arcChoice (T.fullTrace hR (hN.grounded r0) (hN.avoids_center r0)) (C r0)
    ∃ (Z : Finset ℕ) (Q : Transaction) (XQ YQ : List ℕ),
      Z.card < 8 * p ^ 3 ∧
      (∀ z ∈ Z, z ∈ CI0.verts) ∧
      Q.paths.length = w' ∧
      (∀ q ∈ Q.paths, ∃ p₀ ∈ P.paths, q.verts = p₀.verts ∨ q.verts = p₀.verts.reverse) ∧
      XQ.Sublist X ∧ YQ.Sublist Y ∧
      IsCrosscapWithSegments (deleteVertsSociety S Z) Q XQ YQ ∧
      IsIsolatedTransaction (deleteVertsSociety S Z) Q XQ YQ ∧
      IsFlatTransaction (deleteVertsSociety S Z) Q XQ YQ.reverse := by
  classical
  intro r0 CI0
  let w := P.paths.length
  let D := CrosscapOrthTransData.build T hS hR hCyl arcChoice hs hN hOT
  obtain ⟨Z, 𝒴, starts, hZcard, _hYcard, hZ_CI0, hinner_noZ, hpO_noZ, hno_jumps, hstarts_hi, hstarts_sep, hstarts_clean⟩ :=
    D.jump_elim hS hCyl hp (by omega) (by omega) horder hnoKp
  let SZ := deleteVertsSociety S Z
  have hSZ_valid : SZ.IsValid := deleteVertsSociety_isValid hS Z
  have hr15 : 15 < s := by omega
  let c := (p - 3) * (p - 4) / 2
  have hc_lt : c < p ^ 3 := by
    have h1 : (p - 3) * (p - 4) ≤ p * p := Nat.mul_le_mul (by omega) (by omega)
    have h2 : p * p ≤ p * p * p := Nat.le_mul_of_pos_right _ (by omega)
    have h3 : p ^ 3 = p * p * p := by simp [pow_succ]
    have h4 : (p - 3) * (p - 4) / 2 < (p - 3) * (p - 4) := by
      have := Nat.mul_le_mul (show 2 ≤ p - 3 by omega) (show 1 ≤ p - 4 by omega); omega
    dsimp only [c]; omega
  let bIdx (k : Fin c) : Fin (p ^ 3) := ⟨k.1, by have := k.2; omega⟩
  let sk (k : Fin c) : ℕ := starts (bIdx k)
  have hsk_hi : ∀ k : Fin c, sk k + w' + 40 ≤ w := fun k => by
    have := hstarts_hi (bIdx k); dsimp only [sk] at *; omega
  have hsk_clean : ∀ (k : Fin c) (d : ℕ), d < w' + 40 → ∀ hlt : sk k + d < w, (⟨sk k + d, hlt⟩ : Fin w) ∉ 𝒴 :=
    fun k d hd hlt => hstarts_clean (bIdx k) d hd hlt
  have hsk_sep : ∀ k₁ k₂ : Fin c, k₁ < k₂ → sk k₁ + w' + 40 ≤ sk k₂ := fun k₁ k₂ hlt => by
    have := hstarts_sep (bIdx k₁) (bIdx k₂) (Fin.mk_lt_mk.mpr hlt); dsimp only [sk] at *; omega
  have hclean_range : ∀ (k : Fin c) (col : Fin w), sk k ≤ col.1 → col.1 < sk k + w' + 40 → col ∉ 𝒴 := fun k col h1 h2 => by
    have h := hsk_clean k (col.1 - sk k) (by omega) (by have := col.2; omega)
    have hfeq : (⟨sk k + (col.1 - sk k), by have := col.2; omega⟩ : Fin w) = col := Fin.ext (by dsimp; omega)
    exact hfeq ▸ h
  let Lf (k : Fin c) : Fin w := ⟨sk k + 20, by have := hsk_hi k; omega⟩
  let Rf (k : Fin c) : Fin w := ⟨sk k + 20 + w' - 1, by have := hsk_hi k; omega⟩
  have hLR_lt : ∀ k : Fin c, Lf k < Rf k := fun k => Fin.mk_lt_mk.mpr (by omega)
  have hblk_Q := fun k : Fin c =>
    D.block_subtransaction hS hOT.1 (Z := Z) (L := Lf k) (R_idx := Rf k)
      (by change sk k + 20 < sk k + 20 + w' - 1; omega)
      (fun j hj1 hj2 => hpO_noZ j (hclean_range k j
        (by change sk k + 20 ≤ j.1 at hj1; omega)
        (by change j.1 ≤ sk k + 20 + w' - 1 at hj2; omega)))
  let Qblk (k : Fin c) : Transaction := (hblk_Q k).choose
  have hQblk_len : ∀ k : Fin c, (Qblk k).paths.length = w' := fun k => by
    have h := (hblk_Q k).choose_spec.choose
    change (Qblk k).paths.length = (sk k + 20 + w' - 1) - (sk k + 20) + 1 at h; omega
  have hQblk_props : ∀ (k : Fin c) (t : Fin (Qblk k).paths.length),
      (Qblk k).paths[t].verts = (D.pO ⟨sk k + 20 + t.1, by have := hQblk_len k; have := hsk_hi k; have := t.2; omega⟩).verts ∧
      (Qblk k).paths[t].first = D.xs ⟨sk k + 20 + t.1, by have := hQblk_len k; have := hsk_hi k; have := t.2; omega⟩ ∧
      (Qblk k).paths[t].last = D.ys ⟨sk k + 20 + t.1, by have := hQblk_len k; have := hsk_hi k; have := t.2; omega⟩ := fun k t =>
    (hblk_Q k).choose_spec.choose_spec.1 t
  have hQblk_cc : ∀ k : Fin c, IsCrosscapWithSegments SZ (Qblk k) (D.subBankX (Lf k) (Rf k)) (D.subBankY (Lf k) (Rf k)) :=
    fun k => (hblk_Q k).choose_spec.choose_spec.2
  by_cases hgood : ∃ k : Fin c,
      IsIsolatedTransaction SZ (Qblk k) (D.subBankX (Lf k) (Rf k)) (D.subBankY (Lf k) (Rf k)) ∧
      IsFlatTransaction SZ (Qblk k) (D.subBankX (Lf k) (Rf k)) (D.subBankY (Lf k) (Rf k)).reverse
  · rcases hgood with ⟨k, hIso, hFlat⟩
    refine ⟨Z, Qblk k, D.subBankX (Lf k) (Rf k), D.subBankY (Lf k) (Rf k),
      hZcard, hZ_CI0, hQblk_len k, ?_, subSlice_sublist X _ _, subSlice_sublist Y _ _,
      hQblk_cc k, hIso, hFlat⟩
    intro q hq
    rcases List.mem_iff_getElem.mp hq with ⟨t, ht, rfl⟩
    let col : Fin w := ⟨sk k + 20 + t, by have := hQblk_len k; have := hsk_hi k; omega⟩
    have hqv : ((Qblk k).paths[t]'ht).verts = (D.pO col).verts := (hQblk_props k ⟨t, ht⟩).1
    refine ⟨P.paths[col.1]'(D.hw ▸ col.2), List.getElem_mem _, ?_⟩
    rcases D.hpO_eq col with heq | heq
    · left; exact hqv.trans (congrArg Path.verts heq)
    · right; exact hqv.trans (congrArg Path.verts heq)
  · push Not at hgood
    have hblk_ne : ∀ k : Fin c, Nonempty (CcBlockCrossData D hr15 Z w' (sk k) (hsk_hi k) (Qblk k) (Lf k) (Rf k)) := by
      intro k
      by_cases hIso : IsIsolatedTransaction SZ (Qblk k) (D.subBankX (Lf k) (Rf k)) (D.subBankY (Lf k) (Rf k))
      · obtain ⟨X1, X2, hX1p, hX1n, hX1CI, hX2p, hX2n, hX2CI, hXdisj, hX1h, hX1t, hX2h, hX2t, hloc⟩ :=
          D.non_flat_isolated_block_cross hS hCyl (by omega) hOT.1 hZ_CI0 hpO_noZ hw' (hsk_hi k) (hsk_clean k)
            (hQblk_len k) (hQblk_props k) (hQblk_cc k) hIso (hgood k hIso)
        exact ⟨⟨⟨sk k + 17, by have := hsk_hi k; omega⟩, ⟨sk k + 20 + w' + 1, by have := hsk_hi k; omega⟩,
          ⟨sk k + 17, by have := hsk_hi k; omega⟩, ⟨sk k + 20 + w' + 1, by have := hsk_hi k; omega⟩,
          X1, X2, le_rfl, Fin.mk_lt_mk.mpr (by omega), le_rfl,
          le_rfl, Fin.mk_lt_mk.mpr (by omega), le_rfl,
          hX1p, hX1n, hX1CI, hX2p, hX2n, hX2CI, hXdisj, hX1h, hX1t, hX2h, hX2t, Or.inr ⟨hIso, hloc⟩⟩⟩
      · obtain ⟨topL, topR, botL, botR, X1, X2, J, j₁, j₂, h1, h2, h3, h4, h5, h6,
            hX1p, hX1n, hX1CI, hX2p, hX2n, hX2CI, hXdisj, hX1h, hX1t, hX2h, hX2t,
            hJp, hJlen, hJCI, hJin, hj1a, hj1b, hj2a, hj2b, hJh, hJt, hloc⟩ :=
          D.non_isolated_block_cross hS hCyl hr15 hOT.1 hpO_noZ hno_jumps hw' (hsk_hi k) (hsk_clean k)
            (hQblk_len k) (hQblk_props k) (hQblk_cc k) hIso
        exact ⟨⟨topL, topR, botL, botR, X1, X2, by omega, h2, by omega, by omega, h5, by omega,
          hX1p, hX1n, hX1CI, hX2p, hX2n, hX2CI, hXdisj, hX1h, hX1t, hX2h, hX2t,
          Or.inl ⟨J, j₁, j₂, hJp, hJlen, hJCI, hJin, hj1a, hj1b, hj2a, hj2b, hJh, hJt, hloc⟩⟩⟩
    let blk (k : Fin c) : CcBlockCrossData D hr15 Z w' (sk k) (hsk_hi k) (Qblk k) (Lf k) (Rf k) :=
      Classical.choice (hblk_ne k)
    have hc1 : 1 ≤ c := by
      have := Nat.mul_le_mul (show 2 ≤ p - 3 by omega) (show 1 ≤ p - 4 by omega); dsimp only [c]; omega
    let sep : Fin (c + 1) → Fin w := fun j =>
      if h : j.1 = 0 then ⟨sk ⟨0, by omega⟩, by have := hsk_hi ⟨0, by omega⟩; omega⟩
      else ⟨sk ⟨j.1 - 1, by have := j.2; omega⟩ + w' + 39, by have := hsk_hi ⟨j.1 - 1, by have := j.2; omega⟩; omega⟩
    have hsep_clean : ∀ j : Fin (c + 1), sep j ∉ 𝒴 := by
      intro j; dsimp only [sep]; split_ifs with h
      · exact hsk_clean ⟨0, by omega⟩ 0 (by omega) _
      · exact hsk_clean ⟨j.1 - 1, by have := j.2; omega⟩ (w' + 39) (by omega) _
    have hsep_out : ∀ (k : Fin c) (j : Fin (c + 1)),
        (sep j).1 < sk k + 1 ∨ sk k + w' + 37 < (sep j).1 := by
      intro k j; dsimp only [sep]; split_ifs with h
      · left; dsimp only
        by_cases hk0 : k.1 = 0
        · have : sk ⟨0, by omega⟩ = sk k := congrArg sk (Fin.ext hk0.symm); omega
        · have := hsk_sep ⟨0, by omega⟩ k (Fin.mk_lt_mk.mpr (by omega)); omega
      · by_cases hjk : j.1 ≤ k.1
        · left; dsimp only
          have := hsk_sep ⟨j.1 - 1, by have := j.2; omega⟩ k (Fin.mk_lt_mk.mpr (by omega)); omega
        · right; dsimp only
          by_cases he : j.1 - 1 = k.1
          · have : sk ⟨j.1 - 1, by have := j.2; omega⟩ = sk k := congrArg sk (Fin.ext he); omega
          · have := hsk_sep k ⟨j.1 - 1, by have := j.2; omega⟩ (Fin.mk_lt_mk.mpr (by omega)); omega
    have hbdQ_eq : ∀ (k : Fin c) (v : ℕ),
        v ∈ boundaryPathsVerts (Qblk k) ↔ v ∈ (D.pO (Lf k)).verts ∨ v ∈ (D.pO (Rf k)).verts := by
      intro k v; unfold boundaryPathsVerts
      have hlenk := hQblk_len k
      have hQne : (Qblk k).paths ≠ [] := List.ne_nil_of_length_pos (by omega)
      have hhd : (Qblk k).paths.head? = some ((Qblk k).paths[0]'(by omega)) := by
        rw [List.head?_eq_some_head hQne, List.head_eq_getElem_zero]
      have htl : (Qblk k).paths.getLast? = some ((Qblk k).paths[(Qblk k).paths.length - 1]'(by omega)) := by
        rw [List.getLast?_eq_getLast_of_ne_nil hQne, List.getLast_eq_getElem]
      rw [hhd, htl]; simp only [Set.mem_ofPred_eq, Option.mem_def, Option.some.injEq, exists_eq_left']
      have h0 := (hQblk_props k ⟨0, by omega⟩).1; simp only [Fin.getElem_fin] at h0
      have hl := (hQblk_props k ⟨(Qblk k).paths.length - 1, by omega⟩).1; simp only [Fin.getElem_fin] at hl
      rw [h0, hl]
      have hL_eq : (⟨sk k + 20 + 0, by have := hsk_hi k; omega⟩ : Fin w) = Lf k := Fin.ext (by dsimp only [Lf])
      have hR_eq : (⟨sk k + 20 + ((Qblk k).paths.length - 1), by have := hsk_hi k; omega⟩ : Fin w) = Rf k :=
        Fin.ext (by dsimp only [Rf]; omega)
      rw [hL_eq, hR_eq]
    have hCr_noZ : ∀ (r : Fin s), 0 < r.1 → ∀ v ∈ (C r).verts, v ∉ Z := fun r hr v hv hvZ =>
      Set.disjoint_left.mp (T.lemma_10_3_part1 hR hCyl arcChoice hN (show r0 < r from Fin.mk_lt_mk.mpr hr)).1
        (hZ_CI0 v hvZ) (Or.inr hv)
    have hCI0_pO_H : ∀ (col : Fin w) (z : ℕ), z ∈ (D.pO col).verts → z ∈ CI0.verts → z ∈ D.innerHVerts col := by
      intro col z hzP hzCI0
      rcases List.mem_iff_getElem.mp hzP with ⟨idx, hidx, rfl⟩
      have h1 : D.xLo col r0 ≤ idx := by by_contra hlt; exact D.hxy_not_inner col r0 idx hidx (Or.inl (by omega)) hzCI0
      have h2 : idx ≤ D.yHi col r0 := by by_contra hgt; exact D.hxy_not_inner col r0 idx hidx (Or.inr (by omega)) hzCI0
      exact Or.inl ((pathSlice_verts_mem _ _ _).mpr ⟨idx, h1, h2, hidx, rfl⟩)
    -- Case 1 vs Case 2 disjointness helper
    have hcase1_vs_case2 : ∀ (c1 c2 : Fin c), c1 ≠ c2 → ∀ w₀,
        (∃ (J : List ℕ) (j₁ j₂ : Fin w),
          IsSimplePath S.graph.adj J ∧ 2 ≤ J.length ∧
          (∀ v ∈ J, v ∈ CI0.verts ∧ v ∉ Z) ∧
          (∀ v ∈ pathInner J, ∀ j : Fin w, v ∉ D.innerHVerts j) ∧
          sk c1 + 19 ≤ j₁.1 ∧ j₁.1 ≤ sk c1 + 20 + w' ∧
          sk c1 + 19 ≤ j₂.1 ∧ j₂.1 ≤ sk c1 + 20 + w' ∧
          (∃ u ∈ D.innerHVerts j₁, J.head? = some u) ∧
          (∃ v ∈ D.innerHVerts j₂, J.getLast? = some v) ∧
          ((∃ col : Fin w, sk c1 + 19 ≤ col.1 ∧ col.1 ≤ sk c1 + 20 + w' ∧
            (w₀ ∈ (D.pO col).verts ∨ w₀ ∈ D.innerHVerts col)) ∨ w₀ ∈ pathInner J)) →
        (IsIsolatedTransaction SZ (Qblk c2) (D.subBankX (Lf c2) (Rf c2)) (D.subBankY (Lf c2) (Rf c2)) ∧
         (w₀ ∈ (stripSubgraph SZ (Qblk c2) (D.subBankX (Lf c2) (Rf c2)) (D.subBankY (Lf c2) (Rf c2))).verts ∨
          (∃ col : Fin w, sk c2 + 1 ≤ col.1 ∧ col.1 ≤ sk c2 + w' + 37 ∧ w₀ ∈ (D.pO col).verts) ∨
          (∃ (m : Fin 15),
            let r : Fin s := ⟨m.1 + 1, by omega⟩
            ∃ (t : ℕ) (ht : t < ((D.ringCyc r).verts.rotate (D.rot r)).length),
              ((D.ringCyc r).verts.rotate (D.rot r))[t]'ht = w₀ ∧
              ((D.cLo r ⟨sk c2 + 1, by have := hsk_hi c2; omega⟩ ≤ t ∧ t ≤ D.cHi r ⟨sk c2 + w' + 37, by have := hsk_hi c2; omega⟩) ∨
               (D.cLo r ⟨w + (sk c2 + 1), by have := hsk_hi c2; omega⟩ ≤ t ∧ t ≤ D.cHi r ⟨w + (sk c2 + w' + 37), by have := hsk_hi c2; omega⟩))))) →
        False := by
      intro c1 c2 hne12 w₀ ⟨J, j₁, j₂, hJp, _, hJCI, hJin, hj1a, hj1b, hj2a, hj2b, ⟨uJ, huJ, hJh⟩, ⟨vJ, hvJ, hJt⟩, hw1⟩ ⟨hIso2, hw2⟩
      have hsep12 : sk c1 + w' + 40 ≤ sk c2 ∨ sk c2 + w' + 40 ≤ sk c1 :=
        (lt_or_gt_of_ne (Fin.val_ne_of_ne hne12)).elim (fun h => Or.inl (hsk_sep c1 c2 h)) (fun h => Or.inr (hsk_sep c2 c1 h))
      rcases hw1 with ⟨col1, hc1a, hc1b, hcol1_v⟩ | hwJ
      · have hcol1_c : col1 ∉ 𝒴 := hclean_range c1 col1 (by omega) (by omega)
        have hcol1_out2 : col1.1 < (Lf c2).1 ∨ (Rf c2).1 < col1.1 := by change col1.1 < sk c2 + 20 ∨ sk c2 + 20 + w' - 1 < col1.1; omega
        rcases hw2 with hwSt2 | ⟨col2, hc2a, hc2b, hcol2_v⟩ | ⟨m, t, ht, rfl, htr⟩
        · rcases hcol1_v with hP | hH
          · exact cc_ft_pO_out_strip D hS hOT.1 (le_of_lt (hLR_lt c2)) (hQblk_cc c2) hIso2 (hbdQ_eq c2) (hpO_noZ col1 hcol1_c) hcol1_out2 w₀ hP hwSt2
          · exact cc_ft_innerH_out_strip D hS hOT.1 (le_of_lt (hLR_lt c2)) (hQblk_cc c2) hIso2 (hbdQ_eq c2) (hpO_noZ col1 hcol1_c) (hinner_noZ col1 hcol1_c) hcol1_out2 w₀ hH hwSt2
        · have hne_c : col1 ≠ col2 := fun h => by have := congrArg Fin.val h; omega
          rcases hcol1_v with hP | hH
          · exact Set.disjoint_left.mp (D.hpO_disj col1 col2 hne_c) hP hcol2_v
          · exact (cc_ft_innerHVerts_disj_col D col1 col2 hne_c w₀ hH).1 hcol2_v
        · rcases hcol1_v with hP | hH
          · exact cc_ft_pO_disj_ringArc D ⟨m.1 + 1, by omega⟩ ⟨sk c2 + 1, by have := hsk_hi c2; omega⟩
              ⟨sk c2 + w' + 37, by have := hsk_hi c2; omega⟩ (by dsimp; omega) col1 (by dsimp only; omega) t ht htr hP
          · exact Set.disjoint_left.mp (T.lemma_10_3_part1 hR hCyl arcChoice hN (show r0 < ⟨m.1 + 1, by omega⟩ from Fin.mk_lt_mk.mpr (by omega))).1
              (cc_ft_innerHVerts_sub_CI0 D col1 _ hH) (Or.inr ((D.hringCyc_verts _ _).mp (List.mem_rotate.mp (List.getElem_mem ht))))
      · obtain ⟨hwJ_m, _, _⟩ := (ft_mem_pathInner_iff hJp.2.1 hJh hJt w₀).mp hwJ
        rcases hw2 with hwSt2 | ⟨col2, hc2a, hc2b, hcol2_v⟩ | ⟨m, t, ht, rfl, _⟩
        · rcases List.mem_iff_getElem.mp hwJ_m with ⟨i, hi, rfl⟩
          obtain ⟨Psub, hPsub_p, hPsub_h, hPsub_t, hPsub_m⟩ := ft_simplePath_walk_between hJp hi (List.length_pos_of_ne_nil hJp.1)
          have hPsub_mem : ∀ x ∈ Psub, x ∈ J := fun x hx => by rcases hPsub_m x hx with ⟨_, hk, _, _, rfl⟩; exact List.getElem_mem hk
          have h0eq : J[0]'(List.length_pos_of_ne_nil hJp.1) = uJ := by
            rw [List.head?_eq_some_head hJp.1, List.head_eq_getElem_zero] at hJh; exact Option.some.inj hJh
          obtain ⟨wk, hwk⟩ := ft_list_to_SZwalk hPsub_p (fun x hx => (hJCI x (hPsub_mem x hx)).2) hPsub_h (h0eq ▸ hPsub_t)
          have hj1_c : j₁ ∉ 𝒴 := hclean_range c1 j₁ (by omega) (by omega)
          have hj1_out2 : j₁.1 < (Lf c2).1 ∨ (Rf c2).1 < j₁.1 := by change j₁.1 < sk c2 + 20 ∨ sk c2 + 20 + w' - 1 < j₁.1; omega
          have hJ_no_bd : ∀ z ∈ J, z ∉ boundaryPathsVerts (Qblk c2) := by
            intro z hzJ hbd
            by_cases hzu : z = uJ
            · subst z
              rcases (hbdQ_eq c2 uJ).mp hbd with hL | hR'
              · exact (cc_ft_innerHVerts_disj_col D j₁ (Lf c2) (fun h => by have := congrArg Fin.val h; change j₁.1 = sk c2 + 20 at this; omega) uJ huJ).1 hL
              · exact (cc_ft_innerHVerts_disj_col D j₁ (Rf c2) (fun h => by have := congrArg Fin.val h; change j₁.1 = sk c2 + 20 + w' - 1 at this; omega) uJ huJ).1 hR'
            · by_cases hzv : z = vJ
              · subst z
                rcases (hbdQ_eq c2 vJ).mp hbd with hL | hR'
                · exact (cc_ft_innerHVerts_disj_col D j₂ (Lf c2) (fun h => by have := congrArg Fin.val h; change j₂.1 = sk c2 + 20 at this; omega) vJ hvJ).1 hL
                · exact (cc_ft_innerHVerts_disj_col D j₂ (Rf c2) (fun h => by have := congrArg Fin.val h; change j₂.1 = sk c2 + 20 + w' - 1 at this; omega) vJ hvJ).1 hR'
              · have hzin : z ∈ pathInner J := (ft_mem_pathInner_iff hJp.2.1 hJh hJt z).mpr ⟨hzJ, hzu, hzv⟩
                rcases (hbdQ_eq c2 z).mp hbd with hL | hR'
                · exact hJin z hzin (Lf c2) (hCI0_pO_H (Lf c2) z hL (hJCI z hzJ).1)
                · exact hJin z hzin (Rf c2) (hCI0_pO_H (Rf c2) z hR' (hJCI z hzJ).1)
          exact cc_ft_innerH_out_strip D hS hOT.1 (le_of_lt (hLR_lt c2)) (hQblk_cc c2) hIso2 (hbdQ_eq c2)
            (hpO_noZ j₁ hj1_c) (hinner_noZ j₁ hj1_c) hj1_out2 uJ huJ
            (isIsolatedTransaction_walk_stays_in hIso2 wk hwSt2 (fun z hz => hJ_no_bd z (hPsub_mem z (hwk z hz))))
        · exact hJin _ hwJ col2 (hCI0_pO_H col2 _ hcol2_v (hJCI _ hwJ_m).1)
        · exact Set.disjoint_left.mp (T.lemma_10_3_part1 hR hCyl arcChoice hN (show r0 < ⟨m.1 + 1, by omega⟩ from Fin.mk_lt_mk.mpr (by omega))).1
            (hJCI _ hwJ_m).1 (Or.inr ((D.hringCyc_verts _ _).mp (List.mem_rotate.mp (List.getElem_mem ht))))
    have hsep_lt_lo : ∀ k : Fin c, (sep ⟨k.1, by omega⟩).1 < sk k + 17 := fun k => by
      dsimp only [sep]; split_ifs with h0
      · dsimp only; have : sk ⟨0, by omega⟩ = sk k := congrArg sk (Fin.ext h0.symm); omega
      · dsimp only; have := hsk_sep ⟨k.1 - 1, by have := k.2; omega⟩ k (Fin.mk_lt_mk.mpr (by omega)); omega
    have hhi_lt_sep : ∀ k : Fin c, sk k + 20 + w' + 1 < (sep ⟨k.1 + 1, by omega⟩).1 := fun k => by
      dsimp only [sep]; rw [dite_eq_right (by omega)]; dsimp only
      have : sk ⟨k.1 + 1 - 1, by omega⟩ = sk k := congrArg sk (Fin.ext (Nat.add_sub_cancel k.1 1))
      omega
    -- Apply `D.not_crossedGrid_blocks` at `r₀ = 15`
    exact False.elim (D.not_crossedGrid_blocks hCyl hp (by omega : 15 + p < s) le_rfl hnoKp sep
      (fun k => (blk k).topL) (fun k => (blk k).topR) (fun k => (blk k).botL) (fun k => (blk k).botR)
      (fun k => ⟨Fin.lt_def.mpr (by have := hsep_lt_lo k; have := (blk k).htopL_lo; omega),
        (blk k).htop_lt,
        Fin.lt_def.mpr (by have := hhi_lt_sep k; have := (blk k).htopR_hi; omega)⟩)
      (fun k => ⟨Fin.lt_def.mpr (by have := hsep_lt_lo k; have := (blk k).hbotL_lo; omega),
        (blk k).hbot_lt,
        Fin.lt_def.mpr (by have := hhi_lt_sep k; have := (blk k).hbotR_hi; omega)⟩)
      (fun k => (blk k).X1) (fun k => (blk k).X2)
      (fun k => ⟨(blk k).hX1p, (blk k).hX1n⟩)
      (fun k => ⟨(blk k).hX2p, (blk k).hX2n⟩)
      (fun k => (blk k).hX1CI)
      (fun k => (blk k).hX2CI)
      (fun k => ⟨(blk k).hX1h, (blk k).hX1t⟩)
      (fun k => ⟨(blk k).hX2h, (blk k).hX2t⟩)
      (fun k => (blk k).hXdisj)
      -- Cross-block disjointness `hX_disj_blk`
      (by
        intro k₁ k₂ hne v hv1
        have hdisj_one : ∀ (a b : Fin c), a ≠ b → ∀ w₀, (w₀ ∈ (blk a).X1 ∨ w₀ ∈ (blk a).X2) → (w₀ ∈ (blk b).X1 ∨ w₀ ∈ (blk b).X2) → False := by
          intro a b hab w₀ hwa hwb
          have hsep_ab : sk a + w' + 40 ≤ sk b ∨ sk b + w' + 40 ≤ sk a :=
            (lt_or_gt_of_ne (Fin.val_ne_of_ne hab)).elim (fun h => Or.inl (hsk_sep a b h)) (fun h => Or.inr (hsk_sep b a h))
          rcases (blk a).hloc with hCa | ⟨hIsoA, hlocA⟩ <;>
          rcases (blk b).hloc with hCb | ⟨hIsoB, hlocB⟩
          · rcases hCa with ⟨Ja, ja1, ja2, hJap, _, hJaCI, hJain, hja1a, hja1b, _, _, ⟨ua, hua, hJah⟩, ⟨va, _, hJat⟩, hlocA⟩
            rcases hCb with ⟨Jb, jb1, jb2, hJbp, _, hJbCI, hJbin, _, _, hjb2a, hjb2b, ⟨ub, _, hJbh⟩, ⟨vb, hvb, hJbt⟩, hlocB⟩
            rcases hlocA w₀ hwa with ⟨ca, hca1, hca2, hca_v⟩ | hwJa <;>
            rcases hlocB w₀ hwb with ⟨cb, hcb1, hcb2, hcb_v⟩ | hwJb
            · have hne_c : ca ≠ cb := fun h => by have := congrArg Fin.val h; omega
              rcases hca_v with hPa | hHa <;> rcases hcb_v with hPb | hHb
              · exact Set.disjoint_left.mp (D.hpO_disj ca cb hne_c) hPa hPb
              · exact (cc_ft_innerHVerts_disj_col D cb ca hne_c.symm w₀ hHb).1 hPa
              · exact (cc_ft_innerHVerts_disj_col D ca cb hne_c w₀ hHa).1 hPb
              · exact (cc_ft_innerHVerts_disj_col D ca cb hne_c w₀ hHa).2 hHb
            · obtain ⟨hwJb_m, _, _⟩ := (ft_mem_pathInner_iff hJbp.2.1 hJbh hJbt w₀).mp hwJb
              rcases hca_v with hPa | hHa
              · exact hJbin w₀ hwJb ca (hCI0_pO_H ca w₀ hPa (hJbCI w₀ hwJb_m).1)
              · exact hJbin w₀ hwJb ca hHa
            · obtain ⟨hwJa_m, _, _⟩ := (ft_mem_pathInner_iff hJap.2.1 hJah hJat w₀).mp hwJa
              rcases hcb_v with hPb | hHb
              · exact hJain w₀ hwJa cb (hCI0_pO_H cb w₀ hPb (hJaCI w₀ hwJa_m).1)
              · exact hJain w₀ hwJa cb hHb
            · exact cc_ft_case1_splice_contra D hno_jumps hJap hJbp hJaCI hJbCI hJain hJbin hua hJah hJat hJbh hvb hJbt
                (by unfold SeqIndep; omega) (hclean_range a ja1 (by omega) (by omega)) hwJa hwJb
          · rcases hCa with ⟨J, j₁, j₂, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, hlocA⟩
            exact hcase1_vs_case2 a b hab w₀ ⟨J, j₁, j₂, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, hlocA w₀ hwa⟩ ⟨hIsoB, hlocB w₀ hwb⟩
          · rcases hCb with ⟨J, j₁, j₂, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, hlocB⟩
            exact hcase1_vs_case2 b a hab.symm w₀ ⟨J, j₁, j₂, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, hlocB w₀ hwb⟩ ⟨hIsoA, hlocA w₀ hwa⟩
          · rcases hlocA w₀ hwa with hwStA | ⟨ca, hca1, hca2, hca_v⟩ | ⟨ma, ta, hta, rfl, htra⟩ <;>
            rcases hlocB _ hwb with hwStB | ⟨cb, hcb1, hcb2, hcb_v⟩ | ⟨mb, tb, htb, heqb, htrb⟩
            · have hpaths_disj : ∀ P₁ ∈ (Qblk a).paths, ∀ P₂ ∈ (Qblk b).paths, Disjoint {v | v ∈ P₁.verts} {v | v ∈ P₂.verts} := by
                intro P₁ hP1 P₂ hP2
                rcases List.mem_iff_getElem.mp hP1 with ⟨t1, ht1, rfl⟩
                rcases List.mem_iff_getElem.mp hP2 with ⟨t2, ht2, rfl⟩
                have hp1 := (hQblk_props a ⟨t1, ht1⟩).1; simp only [Fin.getElem_fin] at hp1
                have hp2 := (hQblk_props b ⟨t2, ht2⟩).1; simp only [Fin.getElem_fin] at hp2
                rw [hp1, hp2]
                exact D.hpO_disj _ _ (fun h => by have := congrArg Fin.val h; dsimp at this; have := hQblk_len a; have := hQblk_len b; omega)
              have hbanks_disj := cc_ft_subBank_disj D hS hOT.1 (hLR_lt a) (hLR_lt b)
                (hsep_ab.elim (fun h => Or.inl (Fin.mk_lt_mk.mpr (by omega))) (fun h => Or.inr (Fin.mk_lt_mk.mpr (by omega))))
              exact Set.disjoint_left.mp (disjoint_stripSubgraphs_cc hSZ_valid (hQblk_cc a) (hQblk_cc b) hIsoA hIsoB hpaths_disj hbanks_disj) hwStA hwStB
            · exact cc_ft_pO_out_strip D hS hOT.1 (le_of_lt (hLR_lt a)) (hQblk_cc a) hIsoA (hbdQ_eq a)
                (hpO_noZ cb (hclean_range b cb (by omega) (by omega))) (by change cb.1 < sk a + 20 ∨ sk a + 20 + w' - 1 < cb.1; omega) w₀ hcb_v hwStA
            · exact cc_ft_ringArc_out_strip D hS hOT.1 (le_of_lt (hLR_lt a)) (hQblk_cc a) hIsoA (hbdQ_eq a)
                ⟨mb.1 + 1, by omega⟩ (hCr_noZ ⟨mb.1 + 1, by omega⟩ (by dsimp; omega))
                ⟨sk b + 1, by have := hsk_hi b; omega⟩ ⟨sk b + w' + 37, by have := hsk_hi b; omega⟩ (by dsimp; omega)
                (hpO_noZ _ (hsk_clean b 1 (by omega) _)) (by change sk b + w' + 37 < sk a + 20 ∨ sk a + 20 + w' - 1 < sk b + 1; omega) tb htb htrb (heqb ▸ hwStA)
            · exact cc_ft_pO_out_strip D hS hOT.1 (le_of_lt (hLR_lt b)) (hQblk_cc b) hIsoB (hbdQ_eq b)
                (hpO_noZ ca (hclean_range a ca (by omega) (by omega))) (by change ca.1 < sk b + 20 ∨ sk b + 20 + w' - 1 < ca.1; omega) w₀ hca_v hwStB
            · exact Set.disjoint_left.mp (D.hpO_disj ca cb (fun h => by have := congrArg Fin.val h; omega)) hca_v hcb_v
            · exact cc_ft_pO_disj_ringArc D ⟨mb.1 + 1, by omega⟩ ⟨sk b + 1, by have := hsk_hi b; omega⟩
                ⟨sk b + w' + 37, by have := hsk_hi b; omega⟩ (by dsimp; omega) ca (by dsimp; omega) tb htb htrb (heqb ▸ hca_v)
            · exact cc_ft_ringArc_out_strip D hS hOT.1 (le_of_lt (hLR_lt b)) (hQblk_cc b) hIsoB (hbdQ_eq b)
                ⟨ma.1 + 1, by omega⟩ (hCr_noZ ⟨ma.1 + 1, by omega⟩ (by dsimp; omega))
                ⟨sk a + 1, by have := hsk_hi a; omega⟩ ⟨sk a + w' + 37, by have := hsk_hi a; omega⟩ (by dsimp; omega)
                (hpO_noZ _ (hsk_clean a 1 (by omega) _)) (by change sk a + w' + 37 < sk b + 20 ∨ sk b + 20 + w' - 1 < sk a + 1; omega) ta hta htra hwStB
            · exact cc_ft_pO_disj_ringArc D ⟨ma.1 + 1, by omega⟩ ⟨sk a + 1, by have := hsk_hi a; omega⟩
                ⟨sk a + w' + 37, by have := hsk_hi a; omega⟩ (by dsimp; omega) cb (by dsimp; omega) ta hta htra hcb_v
            · have hm_eq : ma = mb := by
                by_contra hne_m
                have hc1 : ((D.ringCyc ⟨ma.1 + 1, by omega⟩).verts.rotate (D.rot ⟨ma.1 + 1, by omega⟩))[ta]'hta ∈ (C ⟨ma.1 + 1, by omega⟩).verts :=
                  (D.hringCyc_verts _ _).mp (List.mem_rotate.mp (List.getElem_mem hta))
                have hc2 : ((D.ringCyc ⟨ma.1 + 1, by omega⟩).verts.rotate (D.rot ⟨ma.1 + 1, by omega⟩))[ta]'hta ∈ (C ⟨mb.1 + 1, by omega⟩).verts :=
                  heqb ▸ (D.hringCyc_verts _ _).mp (List.mem_rotate.mp (List.getElem_mem htb))
                exact Set.disjoint_left.mp (hN.disjoint ⟨ma.1 + 1, by omega⟩ ⟨mb.1 + 1, by omega⟩
                  (fun h => hne_m (Fin.ext (by have := congrArg Fin.val h; dsimp only at this; omega)))) hc1 hc2
              subst hm_eq
              let r : Fin s := ⟨ma.1 + 1, by omega⟩
              have hnd : ((D.ringCyc r).verts.rotate (D.rot r)).Nodup := List.nodup_rotate.mpr (D.hringCyc_isCycle r).2.2.1
              have hteq : ta = tb := (hnd.getElem_inj_iff).mp heqb.symm
              rcases hsep_ab with hlt | hgt
              · have h1 := D.hc_strict r (show (⟨sk a + w' + 37, by have := hsk_hi a; omega⟩ : Fin (2 * w)) < ⟨sk b + 1, by have := hsk_hi b; omega⟩ from Fin.mk_lt_mk.mpr (by omega))
                have h1b := D.hc_strict r (show (⟨sk b + 1, by have := hsk_hi b; omega⟩ : Fin (2 * w)) < ⟨sk b + w' + 37, by have := hsk_hi b; omega⟩ from Fin.mk_lt_mk.mpr (by omega))
                have h2 := D.hc_strict r (show (⟨sk b + w' + 37, by have := hsk_hi b; omega⟩ : Fin (2 * w)) < ⟨w + (sk a + 1), by have := hsk_hi a; have := hsk_hi b; omega⟩ from Fin.mk_lt_mk.mpr (by have := hsk_hi b; omega))
                have h2b := D.hc_strict r (show (⟨w + (sk a + 1), by have := hsk_hi a; omega⟩ : Fin (2 * w)) < ⟨w + (sk a + w' + 37), by have := hsk_hi a; omega⟩ from Fin.mk_lt_mk.mpr (by omega))
                have h3 := D.hc_strict r (show (⟨w + (sk a + w' + 37), by have := hsk_hi a; omega⟩ : Fin (2 * w)) < ⟨w + (sk b + 1), by have := hsk_hi b; omega⟩ from Fin.mk_lt_mk.mpr (by omega))
                have := (D.hc_bounds r ⟨sk b + 1, by have := hsk_hi b; omega⟩).1
                have := (D.hc_bounds r ⟨sk b + w' + 37, by have := hsk_hi b; omega⟩).1
                have := (D.hc_bounds r ⟨w + (sk a + 1), by have := hsk_hi a; omega⟩).1
                have := (D.hc_bounds r ⟨w + (sk a + w' + 37), by have := hsk_hi a; omega⟩).1
                dsimp only [r, w] at *; omega
              · have h1 := D.hc_strict r (show (⟨sk b + w' + 37, by have := hsk_hi b; omega⟩ : Fin (2 * w)) < ⟨sk a + 1, by have := hsk_hi a; omega⟩ from Fin.mk_lt_mk.mpr (by omega))
                have h1b := D.hc_strict r (show (⟨sk a + 1, by have := hsk_hi a; omega⟩ : Fin (2 * w)) < ⟨sk a + w' + 37, by have := hsk_hi a; omega⟩ from Fin.mk_lt_mk.mpr (by omega))
                have h2 := D.hc_strict r (show (⟨sk a + w' + 37, by have := hsk_hi a; omega⟩ : Fin (2 * w)) < ⟨w + (sk b + 1), by have := hsk_hi a; have := hsk_hi b; omega⟩ from Fin.mk_lt_mk.mpr (by have := hsk_hi a; omega))
                have h2b := D.hc_strict r (show (⟨w + (sk b + 1), by have := hsk_hi b; omega⟩ : Fin (2 * w)) < ⟨w + (sk b + w' + 37), by have := hsk_hi b; omega⟩ from Fin.mk_lt_mk.mpr (by omega))
                have h3 := D.hc_strict r (show (⟨w + (sk b + w' + 37), by have := hsk_hi b; omega⟩ : Fin (2 * w)) < ⟨w + (sk a + 1), by have := hsk_hi a; omega⟩ from Fin.mk_lt_mk.mpr (by omega))
                have := (D.hc_bounds r ⟨sk a + 1, by have := hsk_hi a; omega⟩).1
                have := (D.hc_bounds r ⟨sk a + w' + 37, by have := hsk_hi a; omega⟩).1
                have := (D.hc_bounds r ⟨w + (sk b + 1), by have := hsk_hi b; omega⟩).1
                have := (D.hc_bounds r ⟨w + (sk b + w' + 37), by have := hsk_hi b; omega⟩).1
                dsimp only [r, w] at *; omega
        exact ⟨fun h => hdisj_one k₁ k₂ hne v hv1 (Or.inl h), fun h => hdisj_one k₁ k₂ hne v hv1 (Or.inr h)⟩)
      -- Disjointness from separator columns `hX_disj_sep`
      (by
        intro k j v hv hvSep
        have hout := hsep_out k j
        rcases (blk k).hloc with ⟨J, _, _, _, _, hJCI, hJin, _, _, _, _, ⟨_, _, _⟩, ⟨_, _, _⟩, hloc⟩ | ⟨hIso, hloc⟩
        · rcases hloc v hv with ⟨col, hc1, hc2, hcol_v⟩ | hvJ
          · have hne_c : col ≠ sep j := fun h => by have := congrArg Fin.val h; omega
            rcases hcol_v with hP | hH
            · exact Set.disjoint_left.mp (D.hpO_disj col (sep j) hne_c) hP hvSep
            · exact (cc_ft_innerHVerts_disj_col D col (sep j) hne_c v hH).1 hvSep
          · exact hJin v hvJ (sep j) (hCI0_pO_H (sep j) v hvSep (hJCI v (List.mem_of_mem_tail (List.mem_of_mem_dropLast hvJ))).1)
        · rcases hloc v hv with hvSt | ⟨col, hc1, hc2, hcol_v⟩ | ⟨m, t, ht, rfl, htr⟩
          · exact cc_ft_pO_out_strip D hS hOT.1 (le_of_lt (hLR_lt k)) (hQblk_cc k) hIso (hbdQ_eq k)
              (hpO_noZ (sep j) (hsep_clean j)) (by change (sep j).1 < sk k + 20 ∨ sk k + 20 + w' - 1 < (sep j).1; omega) v hvSep hvSt
          · exact Set.disjoint_left.mp (D.hpO_disj col (sep j) (fun h => by have := congrArg Fin.val h; omega)) hcol_v hvSep
          · exact cc_ft_pO_disj_ringArc D ⟨m.1 + 1, by omega⟩ ⟨sk k + 1, by have := hsk_hi k; omega⟩
              ⟨sk k + w' + 37, by have := hsk_hi k; omega⟩ (by dsimp; omega) (sep j) (by dsimp; exact hout) t ht htr hvSep))

end

end Wall

end MinorDecomp
