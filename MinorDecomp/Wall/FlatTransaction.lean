module

public import MinorDecomp.Wall.OrthTrans
public import MinorDecomp.Wall.BlockSubtrans
import MinorDecomp.Wall.FlatTransAlgoBlockExistence
import MinorDecomp.Wram.FastArithHook

/-!
# `[GSW, Lemma 7.1]`: extracting a flat, isolated planar subtransaction

This file proves the version of `[GSW, Lemma 7.1]` (`lemma:findflattransaction`,
`arXiv:2504.02532v1`), as invoked by **Lemma 10.6** (`lem:strip-cuts`, Section 10)
of M. Hajiaghayi and M. JafariRaviz, *Graph Minor Decomposition in Almost-Linear Time*
(version of November 27, 2026):

Given a valid `K_p`-minor-free (`p ≥ 5`) society `S` with a cylindrical rendition `R`, a nest
`C : Fin s → Cycle` of at least `p + 16` cycles around `R.center`, and an orthogonal planar
transaction `P` (with end segments `X, Y`) of order at least `97 * p ^ 3 * (w' + 40)` (`w' ≥ 2`),
there exist a deletion set `Z ⊆ CI_0.verts` with `|Z| < 8 * p ^ 3` and a consecutive `w'`-path
subtransaction `Q` in `deleteVertsSociety S Z` (with boundary sub-intervals `XQ ⊆ X`, `YQ ⊆ Y`)
that is isolated and flat in `deleteVertsSociety S Z`.
-/

namespace MinorDecomp

namespace Wall

public section

/-- **Fixed `[GSW, Lemma 7.1]` (`lemma:findflattransaction`, `arXiv:2504.02532v1`):**
In a valid `K_p`-minor-free (`p ≥ 5`) society `S` with a cylindrical rendition `R`, a nest
`C : Fin s → Cycle` of at least `p + 16` cycles around `R.center`, and an orthogonal planar
transaction `P` (with end segments `X, Y`) of order at least `97 * p ^ 3 * (w' + 40)` (`w' ≥ 2`),
there exist a deletion set `Z ⊆ CI_0.verts` (`|Z| < 8 * p ^ 3`) and a consecutive `w'`-path
subtransaction `Q` in `deleteVertsSociety S Z` (with boundary sub-intervals `XQ ⊆ X`, `YQ ⊆ Y`) that
is isolated and flat in `deleteVertsSociety S Z`. -/
theorem find_flat_transaction {S : Society} {R : Rendition} (T : TracedMap S R)
    (hS : S.IsValid) (hR : R.IsRendition S) (hCyl : R.IsCylindrical)
    (arcChoice : Fin R.cells.length → Bool)
    {s : ℕ} (hs : 0 < s) {C : Fin s → Cycle} (hN : T.IsNest hR C)
    {P : Transaction} {X Y : List ℕ}
    (hOT : IsOrthogonalPlanarTransaction T hR arcChoice hs hN P X Y)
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
      IsPlanarWithSegments (deleteVertsSociety S Z) Q XQ YQ ∧
      IsIsolatedTransaction (deleteVertsSociety S Z) Q XQ YQ ∧
      IsFlatTransaction (deleteVertsSociety S Z) Q XQ YQ := by
  classical
  intro r0 CI0
  let w := P.paths.length
  let D := OrthTransData.build T hS hR hCyl arcChoice hs hN hOT
  obtain ⟨Z, 𝒴, starts, hZcard, _hYcard, hZ_CI0, hinner_noZ, hpO_noZ, hno_jumps, hstarts_hi, hstarts_sep, hstarts_clean⟩ :=
    D.jump_elim hS hCyl hp (by omega) (by omega) horder hnoKp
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
  have hclean_range : ∀ (k : Fin c) (col : Fin w), sk k ≤ col.1 → col.1 < sk k + w' + 40 → col ∉ 𝒴 := fun k col h1 h2 => by
    have h := hstarts_clean (bIdx k) (col.1 - sk k) (by omega) (by dsimp only [sk] at h1 ⊢; have := col.2; omega)
    have hfeq : (⟨starts (bIdx k) + (col.1 - sk k), by dsimp only [sk] at h1 ⊢; have := col.2; omega⟩ : Fin w) = col :=
      Fin.ext (by dsimp only [sk] at h1 ⊢; omega)
    exact hfeq ▸ h
  let Lf (k : Fin c) : Fin w := ⟨sk k + 20, by have := hsk_hi k; omega⟩
  let Rf (k : Fin c) : Fin w := ⟨sk k + 20 + w' - 1, by have := hsk_hi k; omega⟩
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
  have hQblk_planar : ∀ k : Fin c,
      IsPlanarWithSegments (deleteVertsSociety S Z) (Qblk k) (D.subBankX (Lf k) (Rf k)) (D.subBankY (Lf k) (Rf k)) :=
    fun k => (hblk_Q k).choose_spec.choose_spec.2
  obtain ⟨k, hIso, hFlat⟩ :=
    D.exists_good_clean_block hS hCyl hOT hp hw' hps hnoKp Z 𝒴 starts hZ_CI0 hinner_noZ hpO_noZ
      hno_jumps hstarts_hi hstarts_sep hstarts_clean Qblk hQblk_len hQblk_props hQblk_planar
  refine ⟨Z, Qblk k, D.subBankX (Lf k) (Rf k), D.subBankY (Lf k) (Rf k),
    hZcard, hZ_CI0, hQblk_len k, ?_, subSlice_sublist X _ _, subSlice_sublist Y _ _,
    hQblk_planar k, hIso, hFlat⟩
  intro q hq
  rcases List.mem_iff_getElem.mp hq with ⟨t, ht, rfl⟩
  let col : Fin w := ⟨sk k + 20 + t, by have := hQblk_len k; have := hsk_hi k; omega⟩
  have hqv : ((Qblk k).paths[t]'ht).verts = (D.pO col).verts := (hQblk_props k ⟨t, ht⟩).1
  refine ⟨P.paths[col.1]'(D.hw ▸ col.2), List.getElem_mem _, ?_⟩
  rcases D.hpO_eq col with heq | heq
  · left; exact hqv.trans (congrArg Path.verts heq)
  · right; exact hqv.trans (congrArg Path.verts heq)

end

end Wall

end MinorDecomp
