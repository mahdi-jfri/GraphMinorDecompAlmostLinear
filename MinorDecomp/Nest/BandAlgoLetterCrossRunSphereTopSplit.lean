/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MinorDecomp.Nest.BandAlgoLetterCrossRunSphereTopFactsB
import MinorDecomp.Wram.FastArithHook

/-!
# Stage (d) Separation-Logic Splitting and Repacking Helpers (`BandAlgoLetterCrossRunSphereTopSplit`)

Pure separation-logic rearrangement lemmas used by `lcRunSphere_meets_main`
(`Nest/BandAlgoLetterCrossRunSphereTop.lean`), kept in a standalone module with
`attribute [local irreducible]` on the stage functions so `lcRunSphere_meets_main` never unfolds
`letterCross*Det` or large table definitions during `sep_step`:

1. `lcRunSph_split_hdr`, `lcRunSph_split_init`, `lcRunSph_split_prep`, `lcRunSph_split_chords`,
   `lcRunSph_split_map`, `lcRunSph_split_levels`, `lcRunSph_split_desc`: exact `Assn` equalities
   peeling each call's read-only assertion from the Stage (a)–(c) inputs and prior Stage (d)
   outputs.
2. `lcRunSph_repack_tabs`: combines the written 75-word descriptor and all Stage (d) output
   buffers into `lcRunSphereTabs idx st (lcRunSphereBuildPtrs hp idx.n nG mG S) * Assn.gc`.
-/

namespace MinorDecomp

open WordRAM WordRAM.Sep WordRAM.Std MinorDecomp.Nest MinorDecomp.Wall MinorDecomp.Wram

/-! ## 1. Polymorphic `Assn`-Variable Rearrangement Helpers -/

section AssnRearrange

private lemma drop_right_gc {K D : Assn} (hD : D.NoDebt) : K * D ≤ K * Assn.gc :=
  Assn.mul_le_mul_of_le le_rfl hD

private lemma gc_combine {A B C D : Assn} (h1 : A ≤ C * Assn.gc) (h2 : B ≤ D * Assn.gc) :
    A * B ≤ (C * D) * Assn.gc := by
  calc A * B ≤ (C * Assn.gc) * (D * Assn.gc) := Assn.mul_le_mul_of_le h1 h2
    _ = (C * D) * (Assn.gc * Assn.gc) := by ac_rfl
    _ = (C * D) * Assn.gc := by rw [Assn.gc_mul_gc]

private lemma split_input_cyl {a1 a2 a3 : Assn} :
    ∃ R, a1 * a2 * a3 = a1 * R :=
  ⟨a2 * a3, by ac_rfl⟩

private lemma split_crop_hdr {a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19
    a20 a21 a22 a23 a24 a25 a26 a27 : Assn} :
    ∃ R, a1 * a2 * a3 * a4 * a5 * a6 * a7 * a8 * a9 * a10 * a11 * a12 * a13 * a14 * a15 * a16 *
      a17 * a18 * a19 * a20 * a21 * a22 * a23 * a24 * a25 * a26 * a27 =
      (a1 * a26) * R :=
  ⟨a2 * a3 * a4 * a5 * a6 * a7 * a8 * a9 * a10 * a11 * a12 * a13 * a14 * a15 * a16 *
    a17 * a18 * a19 * a20 * a21 * a22 * a23 * a24 * a25 * a27, by ac_rfl⟩

private lemma split_crop_desc {a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19
    a20 a21 a22 a23 a24 a25 a26 a27 : Assn} :
    ∃ R, a1 * a2 * a3 * a4 * a5 * a6 * a7 * a8 * a9 * a10 * a11 * a12 * a13 * a14 * a15 * a16 *
      a17 * a18 * a19 * a20 * a21 * a22 * a23 * a24 * a25 * a26 * a27 =
      a1 * R :=
  ⟨a2 * a3 * a4 * a5 * a6 * a7 * a8 * a9 * a10 * a11 * a12 * a13 * a14 * a15 * a16 *
    a17 * a18 * a19 * a20 * a21 * a22 * a23 * a24 * a25 * a26 * a27, by ac_rfl⟩

private lemma split_crop_prep {a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19
    a20 a21 a22 a23 a24 a25 a26 a27 : Assn} :
    ∃ R, a1 * a2 * a3 * a4 * a5 * a6 * a7 * a8 * a9 * a10 * a11 * a12 * a13 * a14 * a15 * a16 *
      a17 * a18 * a19 * a20 * a21 * a22 * a23 * a24 * a25 * a26 * a27 =
      (a1 * a2 * a15 * a16) * R :=
  ⟨a3 * a4 * a5 * a6 * a7 * a8 * a9 * a10 * a11 * a12 * a13 * a14 *
    a17 * a18 * a19 * a20 * a21 * a22 * a23 * a24 * a25 * a26 * a27, by ac_rfl⟩

private lemma split_crop_chords {a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19
    a20 a21 a22 a23 a24 a25 a26 a27 : Assn} :
    ∃ R, a1 * a2 * a3 * a4 * a5 * a6 * a7 * a8 * a9 * a10 * a11 * a12 * a13 * a14 * a15 * a16 *
      a17 * a18 * a19 * a20 * a21 * a22 * a23 * a24 * a25 * a26 * a27 =
      (a1 * a2) * R :=
  ⟨a3 * a4 * a5 * a6 * a7 * a8 * a9 * a10 * a11 * a12 * a13 * a14 * a15 * a16 *
    a17 * a18 * a19 * a20 * a21 * a22 * a23 * a24 * a25 * a26 * a27, by ac_rfl⟩

private lemma split_crop_map {a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19
    a20 a21 a22 a23 a24 a25 a26 a27 : Assn} :
    ∃ R, a1 * a2 * a3 * a4 * a5 * a6 * a7 * a8 * a9 * a10 * a11 * a12 * a13 * a14 * a15 * a16 *
      a17 * a18 * a19 * a20 * a21 * a22 * a23 * a24 * a25 * a26 * a27 =
      (a1 * a9 * a11 * a12 * a13 * a14 * a15 * a16) * R :=
  ⟨a2 * a3 * a4 * a5 * a6 * a7 * a8 * a10 *
    a17 * a18 * a19 * a20 * a21 * a22 * a23 * a24 * a25 * a26 * a27, by ac_rfl⟩

private lemma split_crop_levels {a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19
    a20 a21 a22 a23 a24 a25 a26 a27 : Assn} :
    ∃ R, a1 * a2 * a3 * a4 * a5 * a6 * a7 * a8 * a9 * a10 * a11 * a12 * a13 * a14 * a15 * a16 *
      a17 * a18 * a19 * a20 * a21 * a22 * a23 * a24 * a25 * a26 * a27 =
      (a1 * a22 * a23) * R :=
  ⟨a2 * a3 * a4 * a5 * a6 * a7 * a8 * a9 * a10 * a11 * a12 * a13 * a14 * a15 * a16 *
    a17 * a18 * a19 * a20 * a21 * a24 * a25 * a26 * a27, by ac_rfl⟩

private lemma split_rect_desc {a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19
    a20 a21 a22 a23 : Assn} :
    ∃ R, a1 * a2 * a3 * a4 * a5 * a6 * a7 * a8 * a9 * a10 * a11 * a12 * a13 * a14 * a15 * a16 *
      a17 * a18 * a19 * a20 * a21 * a22 * a23 =
      a1 * R :=
  ⟨a2 * a3 * a4 * a5 * a6 * a7 * a8 * a9 * a10 * a11 * a12 * a13 * a14 * a15 * a16 *
    a17 * a18 * a19 * a20 * a21 * a22 * a23, by ac_rfl⟩

private lemma split_rect_prep {a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19
    a20 a21 a22 a23 : Assn} :
    ∃ R, a1 * a2 * a3 * a4 * a5 * a6 * a7 * a8 * a9 * a10 * a11 * a12 * a13 * a14 * a15 * a16 *
      a17 * a18 * a19 * a20 * a21 * a22 * a23 =
      (a1 * a5 * a16 * a17) * R :=
  ⟨a2 * a3 * a4 * a6 * a7 * a8 * a9 * a10 * a11 * a12 * a13 * a14 * a15 *
    a18 * a19 * a20 * a21 * a22 * a23, by ac_rfl⟩

private lemma split_rect_chords {a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19
    a20 a21 a22 a23 : Assn} :
    ∃ R, a1 * a2 * a3 * a4 * a5 * a6 * a7 * a8 * a9 * a10 * a11 * a12 * a13 * a14 * a15 * a16 *
      a17 * a18 * a19 * a20 * a21 * a22 * a23 =
      (a1 * a4 * a5 * a20 * a21 * a22 * a23) * R :=
  ⟨a2 * a3 * a6 * a7 * a8 * a9 * a10 * a11 * a12 * a13 * a14 * a15 * a16 * a17 * a18 * a19, by ac_rfl⟩

private lemma split_rect_map {a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19
    a20 a21 a22 a23 : Assn} :
    ∃ R, a1 * a2 * a3 * a4 * a5 * a6 * a7 * a8 * a9 * a10 * a11 * a12 * a13 * a14 * a15 * a16 *
      a17 * a18 * a19 * a20 * a21 * a22 * a23 =
      (a1 * a10 * a12 * a13 * a14 * a15 * a16 * a17) * R :=
  ⟨a2 * a3 * a4 * a5 * a6 * a7 * a8 * a9 * a11 * a18 * a19 * a20 * a21 * a22 * a23, by ac_rfl⟩

private lemma split_rect_levels {a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19
    a20 a21 a22 a23 : Assn} :
    ∃ R, a1 * a2 * a3 * a4 * a5 * a6 * a7 * a8 * a9 * a10 * a11 * a12 * a13 * a14 * a15 * a16 *
      a17 * a18 * a19 * a20 * a21 * a22 * a23 =
      (a1 * a4 * a5) * R :=
  ⟨a2 * a3 * a6 * a7 * a8 * a9 * a10 * a11 * a12 * a13 * a14 * a15 * a16 * a17 * a18 * a19 *
    a20 * a21 * a22 * a23, by ac_rfl⟩

private lemma split_ref_desc {a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 : Assn} :
    ∃ R, a1 * a2 * a3 * a4 * a5 * a6 * a7 * a8 * a9 * a10 * a11 * a12 * a13 * a14 * a15 =
      a1 * R :=
  ⟨a2 * a3 * a4 * a5 * a6 * a7 * a8 * a9 * a10 * a11 * a12 * a13 * a14 * a15, by ac_rfl⟩

private lemma split_ref_prep {a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 : Assn} :
    ∃ R, a1 * a2 * a3 * a4 * a5 * a6 * a7 * a8 * a9 * a10 * a11 * a12 * a13 * a14 * a15 =
      (a1 * a5 * a12) * R :=
  ⟨a2 * a3 * a4 * a6 * a7 * a8 * a9 * a10 * a11 * a13 * a14 * a15, by ac_rfl⟩

private lemma split_ref_chords {a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 : Assn} :
    ∃ R, a1 * a2 * a3 * a4 * a5 * a6 * a7 * a8 * a9 * a10 * a11 * a12 * a13 * a14 * a15 =
      (a1 * a8 * a2 * a3 * a4 * a5 * a15 * a9 * a10 * a11 * a12) * R :=
  ⟨a6 * a7 * a13 * a14, by ac_rfl⟩

private lemma split_ref_map {a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 : Assn} :
    ∃ R, a1 * a2 * a3 * a4 * a5 * a6 * a7 * a8 * a9 * a10 * a11 * a12 * a13 * a14 * a15 =
      (a1 * a6 * a7 * a8 * a13 * a14 * a15) * R :=
  ⟨a2 * a3 * a4 * a5 * a9 * a10 * a11 * a12, by ac_rfl⟩

private lemma split_prep_levels {a1 a2 a3 a4 a5 a6 : Assn} :
    ∃ R, a1 * a2 * a3 * a4 * a5 * a6 = a6 * R :=
  ⟨a1 * a2 * a3 * a4 * a5, by ac_rfl⟩

private lemma split_piece_post {a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 : Assn} :
    ∃ R, a1 * a2 * a3 *
        (a4 * a5 * a6 * a7 * a8 * a9 * a10 * a11 * a12 * a13 * a14 * a15 * a16 * a17 * a18) =
      (a7 * a10 * a11 * a13 * a15 * a17 * a3) * R :=
  ⟨a1 * a2 * a4 * a5 * a6 * a8 * a9 * a12 * a14 * a16 * a18, by ac_rfl⟩

private lemma keep_piece_gc {a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 : Assn}
    (hd : (a1 * a3 * a5 * a6 * a7 * a8 * a9 * a10 * a11 * a12 * a13 * a14 * a15 * a16 * a17 * a18).NoDebt) :
    a1 * a2 * a3 *
      (a4 * a5 * a6 * a7 * a8 * a9 * a10 * a11 * a12 * a13 * a14 * a15 * a16 * a17 * a18) ≤
    (a4 * a2) * Assn.gc := by
  calc _ = (a4 * a2) *
          (a1 * a3 * a5 * a6 * a7 * a8 * a9 * a10 * a11 * a12 * a13 * a14 * a15 * a16 * a17 * a18) := by
          ac_rfl
    _ ≤ (a4 * a2) * Assn.gc := drop_right_gc hd

private lemma split_ringOut_map {a1 a2 a3 a4 a5 a6 a7 : Assn} :
    ∃ R, a1 * a2 * a3 * a4 * a5 * a6 * a7 = (a3 * a4 * a5 * a7) * R :=
  ⟨a1 * a2 * a6, by ac_rfl⟩

private lemma split_map_levels {m0 m1 m2 m3 m4 c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12 c13 : Assn} :
    ∃ R, m0 * m1 * m2 * m3 * m4 *
        (c0 * c1 * c2 * c3 * c4 * c5 * c6 * c7 * c8 * c9 * c10 * c11 * c12 * c13) =
      (m0 * m1 * m2 * m3 * m4 * c0 * c1 * c2 * c7 * c8 * c9 * c10 * c11 * c13) * R :=
  ⟨c3 * c4 * c5 * c6 * c12, by ac_rfl⟩

private lemma split_map_desc {m0 m1 m2 m3 m4 c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12 c13 : Assn} :
    ∃ R, m0 * m1 * m2 * m3 * m4 *
        (c0 * c1 * c2 * c3 * c4 * c5 * c6 * c7 * c8 * c9 * c10 * c11 * c12 * c13) =
      (m0 * c0) * R :=
  ⟨m1 * m2 * m3 * m4 * c1 * c2 * c3 * c4 * c5 * c6 * c7 * c8 * c9 * c10 * c11 * c12 * c13, by ac_rfl⟩

private lemma keep_map_gc {m0 m1 m2 m3 m4 c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12 c13 : Assn}
    (h0 : m0.NoDebt) (hc0 : c0.NoDebt) :
    m0 * m1 * m2 * m3 * m4 *
      (c0 * c1 * c2 * c3 * c4 * c5 * c6 * c7 * c8 * c9 * c10 * c11 * c12 * c13) ≤
    (m1 * m2 * m3 * m4 * c1 * c2 * c3 * c4 * c5 * c6 * c7 * c8 * c9 * c10 * c11 * c12 * c13) * Assn.gc := by
  calc _ = (m1 * m2 * m3 * m4 * c1 * c2 * c3 * c4 * c5 * c6 * c7 * c8 * c9 * c10 * c11 * c12 * c13) *
          (m0 * c0) := by ac_rfl
    _ ≤ _ := drop_right_gc (h0.mul hc0)

private lemma split_levels_desc {l0 l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 : Assn} :
    ∃ R, l0 * l1 * l2 * l3 * l4 * l5 * l6 * l7 * l8 * l9 * l10 * l11 = l0 * R :=
  ⟨l1 * l2 * l3 * l4 * l5 * l6 * l7 * l8 * l9 * l10 * l11, by ac_rfl⟩

private lemma keep_levels_gc {l0 l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 : Assn} (hl0 : l0.NoDebt) :
    l0 * l1 * l2 * l3 * l4 * l5 * l6 * l7 * l8 * l9 * l10 * l11 ≤
    (l1 * l2 * l3 * l4 * l5 * l6 * l7 * l8 * l9 * l10 * l11) * Assn.gc := by
  calc _ = (l1 * l2 * l3 * l4 * l5 * l6 * l7 * l8 * l9 * l10 * l11) * l0 := by ac_rfl
    _ ≤ _ := drop_right_gc hl0

private lemma split_piece_meta {a1 a2 a3 a4 : Assn} :
    ∃ R, a1 * a2 * a3 * a4 = a3 * R :=
  ⟨a1 * a2 * a4, by ac_rfl⟩

private lemma split_chords_map_aux {a1 a2 a3 a4 a5 a6 a7 p0 r0 p1 r1 p2 r2 p3 r3 ro rRO : Assn} :
    ∃ R, a1 * a2 * a3 * a4 * a5 * a6 * a7 * (p0 * r0) * (p1 * r1) * (p2 * r2) * (p3 * r3) * (ro * rRO) =
      (ro * p0 * p1 * p2 * p3) * R :=
  ⟨a1 * a2 * a3 * a4 * a5 * a6 * a7 * r0 * r1 * r2 * r3 * rRO, by ac_rfl⟩

private lemma split_chords_desc_aux {a1 a2 a3 a4 a5 a6 a7 p0 r0 p1 r1 p2 r2 p3 r3 ro : Assn} :
    ∃ R, a1 * a2 * a3 * a4 * a5 * a6 * a7 * (p0 * r0) * (p1 * r1) * (p2 * r2) * (p3 * r3) * ro =
      (a7 * p0 * p1 * p2 * p3) * R :=
  ⟨a1 * a2 * a3 * a4 * a5 * a6 * r0 * r1 * r2 * r3 * ro, by ac_rfl⟩

end AssnRearrange

private lemma split_map_combine
    {crD crF crRest rcD rcF rcRest rfD rfA rfR chAll rCr rRc rRf rCh : Assn} :
    ((crD * (crF * crRest)) * rCr) *
    ((rcD * (rcF * rcRest)) * rRc) *
    ((rfD * (rfA * rfR)) * rRf) *
    (chAll * rCh) =
    (crD * rcD * rfD * crF * rfA * crRest * rcF * rfR * rcRest * chAll) *
      (rCr * rRc * rRf * rCh) := by
  ac_rfl

private lemma split_desc_combine {c1 c2 c3 c4 r1 r2 r3 r4 : Assn} :
    (c1 * r1) * (c2 * r2) * (c3 * r3) * (c4 * r4) =
      (c1 * c2 * c3 * c4) * (r1 * r2 * r3 * r4) := by
  ac_rfl

private lemma split_levels_combine {c1 crD crXY rcD rcSR c4 c5 r1 r2 r3 r4 r5 : Assn} :
    (c1 * r1) * ((crD * crXY) * r2) * ((rcD * rcSR) * r3) * (c4 * r4) * (c5 * r5) =
      (c1 * crD * rcD * crXY * rcSR * c4 * c5) * (r1 * r2 * r3 * r4 * r5) := by
  ac_rfl

private lemma lcRunSph_piece_tgt_use (idx : Lemma107Idx) (st : LetterCrossStripOut)
    (hMA : (letterCrossCropDet idx).hole_out < (letterCrossRefineDet (letterCrossCropDet idx)
      (letterCrossRectDet idx (letterCrossCropDet idx) st)).M_A.F)
    (hMR : (letterCrossRectDet idx (letterCrossCropDet idx) st).f_rect <
      (letterCrossRefineDet (letterCrossCropDet idx)
        (letterCrossRectDet idx (letterCrossCropDet idx) st)).M_R.F) :
    let rc2 := letterCrossRectDet idx (letterCrossCropDet idx) st
    let x := lcRunSphBuildChordsIn idx st hMA hMR
    (twoPiecesADerived (buildChordPiecesTwoA x)).2.2.2.2.1.target = rc2.xR ∧
    (twoPiecesADerived (buildChordPiecesTwoA x)).2.2.2.2.1.useT1 = 0 ∧
    (twoPiecesRDerived (buildChordPiecesTwoR x)).2.1.target = rc2.y1 ∧
    (twoPiecesRDerived (buildChordPiecesTwoR x)).2.1.useT1 = 0 ∧
    (twoPiecesADerived (buildChordPiecesTwoA x)).2.2.2.2.2.target = rc2.x1 ∧
    (twoPiecesADerived (buildChordPiecesTwoA x)).2.2.2.2.2.useT1 = 1 ∧
    (twoPiecesRDerived (buildChordPiecesTwoR x)).2.2.target = rc2.yR ∧
    (twoPiecesRDerived (buildChordPiecesTwoR x)).2.2.useT1 = 1 :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-! ## 2. Concrete Stage (d) Split and Repack Lemmas -/

section SplitLemmas

attribute [local irreducible] letterCrossCropDet letterCrossRectDet letterCrossRefineDet
  letterCrossSphereDet lcRunSphChordTab lcRunSphereSize lcRunStageSize
  lcRunSphereSpace lcRunSphereCost lcRunSphereTotalSpace lcRunRing4B4 letterPasteRingDet
  lcRunCropDesc lcRunRectDesc lcRunRefineDesc lcRunSphereDesc
  lcNodeMaskDet lcEdgeCellTabDet lcRefineChordTabDet lcRunTxPathOffs markListMask
  mapT0Table mapT1Table mapT2Table nodeMapLabEnc csrListOffs
  twoPiecesADerived twoPiecesRDerived runRing4Input lcCrossRing4Corners lcCrossRing4Edges
  lcRing4Idx8 lcRing4B4 lcBuildChordPiece tracePathDet

private lemma lcRunSph_piece_out_eq {x : TracePeelChordInput} {pPiece : ℕ} {b : PieceBufPtrs}
    {ch : LetterCrossChordDet} {tgt u g : ℕ}
    (hTgt : x.target = tgt) (hUse : x.useT1 = u)
    (hch : lcBuildChordPiece x.M x.f x.Ω
      (tracePathDet x.P (fun v => decide (x.isNodeTab.getD v 0 ≠ 0))
        (fun e => x.edgeCellTab.getD e 0) (chordLookup10 x.chordTab)).1
      (tracePathDet x.P (fun v => decide (x.isNodeTab.getD v 0 ≠ 0))
        (fun e => x.edgeCellTab.getD e 0) (chordLookup10 x.chordTab)).2 = ch)
    (hPhi : (tracePathDet x.P (fun v => decide (x.isNodeTab.getD v 0 ≠ 0))
        (fun e => x.edgeCellTab.getD e 0) (chordLookup10 x.chordTab)).1 = ch.Φ)
    (hNds : (tracePathDet x.P (fun v => decide (x.isNodeTab.getD v 0 ≠ 0))
        (fun e => x.edgeCellTab.getD e 0) (chordLookup10 x.chordTab)).2 = ch.nds)
    (hg : (if h : ch.bdry < ch.piece.F then
        lcGlueFlagVal ch.piece ⟨ch.bdry, h⟩ ch.piece.F tgt u else 0) = g)
    (hMeta : lcPieceMeta x = [ch.i1, ch.i2, ch.piece.F, ch.bdry, g, ch.nds.length]) :
    ∃ R, lcPieceBufOwnPost x pPiece b =
      (Assn.list b.pTank ch.side * Assn.list b.pOTN ch.otn *
       Assn.list b.pNT0 (mapT0Table ch.piece.toMap) *
       Assn.list b.pNT1 (mapT1Table ch.piece.toMap) *
       Assn.list b.pNT2 (mapT2Table ch.piece.toMap) *
       Assn.list b.pNLab (nodeMapLabEnc ch.piece) *
       Assn.list b.pMeta (lcPieceMeta x)) * R := by
  unfold lcPieceBufOwnPost lcPieceBufRestPost
  dsimp only
  rw [hTgt, hUse, hch, hPhi, hNds, hg, ← hMeta]
  exact split_piece_post

private lemma lcRunSph_piece_meta_eq {x : TracePeelChordInput} {pPiece : ℕ} {b : PieceBufPtrs}
    {ch : LetterCrossChordDet} {tgt u g : ℕ}
    (hTgt : x.target = tgt) (hUse : x.useT1 = u)
    (hch : lcBuildChordPiece x.M x.f x.Ω
      (tracePathDet x.P (fun v => decide (x.isNodeTab.getD v 0 ≠ 0))
        (fun e => x.edgeCellTab.getD e 0) (chordLookup10 x.chordTab)).1
      (tracePathDet x.P (fun v => decide (x.isNodeTab.getD v 0 ≠ 0))
        (fun e => x.edgeCellTab.getD e 0) (chordLookup10 x.chordTab)).2 = ch)
    (hNds : (tracePathDet x.P (fun v => decide (x.isNodeTab.getD v 0 ≠ 0))
        (fun e => x.edgeCellTab.getD e 0) (chordLookup10 x.chordTab)).2 = ch.nds)
    (hg : (if h : ch.bdry < ch.piece.F then
        lcGlueFlagVal ch.piece ⟨ch.bdry, h⟩ ch.piece.F tgt u else 0) = g)
    (hMeta : lcPieceMeta x = [ch.i1, ch.i2, ch.piece.F, ch.bdry, g, ch.nds.length]) :
    ∃ R, lcPieceBufOwnPost x pPiece b = Assn.list b.pMeta (lcPieceMeta x) * R := by
  unfold lcPieceBufOwnPost
  dsimp only
  rw [hTgt, hUse, hch, hNds, hg, ← hMeta]
  exact split_piece_meta

private lemma lcRunSph_piece_keep_gc {x : TracePeelChordInput} {pPiece : ℕ} {b : PieceBufPtrs}
    {ch : LetterCrossChordDet}
    (hPhi : (tracePathDet x.P (fun v => decide (x.isNodeTab.getD v 0 ≠ 0))
        (fun e => x.edgeCellTab.getD e 0) (chordLookup10 x.chordTab)).1 = ch.Φ)
    (hNds : (tracePathDet x.P (fun v => decide (x.isNodeTab.getD v 0 ≠ 0))
        (fun e => x.edgeCellTab.getD e 0) (chordLookup10 x.chordTab)).2 = ch.nds) :
    lcPieceBufOwnPost x pPiece b ≤ (Assn.list b.pPhi ch.Φ * Assn.list b.pNds ch.nds) * Assn.gc := by
  unfold lcPieceBufOwnPost lcPieceBufRestPost
  dsimp only
  rw [hPhi, hNds]
  refine keep_piece_gc ?_
  repeat first | exact Assn.noDebt_list _ _ |
    exact Assn.noDebt_block _ _ | exact Assn.noDebt_tank _ _ | apply Assn.NoDebt.mul

private lemma lcRunSph_ringOut_noDebt (x : BuildChordPiecesInput) (pRingOut : ℕ)
    (ro : RingOutBufPtrs) : (lcRingOutOwnPost x pRingOut ro).NoDebt := by
  unfold lcRingOutOwnPost; dsimp only
  repeat first | exact Assn.noDebt_list _ _ | apply Assn.NoDebt.mul

private lemma lcRunSph_prepOut_noDebt (x : LcRunSpherePrepInput) (pBuf : ℕ) :
    (lcRunSpherePrepOut x pBuf).NoDebt := by
  unfold lcRunSpherePrepOut
  repeat first | exact Assn.noDebt_list _ _ | apply Assn.NoDebt.mul

private lemma lcRunSph_pWork_eq (hp n nG mG S : ℕ) :
    lcRunSphChordsPtr hp n nG mG + 24 + 14 * S + 137 = lcRunSphWorkPtr hp n nG mG S := by
  unfold lcRunSphWorkPtr; wr_omega

private lemma lcRunSph_pMeta_eq (pWork S k : ℕ) :
    (lcRunChordPieceBufPtrs (pWork + 33 * S + 15 + k * lcRunChordPieceBlockSpace S) S).pMeta =
      (pWork + 33 * S + 15 + 37 * S + 12) + k * lcRunChordPieceBlockSpace S := by
  unfold lcRunChordPieceBufPtrs lcRunChordPieceBlockSpace; dsimp only; wr_omega

private lemma lcRunSph_chords_keep_aux
    {xb yb g1 g2 om lam bm p0 p1 p2 p3 ro k0 k1 k2 k3 : Assn}
    (h0 : p0 ≤ k0 * Assn.gc) (h1 : p1 ≤ k1 * Assn.gc)
    (h2 : p2 ≤ k2 * Assn.gc) (h3 : p3 ≤ k3 * Assn.gc)
    (hbm : bm.NoDebt) (hro : ro.NoDebt) :
    xb * yb * g1 * g2 * om * lam * bm * p0 * p1 * p2 * p3 * ro ≤
      (xb * yb * g1 * g2 * om * lam * k0 * k1 * k2 * k3) * Assn.gc := by
  have h12 := gc_combine h0 h1
  have h34 := gc_combine h2 h3
  have h1234 := gc_combine h12 h34
  have hdrop : bm * ro ≤ Assn.gc := hbm.mul hro
  calc xb * yb * g1 * g2 * om * lam * bm * p0 * p1 * p2 * p3 * ro
      = (xb * yb * g1 * g2 * om * lam) * ((p0 * p1) * (p2 * p3)) * (bm * ro) := by ac_rfl
    _ ≤ (xb * yb * g1 * g2 * om * lam) * (((k0 * k1) * (k2 * k3)) * Assn.gc) * Assn.gc :=
        Assn.mul_le_mul_of_le (Assn.mul_le_mul_of_le le_rfl h1234) hdrop
    _ = (xb * yb * g1 * g2 * om * lam * k0 * k1 * k2 * k3) * (Assn.gc * Assn.gc) := by ac_rfl
    _ = (xb * yb * g1 * g2 * om * lam * k0 * k1 * k2 * k3) * Assn.gc := by rw [Assn.gc_mul_gc]

public section

/-- Split `lcRunInputTabs * lcRunCropTabs` to expose the cylinder, restriction descriptor, and
`P_crop` arrays for the header loads at the start of `lcRunSphere`. -/
theorem lcRunSph_split_hdr (idx : Lemma107Idx) (ptIn : LcRunInputPtrs) (ptCrop : LcRunCropPtrs) :
    ∃ R, lcRunInputTabs idx ptIn * lcRunCropTabs idx ptCrop =
      (Assn.list ptIn.cylPtr idx.cylEnc *
       Assn.list ptCrop.pDesc (lcRunCropDesc idx ptCrop) *
       Assn.list ptCrop.pPcrop (letterCrossCropDet idx).P_crop.encode) * R := by
  have h1 : ∃ r, lcRunInputTabs idx ptIn = Assn.list ptIn.cylPtr idx.cylEnc * r := by
    unfold lcRunInputTabs; exact split_input_cyl
  have h2 : ∃ r, lcRunCropTabs idx ptCrop =
      (Assn.list ptCrop.pDesc (lcRunCropDesc idx ptCrop) *
       Assn.list ptCrop.pPcrop (letterCrossCropDet idx).P_crop.encode) * r := by
    unfold lcRunCropTabs; dsimp only; exact split_crop_hdr
  rcases h1 with ⟨r1, h1⟩; rcases h2 with ⟨r2, h2⟩
  exact ⟨r1 * r2, by rw [h1, h2]; ac_rfl⟩

/-- Split the four Stage (a)–(c) input bundles for Call 1 (`lcRunSphereTopInit`). -/
theorem lcRunSph_split_init (idx : Lemma107Idx) (st : LetterCrossStripOut)
    (ptIn : LcRunInputPtrs) (ptCrop : LcRunCropPtrs)
    (ptRect : LcRunRectPtrs) (ptRef : LcRunRefinePtrs) :
    ∃ R, lcRunInputTabs idx ptIn * lcRunCropTabs idx ptCrop *
        lcRunRectTabs idx st ptRect * lcRunRefineTabs idx st ptRef =
      (Assn.list ptIn.cylPtr idx.cylEnc *
       Assn.list ptCrop.pDesc (lcRunCropDesc idx ptCrop) *
       Assn.list ptRect.pDesc (lcRunRectDesc idx st ptRect) *
       Assn.list ptRef.pDesc (lcRunRefineDesc idx st ptRef)) * R := by
  have h1 : ∃ r, lcRunInputTabs idx ptIn = Assn.list ptIn.cylPtr idx.cylEnc * r := by
    unfold lcRunInputTabs; exact split_input_cyl
  have h2 : ∃ r, lcRunCropTabs idx ptCrop = Assn.list ptCrop.pDesc (lcRunCropDesc idx ptCrop) * r := by
    unfold lcRunCropTabs; dsimp only; exact split_crop_desc
  have h3 : ∃ r, lcRunRectTabs idx st ptRect =
      Assn.list ptRect.pDesc (lcRunRectDesc idx st ptRect) * r := by
    unfold lcRunRectTabs; dsimp only; exact split_rect_desc
  have h4 : ∃ r, lcRunRefineTabs idx st ptRef =
      Assn.list ptRef.pDesc (lcRunRefineDesc idx st ptRef) * r := by
    unfold lcRunRefineTabs; dsimp only; exact split_ref_desc
  rcases h1 with ⟨r1, h1⟩; rcases h2 with ⟨r2, h2⟩
  rcases h3 with ⟨r3, h3⟩; rcases h4 with ⟨r4, h4⟩
  exact ⟨r1 * r2 * r3 * r4, by rw [h1, h2, h3, h4]; ac_rfl⟩

/-- Split Stage (a)–(c) bundles for Call 2 (`lcRunSpherePrep`). -/
theorem lcRunSph_split_prep (idx : Lemma107Idx) (st : LetterCrossStripOut)
    (ptCrop : LcRunCropPtrs) (ptRect : LcRunRectPtrs) (ptRef : LcRunRefinePtrs) :
    let x := lcRunSphPrepIn idx st ptCrop ptRect ptRef
    let eOut := x.outerCells.map Cell.edges
    let eRect := x.rectCells.map Cell.edges
    ∃ R, lcRunCropTabs idx ptCrop * lcRunRectTabs idx st ptRect * lcRunRefineTabs idx st ptRef =
      (Assn.list ptCrop.pDesc x.dCrop * Assn.list ptRect.pDesc x.dRect *
       Assn.list ptRef.pDesc x.dRef *
       Assn.list ptCrop.pOmG x.Ω_g *
       Assn.list ptCrop.pOutEF eOut.flatten * Assn.list ptCrop.pOutEO (csrListOffs eOut) *
       Assn.list ptRect.pRailsS (Transaction.mk x.rails_S).encode *
       Assn.list ptRect.pRectEF eRect.flatten * Assn.list ptRect.pRectEO (csrListOffs eRect) *
       Assn.list ptRef.pALb (nodeMapLabEnc x.M_A) *
       Assn.list ptRef.pRLb (nodeMapLabEnc x.M_R)) * R := by
  dsimp only [lcRunSphPrepIn]
  have h1 : ∃ r, lcRunCropTabs idx ptCrop =
      (Assn.list ptCrop.pDesc (lcRunCropDesc idx ptCrop) *
       Assn.list ptCrop.pOmG (letterCrossCropDet idx).Ω_g *
       Assn.list ptCrop.pOutEF ((letterCrossCropDet idx).outerCells.map Cell.edges).flatten *
       Assn.list ptCrop.pOutEO (csrListOffs ((letterCrossCropDet idx).outerCells.map Cell.edges))) * r := by
    unfold lcRunCropTabs; dsimp only; exact split_crop_prep
  have h2 : ∃ r, lcRunRectTabs idx st ptRect =
      (Assn.list ptRect.pDesc (lcRunRectDesc idx st ptRect) *
       Assn.list ptRect.pRailsS (Transaction.mk (letterCrossRectDet idx (letterCrossCropDet idx) st).rails_S).encode *
       Assn.list ptRect.pRectEF ((letterCrossRectDet idx (letterCrossCropDet idx) st).rectCells.map Cell.edges).flatten *
       Assn.list ptRect.pRectEO (csrListOffs ((letterCrossRectDet idx (letterCrossCropDet idx) st).rectCells.map Cell.edges))) * r := by
    unfold lcRunRectTabs; dsimp only; exact split_rect_prep
  have h3 : ∃ r, lcRunRefineTabs idx st ptRef =
      (Assn.list ptRef.pDesc (lcRunRefineDesc idx st ptRef) *
       Assn.list ptRef.pALb (nodeMapLabEnc (letterCrossRefineDet (letterCrossCropDet idx)
         (letterCrossRectDet idx (letterCrossCropDet idx) st)).M_A) *
       Assn.list ptRef.pRLb (nodeMapLabEnc (letterCrossRefineDet (letterCrossCropDet idx)
         (letterCrossRectDet idx (letterCrossCropDet idx) st)).M_R)) * r := by
    unfold lcRunRefineTabs; dsimp only; exact split_ref_prep
  rcases h1 with ⟨r1, h1⟩; rcases h2 with ⟨r2, h2⟩; rcases h3 with ⟨r3, h3⟩
  exact ⟨r1 * r2 * r3, by rw [h1, h2, h3]; ac_rfl⟩

/-- Split Stage (a)–(c) bundles + `lcRunSpherePrepOut` for Call 3 (`lcRunSphereChords`). -/
theorem lcRunSph_split_chords (idx : Lemma107Idx) (st : LetterCrossStripOut)
    (ptIn : LcRunInputPtrs) (ptCrop : LcRunCropPtrs)
    (ptRect : LcRunRectPtrs) (ptRef : LcRunRefinePtrs) (pPrep : ℕ)
    (hHole : (letterCrossCropDet idx).hole_out <
      (letterCrossRefineDet (letterCrossCropDet idx)
        (letterCrossRectDet idx (letterCrossCropDet idx) st)).M_A.F)
    (hfRect : (letterCrossRectDet idx (letterCrossCropDet idx) st).f_rect <
      (letterCrossRefineDet (letterCrossCropDet idx)
        (letterCrossRectDet idx (letterCrossCropDet idx) st)).M_R.F) :
    ∃ R, lcRunInputTabs idx ptIn * lcRunCropTabs idx ptCrop *
        lcRunRectTabs idx st ptRect * lcRunRefineTabs idx st ptRef *
        lcRunSpherePrepOut (lcRunSphPrepIn idx st ptCrop ptRect ptRef) pPrep =
      lcRunSphereChordsRO (lcRunSphChordsIn idx st ptCrop ptRect ptRef hHole hfRect)
        ptIn.cylPtr ptCrop.pDesc ptRect.pDesc ptRef.pDesc pPrep
        ptCrop.pOmG ptRect.pInX ptRect.pInY ptRect.pInR ptRect.pInL ptRect.pSelAll ptRect.pRailsS
        ptRef.pAT0 ptRef.pAT1 ptRef.pAT2 ptRef.pALb ptRef.pChordA
        ptRef.pRT0 ptRef.pRT1 ptRef.pRT2 ptRef.pRLb ptRef.pChordR * R := by
  wr_set cr := letterCrossCropDet idx
  wr_set rc2 := letterCrossRectDet idx cr st
  wr_set rf := letterCrossRefineDet cr rc2
  have h1 : ∃ r, lcRunInputTabs idx ptIn = Assn.list ptIn.cylPtr idx.cylEnc * r := by
    unfold lcRunInputTabs; exact split_input_cyl
  have h2 : ∃ r, lcRunCropTabs idx ptCrop =
      (Assn.list ptCrop.pDesc (lcRunCropDesc idx ptCrop) * Assn.list ptCrop.pOmG cr.Ω_g) * r := by
    unfold lcRunCropTabs; dsimp only; exact split_crop_chords
  have h3 : ∃ r, lcRunRectTabs idx st ptRect =
      (Assn.list ptRect.pDesc (lcRunRectDesc idx st ptRect) *
       Assn.list ptRect.pSelAll rc2.selAll *
       Assn.list ptRect.pRailsS (Transaction.mk rc2.rails_S).encode *
       Assn.list ptRect.pInX rc2.inX * Assn.list ptRect.pInR rc2.inR *
       Assn.list ptRect.pInY rc2.inY * Assn.list ptRect.pInL rc2.inL) * r := by
    unfold lcRunRectTabs; dsimp only; exact split_rect_chords
  have h4 : ∃ r, lcRunRefineTabs idx st ptRef =
      (Assn.list ptRef.pDesc (lcRunRefineDesc idx st ptRef) *
       Assn.list ptRef.pChordA (lcRefineChordTabDet cr.M_out.F rf.M_A cr.outerCells cr.outerCells.length) *
       Assn.list ptRef.pAT0 (mapT0Table rf.M_A.toMap) * Assn.list ptRef.pAT1 (mapT1Table rf.M_A.toMap) *
       Assn.list ptRef.pAT2 (mapT2Table rf.M_A.toMap) * Assn.list ptRef.pALb (nodeMapLabEnc rf.M_A) *
       Assn.list ptRef.pChordR (lcRefineChordTabDet rc2.M_rect.F rf.M_R rc2.rectCells rc2.rectCells.length) *
       Assn.list ptRef.pRT0 (mapT0Table rf.M_R.toMap) * Assn.list ptRef.pRT1 (mapT1Table rf.M_R.toMap) *
       Assn.list ptRef.pRT2 (mapT2Table rf.M_R.toMap) * Assn.list ptRef.pRLb (nodeMapLabEnc rf.M_R)) * r := by
    unfold lcRunRefineTabs; dsimp only; exact split_ref_chords
  rcases h1 with ⟨r1, h1⟩; rcases h2 with ⟨r2, h2⟩
  rcases h3 with ⟨r3, h3⟩; rcases h4 with ⟨r4, h4⟩
  refine ⟨r1 * r2 * r3 * r4, ?_⟩
  rw [h1, h2, h3, h4]
  unfold lcRunSpherePrepOut lcRunSphereChordsRO lcRunSphPrepIn lcRunSphChordsIn lcRunSphBuildChordsIn
  dsimp only
  ac_rfl

/-- Split Stage (a)–(c) bundles + `lcRunSphereChordsOut` for Call 4 (`lcRunSphereMap`). -/
theorem lcRunSph_split_map (idx : Lemma107Idx) (st : LetterCrossStripOut)
    (ptCrop : LcRunCropPtrs) (ptRect : LcRunRectPtrs) (ptRef : LcRunRefinePtrs) (hp : ℕ)
    (hF : LcRunSphereFacts idx st) :
    let nG := idx.S.graph.n; let mG := idx.S.graph.m
    let S := lcRunSphereSize idx st
    let pPrep := lcRunSphPrepPtr hp
    let pChBuf := lcRunSphChordsPtr hp idx.n nG mG
    let pDescBuf := pChBuf + 24 + 14 * S
    let pWork := pDescBuf + 137
    let ptrs := lcRunChordsBuildPtrs
      ptCrop.pOmG ptRect.pInX ptRect.pInY ptRect.pInR ptRect.pInL
      ptRef.pAT0 ptRef.pAT1 ptRef.pAT2 ptRef.pALb ptRef.pChordA
      ptRef.pRT0 ptRef.pRT1 ptRef.pRT2 ptRef.pRLb ptRef.pChordR
      pPrep pChBuf pWork nG mG S
    ∃ R, lcRunCropTabs idx ptCrop * lcRunRectTabs idx st ptRect * lcRunRefineTabs idx st ptRef *
        lcRunSphereChordsOut (lcRunSphChordsIn idx st ptCrop ptRect ptRef hF.hMA_val.2.2 hF.hMR_val.2.2)
          ptrs pDescBuf =
      lcRunSphereMapRO (lcRunSphMapIn idx st ptCrop ptRect ptRef hF.hMA_val.2.2 hF.hMR_val.2.2)
        ptCrop.pDesc ptRect.pDesc ptRef.pDesc pWork * R := by
  obtain ⟨_, _, _, _, _, _, _,
      hW1, hS1, hW2, hS2,
      hW1P, hW1N, hS1P, hS1N, hW2P, hW2N, hS2P, hS2N,
      hM0, hM1, hM2, hM3, hg0, hg1, hg2, hg3, _⟩ := lcRunSph_chords_out_eq idx st hF
  obtain ⟨ht0, hu0, ht1, hu1, ht2, hu2, ht3, hu3⟩ :=
    lcRunSph_piece_tgt_use idx st hF.hMA_val.2.2 hF.hMR_val.2.2
  dsimp only
  wr_set cr := letterCrossCropDet idx
  wr_set rc2 := letterCrossRectDet idx cr st
  wr_set rf := letterCrossRefineDet cr rc2
  wr_set pPrep := lcRunSphPrepPtr hp
  wr_set pChBuf := lcRunSphChordsPtr hp idx.n idx.S.graph.n idx.S.graph.m
  wr_set S := lcRunSphereSize idx st
  wr_set pDescBuf := pChBuf + 24 + 14 * S
  wr_set pWork := pDescBuf + 137
  have hCr : ∃ r, lcRunCropTabs idx ptCrop =
      (Assn.list ptCrop.pDesc (lcRunCropDesc idx ptCrop) *
       (Assn.list ptCrop.pOutFace (cr.outerCells.map Cell.face) *
        (Assn.list ptCrop.pOutPF (cr.outerCells.map Cell.ports).flatten *
         Assn.list ptCrop.pOutPO (csrListOffs (cr.outerCells.map Cell.ports)) *
         Assn.list ptCrop.pOutVF (cr.outerCells.map Cell.verts).flatten *
         Assn.list ptCrop.pOutVO (csrListOffs (cr.outerCells.map Cell.verts)) *
         Assn.list ptCrop.pOutEF (cr.outerCells.map Cell.edges).flatten *
         Assn.list ptCrop.pOutEO (csrListOffs (cr.outerCells.map Cell.edges))))) * r := by
    unfold lcRunCropTabs; dsimp only
    rcases split_crop_map with ⟨r, hr⟩
    exact ⟨r, hr.trans (by simp only [mul_assoc]; rfl)⟩
  have hRc : ∃ r, lcRunRectTabs idx st ptRect =
      (Assn.list ptRect.pDesc (lcRunRectDesc idx st ptRect) *
       (Assn.list ptRect.pRectFace (rc2.rectCells.map Cell.face) *
        (Assn.list ptRect.pRectPF (rc2.rectCells.map Cell.ports).flatten *
         Assn.list ptRect.pRectPO (csrListOffs (rc2.rectCells.map Cell.ports)) *
         Assn.list ptRect.pRectVF (rc2.rectCells.map Cell.verts).flatten *
         Assn.list ptRect.pRectVO (csrListOffs (rc2.rectCells.map Cell.verts)) *
         Assn.list ptRect.pRectEF (rc2.rectCells.map Cell.edges).flatten *
         Assn.list ptRect.pRectEO (csrListOffs (rc2.rectCells.map Cell.edges))))) * r := by
    unfold lcRunRectTabs; dsimp only
    rcases split_rect_map with ⟨r, hr⟩
    exact ⟨r, hr.trans (by simp only [mul_assoc]; rfl)⟩
  have hRf : ∃ r, lcRunRefineTabs idx st ptRef =
      (Assn.list ptRef.pDesc (lcRunRefineDesc idx st ptRef) *
       ((Assn.list ptRef.pFaceAsA rf.faceAs_A * Assn.list ptRef.pFaceBsA rf.faceBs_A *
         Assn.list ptRef.pChordA (lcRefineChordTabDet cr.M_out.F rf.M_A cr.outerCells cr.outerCells.length)) *
        (Assn.list ptRef.pFaceAsR rf.faceAs_R * Assn.list ptRef.pFaceBsR rf.faceBs_R *
         Assn.list ptRef.pChordR (lcRefineChordTabDet rc2.M_rect.F rf.M_R rc2.rectCells rc2.rectCells.length)))) * r := by
    unfold lcRunRefineTabs; dsimp only
    rcases split_ref_map with ⟨r, hr⟩
    exact ⟨r, hr.trans (by simp only [mul_assoc]; rfl)⟩
  have hP0 := lcRunSph_piece_out_eq (pPiece := pDescBuf + 76)
    (b := lcRunChordPieceBufPtrs (pWork + 33 * S + 15) S)
    ht0 hu0 hW1 hW1P hW1N hg0.symm hM0
  have hP1 := lcRunSph_piece_out_eq (pPiece := pDescBuf + 90)
    (b := lcRunChordPieceBufPtrs (pWork + 33 * S + 15 + lcRunChordPieceBlockSpace S) S)
    ht1 hu1 hS1 hS1P hS1N hg1.symm hM1
  have hP2 := lcRunSph_piece_out_eq (pPiece := pDescBuf + 104)
    (b := lcRunChordPieceBufPtrs (pWork + 33 * S + 15 + 2 * lcRunChordPieceBlockSpace S) S)
    ht2 hu2 hW2 hW2P hW2N hg2.symm hM2
  have hP3 := lcRunSph_piece_out_eq (pPiece := pDescBuf + 118)
    (b := lcRunChordPieceBufPtrs (pWork + 33 * S + 15 + 3 * lcRunChordPieceBlockSpace S) S)
    ht3 hu3 hS2 hS2P hS2N hg3.symm hM3
  have hRO : ∃ r, lcRingOutOwnPost (lcRunSphBuildChordsIn idx st hF.hMA_val.2.2 hF.hMR_val.2.2)
      (pDescBuf + 132)
      ⟨pWork + 181 * S + 87, pWork + 181 * S + 87 + 12, pWork + 181 * S + 87 + 20,
       pWork + 181 * S + 87 + 33, pWork + 181 * S + 87 + 20 * S + 33⟩ =
      (let rOut := buildChordPiecesRingOut (lcRunSphBuildChordsIn idx st hF.hMA_val.2.2 hF.hMR_val.2.2)
       let rIn := runRing4Input rOut
       let edges := lcCrossRing4Edges rIn
       Assn.list (pWork + 181 * S + 87 + 12) (lcCrossRing4Corners rIn) *
       Assn.list (pWork + 181 * S + 87 + 20) (csrListOffs edges) *
       Assn.list (pWork + 181 * S + 87 + 33) edges.flatten *
       Assn.list (pWork + 181 * S + 87 + 20 * S + 33) [rOut.g0, rOut.g1, rOut.g2, rOut.g3]) * r := by
    unfold lcRingOutOwnPost; dsimp only; exact split_ringOut_map
  rcases hCr with ⟨rCr, hCr⟩; rcases hRc with ⟨rRc, hRc⟩; rcases hRf with ⟨rRf, hRf⟩
  rcases hP0 with ⟨r0, hP0⟩; rcases hP1 with ⟨r1, hP1⟩
  rcases hP2 with ⟨r2, hP2⟩; rcases hP3 with ⟨r3, hP3⟩
  rcases hRO with ⟨rRO, hRO⟩
  have hCh : ∃ r, lcRunSphereChordsOut
      (lcRunSphChordsIn idx st ptCrop ptRect ptRef hF.hMA_val.2.2 hF.hMR_val.2.2)
      (lcRunChordsBuildPtrs ptCrop.pOmG ptRect.pInX ptRect.pInY ptRect.pInR ptRect.pInL
        ptRef.pAT0 ptRef.pAT1 ptRef.pAT2 ptRef.pALb ptRef.pChordA
        ptRef.pRT0 ptRef.pRT1 ptRef.pRT2 ptRef.pRLb ptRef.pChordR
        pPrep pChBuf pWork idx.S.graph.n idx.S.graph.m S) pDescBuf =
      (let x := lcRunSphBuildChordsIn idx st hF.hMA_val.2.2 hF.hMR_val.2.2
       let rOut := buildChordPiecesRingOut x
       let rIn := runRing4Input rOut
       let edges := lcCrossRing4Edges rIn
       let sp := letterCrossSphereDet idx cr rc2 rf
       let b0 := lcRunChordPieceBufPtrs (pWork + 33 * S + 15) S
       let b1 := lcRunChordPieceBufPtrs (pWork + 33 * S + 15 + lcRunChordPieceBlockSpace S) S
       let b2 := lcRunChordPieceBufPtrs (pWork + 33 * S + 15 + 2 * lcRunChordPieceBlockSpace S) S
       let b3 := lcRunChordPieceBufPtrs (pWork + 33 * S + 15 + 3 * lcRunChordPieceBlockSpace S) S
       (Assn.list (pWork + 181 * S + 87 + 12) (lcCrossRing4Corners rIn) *
        Assn.list (pWork + 181 * S + 87 + 20) (csrListOffs edges) *
        Assn.list (pWork + 181 * S + 87 + 33) edges.flatten *
        Assn.list (pWork + 181 * S + 87 + 20 * S + 33) [rOut.g0, rOut.g1, rOut.g2, rOut.g3]) *
       (Assn.list b0.pTank sp.W1.side * Assn.list b0.pOTN sp.W1.otn *
        Assn.list b0.pNT0 (mapT0Table sp.W1.piece.toMap) *
        Assn.list b0.pNT1 (mapT1Table sp.W1.piece.toMap) *
        Assn.list b0.pNT2 (mapT2Table sp.W1.piece.toMap) *
        Assn.list b0.pNLab (nodeMapLabEnc sp.W1.piece) *
        Assn.list b0.pMeta (lcPieceMeta (twoPiecesADerived (buildChordPiecesTwoA x)).2.2.2.2.1)) *
       (Assn.list b1.pTank sp.S1.side * Assn.list b1.pOTN sp.S1.otn *
        Assn.list b1.pNT0 (mapT0Table sp.S1.piece.toMap) *
        Assn.list b1.pNT1 (mapT1Table sp.S1.piece.toMap) *
        Assn.list b1.pNT2 (mapT2Table sp.S1.piece.toMap) *
        Assn.list b1.pNLab (nodeMapLabEnc sp.S1.piece) *
        Assn.list b1.pMeta (lcPieceMeta (twoPiecesRDerived (buildChordPiecesTwoR x)).2.1)) *
       (Assn.list b2.pTank sp.W2.side * Assn.list b2.pOTN sp.W2.otn *
        Assn.list b2.pNT0 (mapT0Table sp.W2.piece.toMap) *
        Assn.list b2.pNT1 (mapT1Table sp.W2.piece.toMap) *
        Assn.list b2.pNT2 (mapT2Table sp.W2.piece.toMap) *
        Assn.list b2.pNLab (nodeMapLabEnc sp.W2.piece) *
        Assn.list b2.pMeta (lcPieceMeta (twoPiecesADerived (buildChordPiecesTwoA x)).2.2.2.2.2)) *
       (Assn.list b3.pTank sp.S2.side * Assn.list b3.pOTN sp.S2.otn *
        Assn.list b3.pNT0 (mapT0Table sp.S2.piece.toMap) *
        Assn.list b3.pNT1 (mapT1Table sp.S2.piece.toMap) *
        Assn.list b3.pNT2 (mapT2Table sp.S2.piece.toMap) *
        Assn.list b3.pNLab (nodeMapLabEnc sp.S2.piece) *
        Assn.list b3.pMeta (lcPieceMeta (twoPiecesRDerived (buildChordPiecesTwoR x)).2.2))) * r := by
    unfold lcRunSphereChordsOut lcRunSphChordsIn lcRunChordsBuildPtrs; dsimp only
    rw [hP0, hP1, hP2, hP3, hRO]
    exact split_chords_map_aux
  rcases hCh with ⟨rCh, hCh⟩
  refine ⟨rCr * rRc * rRf * rCh, ?_⟩
  rw [hCr, hRc, hRf, hCh]
  refine split_map_combine.trans ?_
  congr 1
  unfold lcRunSphereMapRO lcRunSphMapIn; dsimp only
  simp only [mul_assoc]
  rfl

/-- Split Stage (a)–(b) inputs + PrepOut + MapOut for Call 5 (`lcRunSphereLevels`). -/
theorem lcRunSph_split_levels (idx : Lemma107Idx) (st : LetterCrossStripOut)
    (ptIn : LcRunInputPtrs) (ptCrop : LcRunCropPtrs) (ptRect : LcRunRectPtrs)
    (ptRef : LcRunRefinePtrs) (pPrep pMapBuf : ℕ)
    (hF : LcRunSphereFacts idx st)
    (hEL : (lcRunSphMapIn idx st ptCrop ptRect ptRef hF.hMA_val.2.2 hF.hMR_val.2.2).edges.length = 12) :
    let S := lcRunSphereSize idx st
    ∃ R, lcRunInputTabs idx ptIn * lcRunCropTabs idx ptCrop * lcRunRectTabs idx st ptRect *
        lcRunSpherePrepOut (lcRunSphPrepIn idx st ptCrop ptRect ptRef) pPrep *
        lcRunSphereMapOut (lcRunSphMapIn idx st ptCrop ptRect ptRef hF.hMA_val.2.2 hF.hMR_val.2.2)
          pMapBuf hEL =
      lcRunSphereLevelsRO (lcRunSphLevelsIn idx st ptCrop ptRect)
        ptIn.cylPtr ptCrop.pDesc ptRect.pDesc pPrep
        (pMapBuf + lcRunMapPasteOff S) (pMapBuf + lcRunMapCellsOff S) * R := by
  obtain ⟨hEL', _, hAsph, hOpen, hOutF, hCells, hFAs, _, hChTab, _⟩ :=
    lcRunSph_map_out_eq idx st ptCrop ptRect ptRef hF
  have hELeq : hEL = hEL' := Subsingleton.elim _ _
  subst hELeq
  wr_set cr := letterCrossCropDet idx
  wr_set rc2 := letterCrossRectDet idx cr st
  wr_set rf := letterCrossRefineDet cr rc2
  wr_set sp := letterCrossSphereDet idx cr rc2 rf
  wr_set S := lcRunSphereSize idx st
  have h1 : ∃ r, lcRunInputTabs idx ptIn = Assn.list ptIn.cylPtr idx.cylEnc * r := by
    unfold lcRunInputTabs; exact split_input_cyl
  have h2 : ∃ r, lcRunCropTabs idx ptCrop =
      (Assn.list ptCrop.pDesc (lcRunCropDesc idx ptCrop) *
       (Assn.list ptCrop.pBX0 cr.bX0 * Assn.list ptCrop.pBY0 cr.bY0)) * r := by
    unfold lcRunCropTabs; dsimp only
    rcases split_crop_levels with ⟨r, hr⟩
    exact ⟨r, hr.trans (by simp only [mul_assoc]; rfl)⟩
  have h3 : ∃ r, lcRunRectTabs idx st ptRect =
      (Assn.list ptRect.pDesc (lcRunRectDesc idx st ptRect) *
       (Assn.list ptRect.pSelAll rc2.selAll *
        Assn.list ptRect.pRailsS (Transaction.mk rc2.rails_S).encode)) * r := by
    unfold lcRunRectTabs; dsimp only
    rcases split_rect_levels with ⟨r, hr⟩
    exact ⟨r, hr.trans (by simp only [mul_assoc]; rfl)⟩
  have h4 : ∃ r, lcRunSpherePrepOut (lcRunSphPrepIn idx st ptCrop ptRect ptRef) pPrep =
      Assn.list (pPrep + 3 * idx.S.graph.n + 2 * idx.S.graph.m) (lcRunTxPathOffs rc2.rails_S) * r := by
    unfold lcRunSpherePrepOut lcRunSphPrepIn; dsimp only; exact split_prep_levels
  have h5 : ∃ r, lcRunSphereMapOut (lcRunSphMapIn idx st ptCrop ptRect ptRef hF.hMA_val.2.2 hF.hMR_val.2.2)
      pMapBuf hEL =
      (let pPaste := pMapBuf + lcRunMapPasteOff S
       let pCells := pMapBuf + lcRunMapCellsOff S
       let ops := sp.sphCells.map Cell.ports
       let ovs := sp.sphCells.map Cell.verts
       let oes := sp.sphCells.map Cell.edges
       Assn.list (pPaste + lcRunPasteMetaOff) [sp.A_sph.F, sp.fOpen, sp.fOut] *
       Assn.list (pPaste + lcRunPasteSphTabOff S 0) (mapT0Table sp.A_sph.toMap) *
       Assn.list (pPaste + lcRunPasteSphTabOff S 1) (mapT1Table sp.A_sph.toMap) *
       Assn.list (pPaste + lcRunPasteSphTabOff S 2) (mapT2Table sp.A_sph.toMap) *
       Assn.list (pPaste + lcRunPasteSphTabOff S 3) (nodeMapLabEnc sp.A_sph) *
       Assn.list pCells [sp.sphCells.length, ops.flatten.length, ovs.flatten.length, oes.flatten.length] *
       Assn.list (pCells + 4) (lcNodeMaskDet sp.A_sph idx.S.graph.n) *
       Assn.list (pCells + S + 4) (lcEdgeCellTabDet sp.sphCells idx.S.graph.m) *
       Assn.list (pCells + 18 * S + 5) ovs.flatten *
       Assn.list (pCells + 22 * S + 5) (csrListOffs ovs) *
       Assn.list (pCells + 26 * S + 6) oes.flatten *
       Assn.list (pCells + 30 * S + 6) (csrListOffs oes) *
       Assn.list (pCells + 34 * S + 7) sp.sphFaceAs *
       Assn.list (pCells + 42 * S + 7) (lcRunSphChordTab idx st)) * r := by
    unfold lcRunSphereMapOut lcRunSphereCellsOut; dsimp only
    rw [hCells, hFAs, hChTab]
    dsimp only [LcRunSphereMapInput.cellsIn]
    rw [hAsph, hOpen, hOutF]
    dsimp only [lcRunSphMapIn]
    exact split_map_levels
  rcases h1 with ⟨r1, h1⟩; rcases h2 with ⟨r2, h2⟩; rcases h3 with ⟨r3, h3⟩
  rcases h4 with ⟨r4, h4⟩; rcases h5 with ⟨r5, h5⟩
  have hCyl : idx.cylEnc = encParts (cylParts idx.T idx.hR idx.arcChoice idx.hN idx.P) := rfl
  refine ⟨r1 * r2 * r3 * r4 * r5, ?_⟩
  rw [h1, h2, h3, h4, h5, hCyl]
  refine split_levels_combine.trans ?_
  congr 1
  unfold lcRunSphereLevelsRO lcRunSphLevelsIn; dsimp only
  simp only [mul_assoc]
  rfl

/-- Split RectTabs + ChordsOut + MapOut + LevelsOut for Call 6 (`lcRunSphereWriteDesc`). -/
theorem lcRunSph_split_desc (idx : Lemma107Idx) (st : LetterCrossStripOut)
    (ptCrop : LcRunCropPtrs) (ptRect : LcRunRectPtrs) (ptRef : LcRunRefinePtrs) (hp : ℕ)
    (hF : LcRunSphereFacts idx st)
    (hEL : (lcRunSphMapIn idx st ptCrop ptRect ptRef hF.hMA_val.2.2 hF.hMR_val.2.2).edges.length = 12) :
    let nG := idx.S.graph.n; let mG := idx.S.graph.m
    let S := lcRunSphereSize idx st
    let pPrep := lcRunSphPrepPtr hp
    let pChBuf := lcRunSphChordsPtr hp idx.n nG mG
    let pDescBuf := pChBuf + 24 + 14 * S
    let pWork := pDescBuf + 137
    let ptrs := lcRunChordsBuildPtrs
      ptCrop.pOmG ptRect.pInX ptRect.pInY ptRect.pInR ptRect.pInL
      ptRef.pAT0 ptRef.pAT1 ptRef.pAT2 ptRef.pALb ptRef.pChordA
      ptRef.pRT0 ptRef.pRT1 ptRef.pRT2 ptRef.pRLb ptRef.pChordR
      pPrep pChBuf pWork nG mG S
    let pMapBuf := lcRunSphMapPtr hp idx.n nG mG S
    let pLvlBuf := lcRunSphLvlPtr hp idx.n nG mG S
    ∃ R, lcRunRectTabs idx st ptRect *
        lcRunSphereChordsOut (lcRunSphChordsIn idx st ptCrop ptRect ptRef hF.hMA_val.2.2 hF.hMR_val.2.2)
          ptrs pDescBuf *
        lcRunSphereMapOut (lcRunSphMapIn idx st ptCrop ptRect ptRef hF.hMA_val.2.2 hF.hMR_val.2.2)
          pMapBuf hEL *
        lcRunSphereLevelsOut (lcRunSphLevelsIn idx st ptCrop ptRect) pLvlBuf =
      lcRunSphereDescBRO (lcRunSphDescBIn idx st ptRect hp hF.hMA_val.2.2 hF.hMR_val.2.2) ptRect.pDesc * R := by
  obtain ⟨_, _, hG1, hG2, _, _, hfa,
      hW1, hS1, hW2, hS2,
      _, hW1N, _, hS1N, _, hW2N, _, hS2N,
      hM0, hM1, hM2, hM3, hg0, hg1, hg2, hg3, _⟩ := lcRunSph_chords_out_eq idx st hF
  obtain ⟨ht0, hu0, ht1, hu1, ht2, hu2, ht3, hu3⟩ :=
    lcRunSph_piece_tgt_use idx st hF.hMA_val.2.2 hF.hMR_val.2.2
  obtain ⟨hEL', _, hAsph, hOpen, hOutF, hCells, _, _, _, _⟩ :=
    lcRunSph_map_out_eq idx st ptCrop ptRect ptRef hF
  obtain ⟨hAllD, hAllGam, _⟩ := lcRunSph_levels_out_eq idx st ptCrop ptRect hF
  have hELeq : hEL = hEL' := Subsingleton.elim _ _
  subst hELeq
  dsimp only
  wr_set cr := letterCrossCropDet idx
  wr_set rc2 := letterCrossRectDet idx cr st
  wr_set rf := letterCrossRefineDet cr rc2
  wr_set sp := letterCrossSphereDet idx cr rc2 rf
  wr_set nG := idx.S.graph.n; wr_set mG := idx.S.graph.m
  wr_set S := lcRunSphereSize idx st
  wr_set pPrep := lcRunSphPrepPtr hp
  wr_set pChBuf := lcRunSphChordsPtr hp idx.n nG mG
  wr_set pDescBuf := pChBuf + 24 + 14 * S
  wr_set pWork := pDescBuf + 137
  wr_set pMapBuf := lcRunSphMapPtr hp idx.n nG mG S
  wr_set pLvlBuf := lcRunSphLvlPtr hp idx.n nG mG S
  have hPW : pWork = lcRunSphWorkPtr hp idx.n nG mG S := lcRunSph_pWork_eq hp idx.n nG mG S
  have hRc : ∃ r, lcRunRectTabs idx st ptRect =
      Assn.list ptRect.pDesc (lcRunRectDesc idx st ptRect) * r := by
    unfold lcRunRectTabs; dsimp only; exact split_rect_desc
  have hP0 := lcRunSph_piece_meta_eq (pPiece := pDescBuf + 76)
    (b := lcRunChordPieceBufPtrs (pWork + 33 * S + 15) S) ht0 hu0 hW1 hW1N hg0.symm hM0
  have hP1 := lcRunSph_piece_meta_eq (pPiece := pDescBuf + 90)
    (b := lcRunChordPieceBufPtrs (pWork + 33 * S + 15 + lcRunChordPieceBlockSpace S) S)
    ht1 hu1 hS1 hS1N hg1.symm hM1
  have hP2 := lcRunSph_piece_meta_eq (pPiece := pDescBuf + 104)
    (b := lcRunChordPieceBufPtrs (pWork + 33 * S + 15 + 2 * lcRunChordPieceBlockSpace S) S)
    ht2 hu2 hW2 hW2N hg2.symm hM2
  have hP3 := lcRunSph_piece_meta_eq (pPiece := pDescBuf + 118)
    (b := lcRunChordPieceBufPtrs (pWork + 33 * S + 15 + 3 * lcRunChordPieceBlockSpace S) S)
    ht3 hu3 hS2 hS2N hg3.symm hM3
  have hMap : ∃ r, lcRunSphereMapOut (lcRunSphMapIn idx st ptCrop ptRect ptRef hF.hMA_val.2.2 hF.hMR_val.2.2)
      pMapBuf hEL =
      (Assn.list (pMapBuf + lcRunMapPasteOff S + lcRunPasteMetaOff) [sp.A_sph.F, sp.fOpen, sp.fOut] *
       Assn.list (pMapBuf + lcRunMapCellsOff S)
         [sp.sphCells.length, (sp.sphCells.map Cell.ports).flatten.length,
          (sp.sphCells.map Cell.verts).flatten.length,
          (sp.sphCells.map Cell.edges).flatten.length]) * r := by
    unfold lcRunSphereMapOut lcRunSphereCellsOut; dsimp only
    rw [hAsph, hOpen, hOutF, hCells]
    exact split_map_desc
  have hLvl : ∃ r, lcRunSphereLevelsOut (lcRunSphLevelsIn idx st ptCrop ptRect) pLvlBuf =
      Assn.list (pLvlBuf + 8)
        [(sp.D.map Cycle.verts).flatten.length, (sp.D.map Cycle.edges).flatten.length,
         sp.Γ.flatten.length] * r := by
    unfold lcRunSphereLevelsOut lcRunLevelsBuildPtrs; dsimp only
    rw [hAllD, hAllGam]
    exact split_levels_desc
  have hm0 : (lcRunChordPieceBufPtrs (pWork + 33 * S + 15) S).pMeta =
      lcRunSphWorkPtr hp idx.n nG mG S + 33 * S + 15 + 37 * S + 12 := by
    rw [hPW]; rfl
  have hm1 : (lcRunChordPieceBufPtrs (pWork + 33 * S + 15 + lcRunChordPieceBlockSpace S) S).pMeta =
      lcRunSphWorkPtr hp idx.n nG mG S + 33 * S + 15 + 37 * S + 12 + lcRunChordPieceBlockSpace S := by
    rw [hPW]; simpa using lcRunSph_pMeta_eq (lcRunSphWorkPtr hp idx.n nG mG S) S 1
  have hm2 : (lcRunChordPieceBufPtrs (pWork + 33 * S + 15 + 2 * lcRunChordPieceBlockSpace S) S).pMeta =
      lcRunSphWorkPtr hp idx.n nG mG S + 33 * S + 15 + 37 * S + 12 + 2 * lcRunChordPieceBlockSpace S := by
    rw [hPW]; exact lcRunSph_pMeta_eq (lcRunSphWorkPtr hp idx.n nG mG S) S 2
  have hm3 : (lcRunChordPieceBufPtrs (pWork + 33 * S + 15 + 3 * lcRunChordPieceBlockSpace S) S).pMeta =
      lcRunSphWorkPtr hp idx.n nG mG S + 33 * S + 15 + 37 * S + 12 + 3 * lcRunChordPieceBlockSpace S := by
    rw [hPW]; exact lcRunSph_pMeta_eq (lcRunSphWorkPtr hp idx.n nG mG S) S 3
  rcases hRc with ⟨rRc, hRc⟩; rcases hP0 with ⟨r0, hP0⟩; rcases hP1 with ⟨r1, hP1⟩
  rcases hP2 with ⟨r2, hP2⟩; rcases hP3 with ⟨r3, hP3⟩
  rcases hMap with ⟨rMap, hMap⟩; rcases hLvl with ⟨rLvl, hLvl⟩
  have hCh : ∃ r, lcRunSphereChordsOut
      (lcRunSphChordsIn idx st ptCrop ptRect ptRef hF.hMA_val.2.2 hF.hMR_val.2.2)
      (lcRunChordsBuildPtrs ptCrop.pOmG ptRect.pInX ptRect.pInY ptRect.pInR ptRect.pInL
        ptRef.pAT0 ptRef.pAT1 ptRef.pAT2 ptRef.pALb ptRef.pChordA
        ptRef.pRT0 ptRef.pRT1 ptRef.pRT2 ptRef.pRLb ptRef.pChordR
        pPrep pChBuf pWork nG mG S) pDescBuf =
      (Assn.list (lcRunSphWorkPtr hp idx.n nG mG S + 10 * S + 8)
         [sp.fa, sp.inG1.length, sp.inG2.length] *
       Assn.list (lcRunSphWorkPtr hp idx.n nG mG S + 33 * S + 15 + 37 * S + 12)
         (lcPieceMeta (twoPiecesADerived (buildChordPiecesTwoA
           (lcRunSphBuildChordsIn idx st hF.hMA_val.2.2 hF.hMR_val.2.2))).2.2.2.2.1) *
       Assn.list (lcRunSphWorkPtr hp idx.n nG mG S + 33 * S + 15 + 37 * S + 12 + lcRunChordPieceBlockSpace S)
         (lcPieceMeta (twoPiecesRDerived (buildChordPiecesTwoR
           (lcRunSphBuildChordsIn idx st hF.hMA_val.2.2 hF.hMR_val.2.2))).2.1) *
       Assn.list (lcRunSphWorkPtr hp idx.n nG mG S + 33 * S + 15 + 37 * S + 12 + 2 * lcRunChordPieceBlockSpace S)
         (lcPieceMeta (twoPiecesADerived (buildChordPiecesTwoA
           (lcRunSphBuildChordsIn idx st hF.hMA_val.2.2 hF.hMR_val.2.2))).2.2.2.2.2) *
       Assn.list (lcRunSphWorkPtr hp idx.n nG mG S + 33 * S + 15 + 37 * S + 12 + 3 * lcRunChordPieceBlockSpace S)
         (lcPieceMeta (twoPiecesRDerived (buildChordPiecesTwoR
           (lcRunSphBuildChordsIn idx st hF.hMA_val.2.2 hF.hMR_val.2.2))).2.2)) * r := by
    unfold lcRunSphereChordsOut lcRunSphChordsIn lcRunChordsBuildPtrs; dsimp only
    rw [hP0, hP1, hP2, hP3, hm0, hm1, hm2, hm3, hPW]
    obtain ⟨r, hr⟩ := split_chords_desc_aux (a1 := _) (a2 := _) (a3 := _) (a4 := _) (a5 := _) (a6 := _)
      (a7 := _) (p0 := _) (r0 := r0) (p1 := _) (r1 := r1) (p2 := _) (r2 := r2) (p3 := _) (r3 := r3) (ro := _)
    refine ⟨r, hr.trans (congrArg (fun z => (Assn.list _ z * _ * _ * _ * _) * r) ?_)⟩
    dsimp only [lcRunSphBuildChordsIn]
    rw [hG1, hG2, hfa]
  rcases hCh with ⟨rCh, hCh⟩
  refine ⟨rRc * rCh * rMap * rLvl, ?_⟩
  rw [hRc, hCh, hMap, hLvl]
  refine split_desc_combine.trans ?_
  congr 1
  unfold lcRunSphereDescBRO lcRunSphDescBIn; dsimp only
  simp only [mul_assoc]
  rfl

/-- Repack the written 75-word descriptor and all Stage (d) outputs into
`lcRunSphereTabs idx st (lcRunSphereBuildPtrs hp idx.n nG mG S) * Assn.gc`. -/
theorem lcRunSph_repack_tabs (idx : Lemma107Idx) (st : LetterCrossStripOut)
    (ptCrop : LcRunCropPtrs) (ptRect : LcRunRectPtrs) (ptRef : LcRunRefinePtrs) (hp : ℕ)
    (hF : LcRunSphereFacts idx st)
    (hEL : (lcRunSphMapIn idx st ptCrop ptRect ptRef hF.hMA_val.2.2 hF.hMR_val.2.2).edges.length = 12) :
    let nG := idx.S.graph.n; let mG := idx.S.graph.m
    let S := lcRunSphereSize idx st
    let pPrep := lcRunSphPrepPtr hp
    let pChBuf := lcRunSphChordsPtr hp idx.n nG mG
    let pDescBuf := pChBuf + 24 + 14 * S
    let pWork := pDescBuf + 137
    let ptrs := lcRunChordsBuildPtrs
      ptCrop.pOmG ptRect.pInX ptRect.pInY ptRect.pInR ptRect.pInL
      ptRef.pAT0 ptRef.pAT1 ptRef.pAT2 ptRef.pALb ptRef.pChordA
      ptRef.pRT0 ptRef.pRT1 ptRef.pRT2 ptRef.pRLb ptRef.pChordR
      pPrep pChBuf pWork nG mG S
    let pMapBuf := lcRunSphMapPtr hp idx.n nG mG S
    let pLvlBuf := lcRunSphLvlPtr hp idx.n nG mG S
    let uDesc := lcRunSphDescBIn idx st ptRect hp hF.hMA_val.2.2 hF.hMR_val.2.2
    let ptSp := lcRunSphereBuildPtrs hp idx.n nG mG S
    lcRunSpherePrepOut (lcRunSphPrepIn idx st ptCrop ptRect ptRef) pPrep *
      lcRunSphereChordsOut (lcRunSphChordsIn idx st ptCrop ptRect ptRef hF.hMA_val.2.2 hF.hMR_val.2.2)
        ptrs pDescBuf *
      lcRunSphereMapOut (lcRunSphMapIn idx st ptCrop ptRect ptRef hF.hMA_val.2.2 hF.hMR_val.2.2)
        pMapBuf hEL *
      lcRunSphereLevelsOut (lcRunSphLevelsIn idx st ptCrop ptRect) pLvlBuf *
      Assn.list hp (uDesc.pref40 ++ uDesc.tail35) ≤
    lcRunSphereTabs idx st ptSp * Assn.gc := by
  obtain ⟨hXb, hYb, hG1, hG2, hOmC, hLam, _, _, _, _, _,
      hW1P, hW1N, hS1P, hS1N, hW2P, hW2N, hS2P, hS2N, _⟩ := lcRunSph_chords_out_eq idx st hF
  obtain ⟨hEL', _, hAsph, hOpen, hOutF, hCells, hFAs, hFBs, hChTab, _⟩ :=
    lcRunSph_map_out_eq idx st ptCrop ptRect ptRef hF
  obtain ⟨hAllD, hAllGam, hAllInV, hAllInE, hAllCoreE, hCoreVTop, hCoreETop, _⟩ :=
    lcRunSph_levels_out_eq idx st ptCrop ptRect hF
  have hDescEq := lcRunSph_desc_eq idx st ptRect hp hF
  have hELeq : hEL = hEL' := Subsingleton.elim _ _
  subst hELeq
  dsimp only
  wr_set nG := idx.S.graph.n; wr_set mG := idx.S.graph.m
  wr_set S := lcRunSphereSize idx st
  wr_set pPrep := lcRunSphPrepPtr hp
  wr_set pChBuf := lcRunSphChordsPtr hp idx.n nG mG
  wr_set pDescBuf := pChBuf + 24 + 14 * S
  wr_set pWork := pDescBuf + 137
  wr_set pMapBuf := lcRunSphMapPtr hp idx.n nG mG S
  wr_set pLvlBuf := lcRunSphLvlPtr hp idx.n nG mG S
  wr_set ptSp := lcRunSphereBuildPtrs hp idx.n nG mG S
  wr_set cr := letterCrossCropDet idx
  wr_set rc2 := letterCrossRectDet idx cr st
  wr_set rf := letterCrossRefineDet cr rc2
  wr_set sp := letterCrossSphereDet idx cr rc2 rf
  have hPW : pWork = lcRunSphWorkPtr hp idx.n nG mG S := lcRunSph_pWork_eq hp idx.n nG mG S
  -- 1. ChordsOut → 14 chord/bank lists * gc
  have hChKeep :
      lcRunSphereChordsOut (lcRunSphChordsIn idx st ptCrop ptRect ptRef hF.hMA_val.2.2 hF.hMR_val.2.2)
        (lcRunChordsBuildPtrs ptCrop.pOmG ptRect.pInX ptRect.pInY ptRect.pInR ptRect.pInL
          ptRef.pAT0 ptRef.pAT1 ptRef.pAT2 ptRef.pALb ptRef.pChordA
          ptRef.pRT0 ptRef.pRT1 ptRef.pRT2 ptRef.pRLb ptRef.pChordR
          pPrep pChBuf pWork nG mG S) pDescBuf ≤
      (Assn.list ptSp.pXb sp.Xb * Assn.list ptSp.pYb sp.Yb *
       Assn.list ptSp.pInG1 sp.inG1 * Assn.list ptSp.pInG2 sp.inG2 *
       Assn.list ptSp.pOmC sp.Ωc * Assn.list ptSp.pLam sp.Λ *
       (Assn.list ptSp.pW1Phi sp.W1.Φ * Assn.list ptSp.pW1Nds sp.W1.nds) *
       (Assn.list ptSp.pS1Phi sp.S1.Φ * Assn.list ptSp.pS1Nds sp.S1.nds) *
       (Assn.list ptSp.pW2Phi sp.W2.Φ * Assn.list ptSp.pW2Nds sp.W2.nds) *
       (Assn.list ptSp.pS2Phi sp.S2.Φ * Assn.list ptSp.pS2Nds sp.S2.nds)) * Assn.gc := by
    have hK0 := lcRunSph_piece_keep_gc (pPiece := pDescBuf + 76)
      (b := lcRunChordPieceBufPtrs (pWork + 33 * S + 15) S) hW1P hW1N
    have hK1 := lcRunSph_piece_keep_gc (pPiece := pDescBuf + 90)
      (b := lcRunChordPieceBufPtrs (pWork + 33 * S + 15 + lcRunChordPieceBlockSpace S) S) hS1P hS1N
    have hK2 := lcRunSph_piece_keep_gc (pPiece := pDescBuf + 104)
      (b := lcRunChordPieceBufPtrs (pWork + 33 * S + 15 + 2 * lcRunChordPieceBlockSpace S) S) hW2P hW2N
    have hK3 := lcRunSph_piece_keep_gc (pPiece := pDescBuf + 118)
      (b := lcRunChordPieceBufPtrs (pWork + 33 * S + 15 + 3 * lcRunChordPieceBlockSpace S) S) hS2P hS2N
    unfold lcRunSphereChordsOut lcRunSphChordsIn lcRunChordsBuildPtrs
    dsimp only
    refine (lcRunSph_chords_keep_aux hK0 hK1 hK2 hK3 (Assn.noDebt_list _ _)
      (lcRunSph_ringOut_noDebt _ _ _)).trans ?_
    dsimp only [lcRunSphBuildChordsIn, ptSp, lcRunSphereBuildPtrs, lcRunChordPieceBufPtrs]
    rw [hOmC, hLam, hG1, hG2, hXb, hYb, hPW]
  -- 2. MapOut → 17 sphere map & cell lists * gc
  have hMapKeep :
      lcRunSphereMapOut (lcRunSphMapIn idx st ptCrop ptRect ptRef hF.hMA_val.2.2 hF.hMR_val.2.2)
        pMapBuf hEL ≤
      (Assn.list ptSp.pSphT0 (mapT0Table sp.A_sph.toMap) *
       Assn.list ptSp.pSphT1 (mapT1Table sp.A_sph.toMap) *
       Assn.list ptSp.pSphT2 (mapT2Table sp.A_sph.toMap) *
       Assn.list ptSp.pSphLb (nodeMapLabEnc sp.A_sph) *
       Assn.list ptSp.pSphNodeMask (lcNodeMaskDet sp.A_sph nG) *
       Assn.list ptSp.pSphEdgeCell (lcEdgeCellTabDet sp.sphCells mG) *
       Assn.list ptSp.pSphFace (sp.sphCells.map Cell.face) *
       Assn.list ptSp.pSphNp (sp.sphCells.map fun c => c.ports.length) *
       Assn.list ptSp.pSphPF (sp.sphCells.map Cell.ports).flatten *
       Assn.list ptSp.pSphPO (csrListOffs (sp.sphCells.map Cell.ports)) *
       Assn.list ptSp.pSphVF (sp.sphCells.map Cell.verts).flatten *
       Assn.list ptSp.pSphVO (csrListOffs (sp.sphCells.map Cell.verts)) *
       Assn.list ptSp.pSphEF (sp.sphCells.map Cell.edges).flatten *
       Assn.list ptSp.pSphEO (csrListOffs (sp.sphCells.map Cell.edges)) *
       Assn.list ptSp.pSphFA sp.sphFaceAs *
       Assn.list ptSp.pSphFB sp.sphFaceBs *
       Assn.list ptSp.pSphChord (lcRunSphChordTab idx st)) * Assn.gc := by
    unfold lcRunSphereMapOut lcRunSphereCellsOut
    dsimp only [ptSp, lcRunSphereBuildPtrs]
    rw [hCells, hFAs, hFBs, hChTab]
    dsimp only [LcRunSphereMapInput.cellsIn]
    rw [hAsph, hOpen, hOutF]
    dsimp only [lcRunSphMapIn]
    exact keep_map_gc (Assn.noDebt_list _ _) (Assn.noDebt_list _ _)
  -- 3. LevelsOut → 11 level lists * gc
  have hLvlKeep :
      lcRunSphereLevelsOut (lcRunSphLevelsIn idx st ptCrop ptRect) pLvlBuf ≤
      (Assn.list ptSp.pDVFlat (sp.D.map Cycle.verts).flatten *
       Assn.list ptSp.pDVOffs (csrListOffs (sp.D.map Cycle.verts)) *
       Assn.list ptSp.pDEFlat (sp.D.map Cycle.edges).flatten *
       Assn.list ptSp.pDEOffs (csrListOffs (sp.D.map Cycle.edges)) *
       Assn.list ptSp.pGamFlat sp.Γ.flatten *
       Assn.list ptSp.pGamOffs (csrListOffs sp.Γ) *
       Assn.list ptSp.pInVAll sp.insideV.flatten *
       Assn.list ptSp.pInEAll sp.insideE.flatten *
       Assn.list ptSp.pCoreEAll sp.coreE.flatten *
       Assn.list ptSp.pCoreVTop sp.coreVTop *
       Assn.list ptSp.pCoreETop sp.coreETop) * Assn.gc := by
    unfold lcRunSphereLevelsOut
    dsimp only [ptSp, lcRunSphereBuildPtrs]
    rw [hAllD, hAllGam, hAllInV, hAllInE, hAllCoreE, hCoreVTop, hCoreETop]
    dsimp only [lcRunSphLevelsIn]
    exact keep_levels_gc (Assn.noDebt_list _ _)
  -- 4. Combine descriptor + 3 kept blocks + drop PrepOut
  have h12 := gc_combine hChKeep hMapKeep
  have h123 := gc_combine h12 hLvlKeep
  have hPrepDrop : lcRunSpherePrepOut (lcRunSphPrepIn idx st ptCrop ptRect ptRef) pPrep ≤ Assn.gc :=
    lcRunSph_prepOut_noDebt _ _
  have hpDesc : hp = ptSp.pDesc := rfl
  rw [hDescEq, hpDesc]
  have hTabs :
      Assn.list ptSp.pDesc (lcRunSphereDesc idx st ptSp) *
      (((Assn.list ptSp.pXb sp.Xb * Assn.list ptSp.pYb sp.Yb *
         Assn.list ptSp.pInG1 sp.inG1 * Assn.list ptSp.pInG2 sp.inG2 *
         Assn.list ptSp.pOmC sp.Ωc * Assn.list ptSp.pLam sp.Λ *
         (Assn.list ptSp.pW1Phi sp.W1.Φ * Assn.list ptSp.pW1Nds sp.W1.nds) *
         (Assn.list ptSp.pS1Phi sp.S1.Φ * Assn.list ptSp.pS1Nds sp.S1.nds) *
         (Assn.list ptSp.pW2Phi sp.W2.Φ * Assn.list ptSp.pW2Nds sp.W2.nds) *
         (Assn.list ptSp.pS2Phi sp.S2.Φ * Assn.list ptSp.pS2Nds sp.S2.nds)) *
        (Assn.list ptSp.pSphT0 (mapT0Table sp.A_sph.toMap) *
         Assn.list ptSp.pSphT1 (mapT1Table sp.A_sph.toMap) *
         Assn.list ptSp.pSphT2 (mapT2Table sp.A_sph.toMap) *
         Assn.list ptSp.pSphLb (nodeMapLabEnc sp.A_sph) *
         Assn.list ptSp.pSphNodeMask (lcNodeMaskDet sp.A_sph nG) *
         Assn.list ptSp.pSphEdgeCell (lcEdgeCellTabDet sp.sphCells mG) *
         Assn.list ptSp.pSphFace (sp.sphCells.map Cell.face) *
         Assn.list ptSp.pSphNp (sp.sphCells.map fun c => c.ports.length) *
         Assn.list ptSp.pSphPF (sp.sphCells.map Cell.ports).flatten *
         Assn.list ptSp.pSphPO (csrListOffs (sp.sphCells.map Cell.ports)) *
         Assn.list ptSp.pSphVF (sp.sphCells.map Cell.verts).flatten *
         Assn.list ptSp.pSphVO (csrListOffs (sp.sphCells.map Cell.verts)) *
         Assn.list ptSp.pSphEF (sp.sphCells.map Cell.edges).flatten *
         Assn.list ptSp.pSphEO (csrListOffs (sp.sphCells.map Cell.edges)) *
         Assn.list ptSp.pSphFA sp.sphFaceAs *
         Assn.list ptSp.pSphFB sp.sphFaceBs *
         Assn.list ptSp.pSphChord (lcRunSphChordTab idx st))) *
       (Assn.list ptSp.pDVFlat (sp.D.map Cycle.verts).flatten *
        Assn.list ptSp.pDVOffs (csrListOffs (sp.D.map Cycle.verts)) *
        Assn.list ptSp.pDEFlat (sp.D.map Cycle.edges).flatten *
        Assn.list ptSp.pDEOffs (csrListOffs (sp.D.map Cycle.edges)) *
        Assn.list ptSp.pGamFlat sp.Γ.flatten *
        Assn.list ptSp.pGamOffs (csrListOffs sp.Γ) *
        Assn.list ptSp.pInVAll sp.insideV.flatten *
        Assn.list ptSp.pInEAll sp.insideE.flatten *
        Assn.list ptSp.pCoreEAll sp.coreE.flatten *
        Assn.list ptSp.pCoreVTop sp.coreVTop *
        Assn.list ptSp.pCoreETop sp.coreETop)) =
      lcRunSphereTabs idx st ptSp := by
    unfold lcRunSphereTabs; dsimp only; simp only [mul_assoc]; rfl
  calc lcRunSpherePrepOut _ pPrep *
          lcRunSphereChordsOut _ _ pDescBuf *
          lcRunSphereMapOut _ pMapBuf hEL *
          lcRunSphereLevelsOut _ pLvlBuf *
          Assn.list ptSp.pDesc (lcRunSphereDesc idx st ptSp)
      = Assn.list ptSp.pDesc (lcRunSphereDesc idx st ptSp) *
        (lcRunSphereChordsOut _ _ pDescBuf *
         lcRunSphereMapOut _ pMapBuf hEL *
         lcRunSphereLevelsOut _ pLvlBuf) *
        lcRunSpherePrepOut _ pPrep := by ac_rfl
    _ ≤ Assn.list ptSp.pDesc (lcRunSphereDesc idx st ptSp) *
        (_ * Assn.gc) * Assn.gc :=
        Assn.mul_le_mul_of_le (Assn.mul_le_mul_of_le le_rfl h123) hPrepDrop
    _ = lcRunSphereTabs idx st ptSp * (Assn.gc * Assn.gc) := by
        rw [← hTabs]; ac_rfl
    _ = lcRunSphereTabs idx st ptSp * Assn.gc := by rw [Assn.gc_mul_gc]

end

end SplitLemmas

end MinorDecomp
