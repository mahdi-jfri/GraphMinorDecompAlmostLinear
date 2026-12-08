/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MinorDecomp.Nest.BandAlgoLetterHandleRunSphereLevelSpecs
import WordRAM.Sep.Tactic
import MinorDecomp.Wram.FastArithHook

/-!
# Stage (d), Item 7a: Verification of `lhRunSphPrepRays`

Proves `lhRunSphPrepRays_le_block` and `lhRunSphPrepRays_meets`, verifying that
`lhRunSphPrepRays` extracts cycle `C_{g + 1 + i}` and the 8 radial paths of level `i` from
`encParts cylPs` into a tight buffer `pBuf` in linear time `lhRunSphPrepRaysCost`.
-/

namespace MinorDecomp

open WordRAM WordRAM.Sep WordRAM.Std MinorDecomp.Nest MinorDecomp.Wall MinorDecomp.Wram

private lemma lhRun_listArrAssn_snoc' (ps : List ℕ) (ls : List (List ℕ)) (p : ℕ) (l : List ℕ)
    (hlen : ps.length = ls.length) :
    lhRunListArrAssn (ps ++ [p]) (ls ++ [l]) = lhRunListArrAssn ps ls * Assn.list p l := by
  induction ps generalizing ls with
  | nil =>
    cases ls with
    | nil =>
      have hemp : Assn.emp = (1 : Assn) := rfl
      simp only [List.nil_append, lhRunListArrAssn, hemp, mul_one, one_mul]
    | cons _ _ => simp at hlen
  | cons a ps ih =>
    cases ls with
    | nil => simp at hlen
    | cons b ls =>
      simp only [List.cons_append, lhRunListArrAssn]
      rw [ih ls (by simpa using hlen), mul_assoc]

/-- Collapse the copied cycle `Ci`, 8 radial paths, and trailing free space back into
`Assn.block pBuf x.cap`. -/
public lemma lhRunSphPrepRays_le_block (x : LhRunSphPrepRaysInput) (pBuf : ℕ)
    (hCap : lhRunSphPrepRayOff x 8 ≤ x.cap) :
    let Ci := lhRunSphPrepRing x
    let rads := lhRunSphPrepRads x
    let used := lhRunSphPrepRayOff x 8
    Assn.list pBuf Ci.verts * Assn.list (pBuf + Ci.verts.length) Ci.edges *
      lhRunListArrAssn (lhRunSphPrepRadVPtrs x pBuf) (rads.map Path.verts) *
      lhRunListArrAssn (lhRunSphPrepRadEPtrs x pBuf) (rads.map Path.edges) *
      Assn.free (pBuf + used) (x.cap - used) ≤
    Assn.block pBuf x.cap := by
  dsimp only
  wr_set Ci := lhRunSphPrepRing x
  wr_set rads := lhRunSphPrepRads x
  have hR8 : rads.length = 8 := rfl
  have hPref : ∀ k ≤ 8,
      Assn.list pBuf Ci.verts * Assn.list (pBuf + Ci.verts.length) Ci.edges *
      lhRunListArrAssn ((lhRunSphPrepRadVPtrs x pBuf).take k) ((rads.map Path.verts).take k) *
      lhRunListArrAssn ((lhRunSphPrepRadEPtrs x pBuf).take k) ((rads.map Path.edges).take k) ≤
      Assn.block pBuf (lhRunSphPrepRayOff x k) := by
    intro k hk
    induction k with
    | zero =>
      have hemp : Assn.emp = (1 : Assn) := rfl
      simp only [List.take_zero, lhRunListArrAssn, lhRunSphPrepRayOff, List.map_nil, List.sum_nil,
        Nat.add_zero, hemp, mul_one]
      calc Assn.list pBuf Ci.verts * Assn.list (pBuf + Ci.verts.length) Ci.edges
            ≤ Assn.block pBuf Ci.verts.length * Assn.block (pBuf + Ci.verts.length) Ci.edges.length :=
          mul_le_mul' (Assn.list_le_block rfl) (Assn.list_le_block rfl)
        _ = Assn.block pBuf (Ci.verts.length + Ci.edges.length) := (Assn.block_add _ _ _).symm
    | succ j ih =>
      have hj : j < 8 := by wr_omega
      have hOffSucc : lhRunSphPrepRayOff x (j + 1) =
          lhRunSphPrepRayOff x j + ((rads[j]'(by wr_omega)).verts.length + (rads[j]'(by wr_omega)).edges.length) := by
        dsimp only [lhRunSphPrepRayOff, rads]
        rw [List.take_succ_eq_append_getElem (show j < (lhRunSphPrepRads x).length by exact hR8 ▸ hj),
          List.map_append, List.map_singleton, List.sum_append, List.sum_singleton]
        wr_omega
      rw [List.take_succ_eq_append_getElem (by simp [lhRunSphPrepRadVPtrs]; wr_omega),
        List.take_succ_eq_append_getElem (by simp [hR8]; wr_omega),
        List.take_succ_eq_append_getElem (by simp [lhRunSphPrepRadEPtrs]; wr_omega),
        List.take_succ_eq_append_getElem (by simp [hR8]; wr_omega),
        lhRun_listArrAssn_snoc' _ _ _ _ (by simp [lhRunSphPrepRadVPtrs, hR8]),
        lhRun_listArrAssn_snoc' _ _ _ _ (by simp [lhRunSphPrepRadEPtrs, hR8])]
      have hVP : (lhRunSphPrepRadVPtrs x pBuf)[j]'(by simp [lhRunSphPrepRadVPtrs]; wr_omega) =
          pBuf + lhRunSphPrepRayOff x j := by simp [lhRunSphPrepRadVPtrs]
      have hEP : (lhRunSphPrepRadEPtrs x pBuf)[j]'(by simp [lhRunSphPrepRadEPtrs]; wr_omega) =
          pBuf + lhRunSphPrepRayOff x j + (rads[j]'(by wr_omega)).verts.length := by
        simp only [lhRunSphPrepRadEPtrs, List.getElem_map, List.getElem_range]
        rw [List.getD_eq_getElem _ _ (show j < (lhRunSphPrepRads x).length by exact hR8 ▸ hj)]
      rw [hVP, hEP]
      simp only [List.getElem_map]
      calc _ = (Assn.list pBuf Ci.verts * Assn.list (pBuf + Ci.verts.length) Ci.edges *
                lhRunListArrAssn ((lhRunSphPrepRadVPtrs x pBuf).take j) ((rads.map Path.verts).take j) *
                lhRunListArrAssn ((lhRunSphPrepRadEPtrs x pBuf).take j) ((rads.map Path.edges).take j)) *
               (Assn.list (pBuf + lhRunSphPrepRayOff x j) (rads[j]'(by wr_omega)).verts *
                Assn.list (pBuf + lhRunSphPrepRayOff x j + (rads[j]'(by wr_omega)).verts.length)
                  (rads[j]'(by wr_omega)).edges) := by ac_rfl
        _ ≤ Assn.block pBuf (lhRunSphPrepRayOff x j) *
            (Assn.block (pBuf + lhRunSphPrepRayOff x j) (rads[j]'(by wr_omega)).verts.length *
             Assn.block (pBuf + lhRunSphPrepRayOff x j + (rads[j]'(by wr_omega)).verts.length)
               (rads[j]'(by wr_omega)).edges.length) :=
          mul_le_mul' (ih (by wr_omega))
            (mul_le_mul' (Assn.list_le_block rfl) (Assn.list_le_block rfl))
        _ = Assn.block pBuf (lhRunSphPrepRayOff x (j + 1)) := by
          rw [← Assn.block_add, ← Assn.block_add, hOffSucc]
  have h8 := hPref 8 le_rfl
  rw [List.take_of_length_le (by simp [lhRunSphPrepRadVPtrs]),
    List.take_of_length_le (by simp [hR8]),
    List.take_of_length_le (by simp [lhRunSphPrepRadEPtrs]),
    List.take_of_length_le (by simp [hR8])] at h8
  calc _ ≤ Assn.block pBuf (lhRunSphPrepRayOff x 8) *
           Assn.block (pBuf + lhRunSphPrepRayOff x 8) (x.cap - lhRunSphPrepRayOff x 8) :=
        mul_le_mul' h8 (Assn.list_le_block (by simp))
    _ = Assn.block pBuf x.cap := by rw [← Assn.block_add, Nat.add_sub_of_le hCap]

/-! ## Pure Helpers for `lhRunSphPrepRays_meets` -/

private lemma lhRun_set_pad8 (xs : List ℕ) (h8 : xs.length = 8) (j : ℕ) (hj : j < 8) :
    (xs.take j ++ List.replicate (8 - j) 0).set j (xs[j]'(by wr_omega)) =
      xs.take (j + 1) ++ List.replicate (8 - (j + 1)) 0 := by
  have hsub : 8 - j = 1 + (8 - (j + 1)) := by wr_omega
  have htlen : (xs.take j).length = j := by simp [h8]; wr_omega
  rw [hsub, List.replicate_add, List.replicate_one, List.set_append]
  simp only [htlen, lt_self_iff_false, ↓reduceIte, Nat.sub_self, List.cons_append, List.nil_append,
    List.set_cons_zero]
  rw [List.take_succ_eq_append_getElem (by wr_omega), List.append_assoc, List.singleton_append]

private lemma lhRunSphPrepRayOff_mono (x : LhRunSphPrepRaysInput) {u v : ℕ} (h : u ≤ v) :
    lhRunSphPrepRayOff x u ≤ lhRunSphPrepRayOff x v := by
  induction h with
  | refl => exact le_rfl
  | @step m _ ih =>
    dsimp only [lhRunSphPrepRayOff] at ih ⊢
    by_cases hlt : m < (lhRunSphPrepRads x).length
    · rw [List.take_succ_eq_append_getElem hlt, List.map_append, List.sum_append]; wr_omega
    · rw [List.take_of_length_le (by wr_omega : (lhRunSphPrepRads x).length ≤ m + 1)]
      rw [List.take_of_length_le (by wr_omega : (lhRunSphPrepRads x).length ≤ m)] at ih
      exact ih

private lemma lhRunSphPrepRayOff_zero (x : LhRunSphPrepRaysInput) :
    lhRunSphPrepRayOff x 0 = (lhRunSphPrepRing x).verts.length + (lhRunSphPrepRing x).edges.length := by
  simp [lhRunSphPrepRayOff]

private lemma lhRunSphPrepRayOff_succ (x : LhRunSphPrepRaysInput) {j : ℕ} (hj : j < 8) :
    let qJ := (lhRunSphPrepRayIdxs x)[j]'(by simp [lhRunSphPrepRayIdxs]; wr_omega)
    lhRunSphPrepRayOff x (j + 1) = lhRunSphPrepRayOff x j +
      (x.cylPs.getD (9 + 2 * x.s + qJ) []).length +
      (x.cylPs.getD (9 + 2 * x.s + x.K + qJ) []).length := by
  dsimp only [lhRunSphPrepRayOff]
  rw [List.take_succ_eq_append_getElem (by simp [lhRunSphPrepRads, lhRunSphPrepRayIdxs]; wr_omega),
    List.map_append, List.map_singleton, List.sum_append, List.sum_singleton]
  simp only [lhRunSphPrepRads, List.getElem_map]
  wr_omega

private lemma lhRunSphPrepRayOff_eight (x : LhRunSphPrepRaysInput) :
    lhRunSphPrepRayOff x 8 = (lhRunSphPrepRing x).verts.length + (lhRunSphPrepRing x).edges.length +
      ((lhRunSphPrepRads x).map fun P => P.verts.length + P.edges.length).sum := by
  dsimp only [lhRunSphPrepRayOff]
  rw [List.take_of_length_le (by simp [lhRunSphPrepRads, lhRunSphPrepRayIdxs])]

private lemma lhRunSphPrep_drop_succ (x : LhRunSphPrepRaysInput) {j : ℕ} (hj : j < 8) :
    let qJ := (lhRunSphPrepRayIdxs x)[j]'(by simp [lhRunSphPrepRayIdxs]; wr_omega)
    (((lhRunSphPrepRads x).drop j).map fun P => P.verts.length + P.edges.length).sum =
      (x.cylPs.getD (9 + 2 * x.s + qJ) []).length +
      (x.cylPs.getD (9 + 2 * x.s + x.K + qJ) []).length +
      (((lhRunSphPrepRads x).drop (j + 1)).map fun P => P.verts.length + P.edges.length).sum := by
  rw [List.drop_eq_getElem_cons (by simp [lhRunSphPrepRads, lhRunSphPrepRayIdxs]; wr_omega),
    List.map_cons, List.sum_cons]
  simp only [lhRunSphPrepRads, List.getElem_map]

private lemma lhRunSphPrep_rayIdxs_lt (x : LhRunSphPrepRaysInput)
    (hSelLt : x.sel0.getD (2 + x.i) 0 < x.r ∧ x.sel0.getD (8 * x.n - 3 - x.i) 0 < x.r ∧
      x.sel1.getD (2 + x.i) 0 < x.r ∧ x.sel1.getD (8 * x.n - 3 - x.i) 0 < x.r)
    {j : ℕ} (hj : j < 8) :
    (lhRunSphPrepRayIdxs x)[j]'(by simp [lhRunSphPrepRayIdxs]; wr_omega) < 4 * x.r := by
  rcases j with _ | _ | _ | _ | _ | _ | _ | _ | j <;>
    (try wr_omega) <;>
    simp only [lhRunSphPrepRayIdxs, List.getElem_cons_zero, List.getElem_cons_succ] <;> wr_omega

private lemma lhRunSphPrep_snocV (x : LhRunSphPrepRaysInput) (pBuf : ℕ) {j : ℕ} (hj : j < 8) :
    let qJ := (lhRunSphPrepRayIdxs x)[j]'(by simp [lhRunSphPrepRayIdxs]; wr_omega)
    lhRunListArrAssn ((lhRunSphPrepRadVPtrs x pBuf).take j)
        (((lhRunSphPrepRads x).map Path.verts).take j) *
      Assn.list (pBuf + lhRunSphPrepRayOff x j) (x.cylPs.getD (9 + 2 * x.s + qJ) []) =
    lhRunListArrAssn ((lhRunSphPrepRadVPtrs x pBuf).take (j + 1))
        (((lhRunSphPrepRads x).map Path.verts).take (j + 1)) := by
  rw [List.take_succ_eq_append_getElem (by simp [lhRunSphPrepRadVPtrs]; wr_omega),
    List.take_succ_eq_append_getElem (by simp [lhRunSphPrepRads, lhRunSphPrepRayIdxs]; wr_omega),
    lhRun_listArrAssn_snoc' _ _ _ _ (by simp [lhRunSphPrepRadVPtrs, lhRunSphPrepRads, lhRunSphPrepRayIdxs])]
  simp [lhRunSphPrepRadVPtrs, lhRunSphPrepRads]

private lemma lhRunSphPrep_snocE (x : LhRunSphPrepRaysInput) (pBuf : ℕ) {j : ℕ} (hj : j < 8) :
    let qJ := (lhRunSphPrepRayIdxs x)[j]'(by simp [lhRunSphPrepRayIdxs]; wr_omega)
    lhRunListArrAssn ((lhRunSphPrepRadEPtrs x pBuf).take j)
        (((lhRunSphPrepRads x).map Path.edges).take j) *
      Assn.list (pBuf + lhRunSphPrepRayOff x j + (x.cylPs.getD (9 + 2 * x.s + qJ) []).length)
        (x.cylPs.getD (9 + 2 * x.s + x.K + qJ) []) =
    lhRunListArrAssn ((lhRunSphPrepRadEPtrs x pBuf).take (j + 1))
        (((lhRunSphPrepRads x).map Path.edges).take (j + 1)) := by
  rw [List.take_succ_eq_append_getElem (by simp [lhRunSphPrepRadEPtrs]; wr_omega),
    List.take_succ_eq_append_getElem (by simp [lhRunSphPrepRads, lhRunSphPrepRayIdxs]; wr_omega),
    lhRun_listArrAssn_snoc' _ _ _ _ (by simp [lhRunSphPrepRadEPtrs, lhRunSphPrepRads, lhRunSphPrepRayIdxs])]
  have hjR : j < (lhRunSphPrepRayIdxs x).length := by simp [lhRunSphPrepRayIdxs]; wr_omega
  simp [lhRunSphPrepRadEPtrs, lhRunSphPrepRads, List.getElem?_eq_getElem hjR]

private lemma lhRunSphPrep_sets (x : LhRunSphPrepRaysInput) (pBuf : ℕ)
    (h4rB0 : 4 * x.r ≤ x.b0.length)
    (hSelLt : x.sel0.getD (2 + x.i) 0 < x.r ∧ x.sel0.getD (8 * x.n - 3 - x.i) 0 < x.r ∧
      x.sel1.getD (2 + x.i) 0 < x.r ∧ x.sel1.getD (8 * x.n - 3 - x.i) 0 < x.r)
    {j : ℕ} (hj : j < 8) :
    let qJ := (lhRunSphPrepRayIdxs x)[j]'(by simp [lhRunSphPrepRayIdxs]; wr_omega)
    let vPtrs := lhRunSphPrepRadVPtrs x pBuf
    let ePtrs := lhRunSphPrepRadEPtrs x pBuf
    let vLens := ((lhRunSphPrepRads x).map Path.verts).map List.length
    let bVals := lhRunSphPrepBVals x
    have hqLt : qJ < x.b0.length := lt_of_lt_of_le (lhRunSphPrep_rayIdxs_lt x hSelLt hj) h4rB0
    (bVals.take j ++ List.replicate (8 - j) 0).set j (x.b0[qJ]'hqLt) =
      bVals.take (j + 1) ++ List.replicate (8 - (j + 1)) 0 ∧
    (vPtrs.take j ++ List.replicate (8 - j) 0).set j (pBuf + lhRunSphPrepRayOff x j) =
      vPtrs.take (j + 1) ++ List.replicate (8 - (j + 1)) 0 ∧
    (vLens.take j ++ List.replicate (8 - j) 0).set j (x.cylPs.getD (9 + 2 * x.s + qJ) []).length =
      vLens.take (j + 1) ++ List.replicate (8 - (j + 1)) 0 ∧
    (ePtrs.take j ++ List.replicate (8 - j) 0).set j
        (pBuf + lhRunSphPrepRayOff x j + (x.cylPs.getD (9 + 2 * x.s + qJ) []).length) =
      ePtrs.take (j + 1) ++ List.replicate (8 - (j + 1)) 0 := by
  intro qJ vPtrs ePtrs vLens bVals hqLt
  have hjR : j < (lhRunSphPrepRayIdxs x).length := by simp [lhRunSphPrepRayIdxs]; wr_omega
  refine ⟨?_, ?_, ?_, ?_⟩
  · have h := lhRun_set_pad8 bVals (by simp [bVals, lhRunSphPrepBVals, lhRunSphPrepRayIdxs]) j hj
    have hb : bVals[j]'(by simp [bVals, lhRunSphPrepBVals, lhRunSphPrepRayIdxs]; wr_omega) =
        x.b0[qJ]'hqLt := by
      simp [bVals, lhRunSphPrepBVals, qJ, List.getElem?_eq_getElem hqLt]
    rwa [hb] at h
  · simpa [vPtrs, lhRunSphPrepRadVPtrs] using
      lhRun_set_pad8 vPtrs (by simp [vPtrs, lhRunSphPrepRadVPtrs]) j hj
  · simpa [vLens, lhRunSphPrepRads, qJ] using
      lhRun_set_pad8 vLens (by simp [vLens, lhRunSphPrepRads, lhRunSphPrepRayIdxs]) j hj
  · have h := lhRun_set_pad8 ePtrs (by simp [ePtrs, lhRunSphPrepRadEPtrs]) j hj
    have he : ePtrs[j]'(by simp [ePtrs, lhRunSphPrepRadEPtrs]; wr_omega) =
        pBuf + lhRunSphPrepRayOff x j + (x.cylPs.getD (9 + 2 * x.s + qJ) []).length := by
      simp [ePtrs, lhRunSphPrepRadEPtrs, lhRunSphPrepRads, qJ, List.getElem?_eq_getElem hjR]
    rwa [he] at h

private lemma lhRunSphPrep_rayEq (x : LhRunSphPrepRaysInput)
    (hSel0 : 2 + x.i < x.sel0.length ∧ 8 * x.n - 3 - x.i < x.sel0.length)
    (hSel1 : 2 + x.i < x.sel1.length ∧ 8 * x.n - 3 - x.i < x.sel1.length) :
    let a := 2 + x.i; let b := 8 * x.n - 3 - x.i
    ((((((((List.replicate 8 0).set 0 (x.sel0[a]'hSel0.1)).set 1
      (x.sel0[b]'hSel0.2)).set 2 (x.r + x.sel1[a]'hSel1.1)).set 3
      (x.r + x.sel1[b]'hSel1.2)).set 4 (3 * x.r - 1 - x.sel0[a]'hSel0.1)).set 5
      (3 * x.r - 1 - x.sel0[b]'hSel0.2)).set 6 (4 * x.r - 1 - x.sel1[a]'hSel1.1)).set 7
      (4 * x.r - 1 - x.sel1[b]'hSel1.2) = lhRunSphPrepRayIdxs x := by
  simp only [lhRunSphPrepRayIdxs,
    List.getD_eq_getElem x.sel0 0 hSel0.1, List.getD_eq_getElem x.sel0 0 hSel0.2,
    List.getD_eq_getElem x.sel1 0 hSel1.1, List.getD_eq_getElem x.sel1 0 hSel1.2]
  rfl

private lemma lhRunSphPrep_lens8 (x : LhRunSphPrepRaysInput) (pBuf : ℕ) :
    (lhRunSphPrepRayIdxs x).length = 8 ∧
    (lhRunSphPrepRads x).length = 8 ∧
    (lhRunSphPrepRadVPtrs x pBuf).length = 8 ∧
    (lhRunSphPrepRadEPtrs x pBuf).length = 8 ∧
    (((lhRunSphPrepRads x).map Path.verts).map List.length).length = 8 ∧
    (lhRunSphPrepBVals x).length = 8 := by
  simp [lhRunSphPrepRayIdxs, lhRunSphPrepRads, lhRunSphPrepRadVPtrs,
    lhRunSphPrepRadEPtrs, lhRunSphPrepBVals]

private lemma lhRunSphPrep_ringEq (x : LhRunSphPrepRaysInput) :
    (lhRunSphPrepRing x).verts = x.cylPs.getD (9 + x.g + 1 + x.i) [] ∧
    (lhRunSphPrepRing x).edges = x.cylPs.getD (9 + x.s + x.g + 1 + x.i) [] :=
  ⟨rfl, rfl⟩

private lemma lhRunSphPrep_metaSplit (pMeta : ℕ) :
    Assn.free pMeta 79 =
      Assn.list pMeta [0, 0, 0] *
      Assn.free (pMeta + 3) 8 * Assn.free (pMeta + 11) 8 *
      Assn.free (pMeta + 19) 8 * Assn.free (pMeta + 27) 8 *
      Assn.list (pMeta + 35) (List.replicate 8 0) *
      Assn.free (pMeta + 43) 2 * Assn.free (pMeta + 45) 2 *
      Assn.free (pMeta + 47) 32 := by
  rw [show (79 : ℕ) = 3 + (8 + (8 + (8 + (8 + (8 + (2 + (2 + 32))))))) by wr_omega]
  repeat rw [lhRunSph_free_peel]
  simp only [← mul_assoc]
  rfl

private lemma lhRunSph_partStarts_length (off : ℕ) (ls : List (List ℕ)) :
    (partStarts off ls).length = ls.length + 1 := by
  induction ls generalizing off with
  | nil => rfl
  | cons a t ih => simp [partStarts, ih]

private lemma lhRunSph_cylPs_len_le_encParts (ls : List (List ℕ)) :
    ls.length < (encParts ls).length := by
  simp only [encParts, List.length_cons, List.length_append, lhRunSph_partStarts_length]
  wr_omega

section PrepRaysProof

attribute [local irreducible] encParts lhRunSphPrepRayIdxs lhRunSphPrepRing lhRunSphPrepRads
  lhRunSphPrepBVals lhRunSphPrepRayOff lhRunSphPrepRadVPtrs lhRunSphPrepRadEPtrs

set_option maxHeartbeats 800000 in
/-- Verification of `lhRunSphPrepRays`. -/
public theorem lhRunSphPrepRays_meets {w : ℕ} {p : Program} {fn copyPartP : ℕ}
    (hfn : p.procs[fn]? = some (lhRunSphPrepRays copyPartP))
    (hCp : Meets w p copyPartP ((lhRunCopyEncPartSpec w).withCost fun x _ =>
      lhRunCopyEncPartCost (x.ls.getD x.idx []).length)) :
    Meets w p fn ((lhRunSphPrepRaysSpec w).withCost fun x _ => lhRunSphPrepRaysCost x) := by
  sep_enter x with hVal
  obtain ⟨hCiV, hCiE, hSel0, hSel1, hSelLt, h4rK, h4rB0, hRayPs, hCap,
    hpCyl, hpSel0, hpSel1, hpB0, hpMeta, hpBuf, hBounds⟩ := hVal
  dsimp only [lhRunSphPrepRaysCost] at *
  wr_set a := 2 + x.i; wr_set b := 8 * x.n - 3 - x.i
  wr_set Ci := lhRunSphPrepRing x
  wr_set rads := lhRunSphPrepRads x
  wr_set rayIdxs := lhRunSphPrepRayIdxs x
  wr_set vPtrs := lhRunSphPrepRadVPtrs x pBuf
  wr_set ePtrs := lhRunSphPrepRadEPtrs x pBuf
  wr_set vLens := (rads.map Path.verts).map List.length
  wr_set bVals := lhRunSphPrepBVals x
  have hRay8 : rayIdxs.length = 8 := (lhRunSphPrep_lens8 x pBuf).1
  have hRad8 : rads.length = 8 := (lhRunSphPrep_lens8 x pBuf).2.1
  have hVP8 : vPtrs.length = 8 := (lhRunSphPrep_lens8 x pBuf).2.2.1
  have hEP8 : ePtrs.length = 8 := (lhRunSphPrep_lens8 x pBuf).2.2.2.1
  have hVL8 : vLens.length = 8 := (lhRunSphPrep_lens8 x pBuf).2.2.2.2.1
  have hBV8 : bVals.length = 8 := (lhRunSphPrep_lens8 x pBuf).2.2.2.2.2
  have ⟨hCiVeq, hCiEeq⟩ := lhRunSphPrep_ringEq x
  have hCiVLen : (x.cylPs.getD (9 + x.g + 1 + x.i) []).length = Ci.verts.length :=
    congrArg List.length hCiVeq.symm
  have hCiELen : (x.cylPs.getD (9 + x.s + x.g + 1 + x.i) []).length = Ci.edges.length :=
    congrArg List.length hCiEeq.symm
  have hPsLt : x.cylPs.length < 2 ^ w :=
    lt_trans (lhRunSph_cylPs_len_le_encParts x.cylPs) (by wr_omega)
  have hs0aLt : x.sel0[2 + x.i]'hSel0.1 < x.r := by
    rw [← List.getD_eq_getElem x.sel0 0 hSel0.1]; exact hSelLt.1
  have hs0bLt : x.sel0[8 * x.n - 3 - x.i]'hSel0.2 < x.r := by
    rw [← List.getD_eq_getElem x.sel0 0 hSel0.2]; exact hSelLt.2.1
  have hs1aLt : x.sel1[2 + x.i]'hSel1.1 < x.r := by
    rw [← List.getD_eq_getElem x.sel1 0 hSel1.1]; exact hSelLt.2.2.1
  have hs1bLt : x.sel1[8 * x.n - 3 - x.i]'hSel1.2 < x.r := by
    rw [← List.getD_eq_getElem x.sel1 0 hSel1.2]; exact hSelLt.2.2.2
  sep_apply lhRunSphPrep_metaSplit pMeta
  iterate 6 sep_step
  subst_vars
  iterate 9 sep_step
  sep_apply congrArg (Assn.list (pMeta + 35)) (lhRunSphPrep_rayEq x hSel0 hSel1)
  have hOff0 : lhRunSphPrepRayOff x 0 = Ci.verts.length + Ci.edges.length :=
    lhRunSphPrepRayOff_zero x
  have hCiLe : (x.cylPs.getD (9 + x.g + 1 + x.i) []).length +
      (x.cylPs.getD (9 + x.s + x.g + 1 + x.i) []).length ≤ x.cap := by
    have := lhRunSphPrepRayOff_mono x (Nat.zero_le 8); rw [hCiVeq, hCiEeq] at hOff0; wr_omega
  sep_step from (⟨x.cylPs, 9 + x.g + 1 + x.i, x.cap⟩ : LhRunCopyEncPartInput)
  sep_step
  sep_step from (⟨x.cylPs, 9 + x.s + x.g + 1 + x.i,
    x.cap - (x.cylPs.getD (9 + x.g + 1 + x.i) []).length⟩ : LhRunCopyEncPartInput)
  iterate 4 sep_step
  subst_vars
  have hMeta3 :
      ((([0, 0, 0].set 0 pBuf).set 1 (pBuf + (x.cylPs.getD (9 + x.g + 1 + x.i) []).length)).set 2
        (x.cylPs.getD (9 + x.g + 1 + x.i) []).length) =
      [pBuf, pBuf + Ci.verts.length, Ci.verts.length] := by rw [hCiVeq]; rfl
  sep_apply congrArg (Assn.list pMeta) hMeta3
  sep_apply (show Assn.list pBuf (x.cylPs.getD (9 + x.g + 1 + x.i) []) *
      Assn.list (pBuf + (x.cylPs.getD (9 + x.g + 1 + x.i) []).length)
        (x.cylPs.getD (9 + x.s + x.g + 1 + x.i) []) =
      Assn.list pBuf Ci.verts * Assn.list (pBuf + Ci.verts.length) Ci.edges by
    rw [hCiVeq, hCiEeq])
  let prefVP (j : ℕ) : List ℕ := vPtrs.take j ++ List.replicate (8 - j) 0
  let prefVL (j : ℕ) : List ℕ := vLens.take j ++ List.replicate (8 - j) 0
  let prefEP (j : ℕ) : List ℕ := ePtrs.take j ++ List.replicate (8 - j) 0
  let prefBV (j : ℕ) : List ℕ := bVals.take j ++ List.replicate (8 - j) 0
  sep_apply (show Assn.free (pMeta + 3) 8 = Assn.list (pMeta + 3) (prefVP 0) by rfl)
  sep_apply (show Assn.free (pMeta + 11) 8 = Assn.list (pMeta + 11) (prefVL 0) by rfl)
  sep_apply (show Assn.free (pMeta + 19) 8 = Assn.list (pMeta + 19) (prefEP 0) by rfl)
  sep_apply (show Assn.free (pMeta + 27) 8 = Assn.list (pMeta + 27) (prefBV 0) by rfl)
  sep_apply (show Assn.free
        (pBuf + (x.cylPs.getD (9 + x.g + 1 + x.i) []).length +
          (x.cylPs.getD (9 + x.s + x.g + 1 + x.i) []).length)
        (x.cap - (x.cylPs.getD (9 + x.g + 1 + x.i) []).length -
          (x.cylPs.getD (9 + x.s + x.g + 1 + x.i) []).length) =
      lhRunListArrAssn (vPtrs.take 0) ((rads.map Path.verts).take 0) *
      lhRunListArrAssn (ePtrs.take 0) ((rads.map Path.edges).take 0) *
      Assn.free (pBuf + lhRunSphPrepRayOff x 0) (x.cap - lhRunSphPrepRayOff x 0) by
    have hemp : Assn.emp = (1 : Assn) := rfl
    simp only [List.take_zero, lhRunListArrAssn, hemp, one_mul]
    rw [hOff0, hCiVeq, hCiEeq]; congr 1 <;> wr_omega)
  sep_apply (show Assn.free (pMeta + 47) 32 =
      Assn.block (pMeta + 47) 0 * Assn.free (pMeta + 47 + 4 * 0) (4 * (8 - 0)) by
    have h0 : Assn.block (pMeta + 47) 0 = 1 := Assn.block_zero _
    simp [h0])
  let remCost (j : ℕ) : ℕ :=
    65 * (((rads.drop j).map fun P => P.verts.length + P.edges.length).sum) + 460 * (8 - j) + 40
  sep_for (fun j (st : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) =>
    ⟨[pCyl, x.s, x.K, x.r, x.n, x.g, x.i, pSel0, pSel1, pB0, pMeta, pBuf,
      a, b, x.sel0[a]'hSel0.1, x.sel0[b]'hSel0.2, x.sel1[a]'hSel1.1, x.sel1[b]'hSel1.2,
      pBuf + lhRunSphPrepRayOff x j, Ci.verts.length, pBuf + Ci.verts.length, Ci.edges.length,
      j, st.1, st.2.1, st.2.2.1, st.2.2.2.1, st.2.2.2.2.1, st.2.2.2.2.2],
     j ≤ 8, remCost j,
     [Assn.list pCyl (encParts x.cylPs), Assn.list pSel0 x.sel0, Assn.list pSel1 x.sel1,
      Assn.list pB0 x.b0,
      Assn.list pMeta [pBuf, pBuf + Ci.verts.length, Ci.verts.length],
      Assn.list (pMeta + 3) (prefVP j), Assn.list (pMeta + 11) (prefVL j),
      Assn.list (pMeta + 19) (prefEP j), Assn.list (pMeta + 27) (prefBV j),
      Assn.list (pMeta + 35) rayIdxs,
      Assn.block (pMeta + 43) 2, Assn.block (pMeta + 45) 2,
      Assn.block (pMeta + 47) (4 * j), Assn.free (pMeta + 47 + 4 * j) (4 * (8 - j)),
      Assn.list pBuf Ci.verts, Assn.list (pBuf + Ci.verts.length) Ci.edges,
      lhRunListArrAssn (vPtrs.take j) ((rads.map Path.verts).take j),
      lhRunListArrAssn (ePtrs.take j) ((rads.map Path.edges).take j),
      Assn.free (pBuf + lhRunSphPrepRayOff x j) (x.cap - lhRunSphPrepRayOff x j)]⟩)
    with ⟨q0, bv0, pV0, lV0, pE0, lE0⟩
  · have hj : j < 8 := by wr_omega
    have hqLt4r : rayIdxs[j]'(by wr_omega) < 4 * x.r := lhRunSphPrep_rayIdxs_lt x hSelLt hj
    have hOffSucc := lhRunSphPrepRayOff_succ x hj
    have hOff1Le : lhRunSphPrepRayOff x (j + 1) ≤ x.cap :=
      le_trans (lhRunSphPrepRayOff_mono x (by wr_omega : j + 1 ≤ 8)) hCap
    have hTmpSp : Assn.free (pMeta + 47 + 4 * j) (4 * (8 - j)) =
        Assn.free (pMeta + 47 + 4 * j) 2 * Assn.free (pMeta + 49 + 4 * j) 2 *
        Assn.free (pMeta + 47 + 4 * (j + 1)) (4 * (8 - (j + 1))) := by
      rw [show 4 * (8 - j) = 2 + (2 + 4 * (8 - (j + 1))) by wr_omega,
        lhRunSph_free_peel (pMeta + 47 + 4 * j) 2,
        lhRunSph_free_peel (pMeta + 47 + 4 * j + 2) 2, ← mul_assoc]
      rw [show pMeta + 47 + 4 * j + 2 = pMeta + 49 + 4 * j by wr_omega,
        show pMeta + 49 + 4 * j + 2 = pMeta + 47 + 4 * (j + 1) by wr_omega]
    sep_apply hTmpSp
    have ⟨hBVset, hVPset, hVLset, hEPset⟩ := lhRunSphPrep_sets x pBuf h4rB0 hSelLt hj
    have hPVLen : (prefVP j).length = 8 := by simp [prefVP, hVP8]; wr_omega
    have hVLLen : (prefVL j).length = 8 := by simp [prefVL, hVL8]; wr_omega
    have hPELen : (prefEP j).length = 8 := by simp [prefEP, hEP8]; wr_omega
    have hBVLen : (prefBV j).length = 8 := by simp [prefBV, hBV8]; wr_omega
    iterate 4 sep_step
    subst_vars
    sep_apply congrArg (Assn.list (pMeta + 27)) hBVset
    wr_set qJ := rayIdxs[j]'(by wr_omega)
    sep_step from (⟨x.cylPs, 9 + 2 * x.s + qJ, x.cap - lhRunSphPrepRayOff x j⟩ : LhRunCopyEncPartInput)
    sep_step
    sep_step from (⟨x.cylPs, 9 + 2 * x.s + x.K + qJ,
      x.cap - lhRunSphPrepRayOff x j - (x.cylPs.getD (9 + 2 * x.s + qJ) []).length⟩ : LhRunCopyEncPartInput)
    subst_vars
    have hTmpGlue : Assn.block (pMeta + 47) (4 * j) * Assn.block (pMeta + 47 + 4 * j) 2 *
        Assn.block (pMeta + 49 + 4 * j) 2 = Assn.block (pMeta + 47) (4 * (j + 1)) := by
      rw [show 4 * (j + 1) = 4 * j + (2 + 2) by wr_omega, Assn.block_add, Assn.block_add, ← mul_assoc]
      rw [show pMeta + 47 + 4 * j + 2 = pMeta + 49 + 4 * j by wr_omega]
    have hDropStep := lhRunSphPrep_drop_succ x hj
    have hFreeNext :
        Assn.free (pBuf + lhRunSphPrepRayOff x j + (x.cylPs.getD (9 + 2 * x.s + qJ) []).length +
            (x.cylPs.getD (9 + 2 * x.s + x.K + qJ) []).length)
          (x.cap - lhRunSphPrepRayOff x j - (x.cylPs.getD (9 + 2 * x.s + qJ) []).length -
            (x.cylPs.getD (9 + 2 * x.s + x.K + qJ) []).length) =
        Assn.free (pBuf + lhRunSphPrepRayOff x (j + 1)) (x.cap - lhRunSphPrepRayOff x (j + 1)) := by
      congr 1 <;> wr_omega
    sep_apply lhRunSphPrep_snocV x pBuf hj
    sep_apply lhRunSphPrep_snocE x pBuf hj
    sep_apply hTmpGlue
    sep_apply hFreeNext
    sep_step
    sep_apply congrArg (Assn.list (pMeta + 3)) hVPset
    sep_step
    sep_apply congrArg (Assn.list (pMeta + 11)) hVLset
    sep_step
    sep_apply congrArg (Assn.list (pMeta + 19)) hEPset
    sep_step
    dsimp only [remCost, lhRunCopyEncPartCost, rads, qJ, rayIdxs] at hDropStep ⊢; wr_omega
  · sep_apply (show Assn.list (pMeta + 3) (prefVP 8) = Assn.list (pMeta + 3) vPtrs by
      simp [prefVP, List.take_of_length_le (by wr_omega : vPtrs.length ≤ 8)])
    sep_apply (show Assn.list (pMeta + 11) (prefVL 8) = Assn.list (pMeta + 11) vLens by
      simp [prefVL, List.take_of_length_le (by wr_omega : vLens.length ≤ 8)])
    sep_apply (show Assn.list (pMeta + 19) (prefEP 8) = Assn.list (pMeta + 19) ePtrs by
      simp [prefEP, List.take_of_length_le (by wr_omega : ePtrs.length ≤ 8)])
    sep_apply (show Assn.list (pMeta + 27) (prefBV 8) = Assn.list (pMeta + 27) bVals by
      simp [prefBV, List.take_of_length_le (by wr_omega : bVals.length ≤ 8)])
    sep_apply (show lhRunListArrAssn (vPtrs.take 8) ((rads.map Path.verts).take 8) =
        lhRunListArrAssn vPtrs (rads.map Path.verts) by
      rw [List.take_of_length_le (by wr_omega), List.take_of_length_le (by rw [List.length_map]; wr_omega)])
    sep_apply (show lhRunListArrAssn (ePtrs.take 8) ((rads.map Path.edges).take 8) =
        lhRunListArrAssn ePtrs (rads.map Path.edges) by
      rw [List.take_of_length_le (by wr_omega), List.take_of_length_le (by rw [List.length_map]; wr_omega)])
    sep_apply (Assn.list_le_block hRay8 : Assn.list (pMeta + 35) rayIdxs ≤ Assn.block (pMeta + 35) 8)
    sep_apply (show Assn.free (pMeta + 47 + 4 * 8) (4 * (8 - 8)) = 1 by rfl)
    have hMetaGlue : Assn.block (pMeta + 35) 8 * Assn.block (pMeta + 43) 2 *
        Assn.block (pMeta + 45) 2 * Assn.block (pMeta + 47) (4 * 8) = Assn.block (pMeta + 35) 44 := by
      rw [show (44 : ℕ) = 8 + (2 + (2 + 32)) by wr_omega, Assn.block_add, Assn.block_add,
        Assn.block_add]
      rw [show pMeta + 35 + 8 = pMeta + 43 by wr_omega,
        show pMeta + 43 + 2 = pMeta + 45 by wr_omega,
        show pMeta + 45 + 2 = pMeta + 47 by wr_omega,
        show (4 * 8 : ℕ) = 32 by rfl]
      ac_rfl
    sep_apply hMetaGlue
    sep_step
    dsimp only [remCost]; wr_omega
  · have hOff8 := lhRunSphPrepRayOff_eight x
    dsimp only [remCost, lhRunCopyEncPartCost, rads] at hOff8 ⊢
    simp only [List.drop_zero]
    rw [hCiVeq, hCiEeq] at hOff8
    wr_omega

end PrepRaysProof

end MinorDecomp
