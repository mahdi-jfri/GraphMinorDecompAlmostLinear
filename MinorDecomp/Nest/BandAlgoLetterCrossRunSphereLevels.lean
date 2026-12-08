/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MinorDecomp.Nest.BandAlgoLetterCrossRunSphereSpecs
import MinorDecomp.Nest.BandAlgoLetterCrossRunSphereFacts4
import WordRAM.Sep.Tactic
import MinorDecomp.Wram.FastArithHook

/-!
# Stage (d) Level Loop (`BandAlgoLetterCrossRunSphereLevels`)

Verifies `lcRunSphereLevels` (Stage (d), Call 21, specified in
`MinorDecomp/Nest/BandAlgoLetterCrossRunSphereSpecs.lean`): a `sep_for` loop over all
`L = 3 * n + 2` levels `i = 0 .. L - 1`, invoking `lcRunSphereLvlCut`, `lcRunSphereLvlSegs`,
and `lcRunSphereLvlTrace` per iteration.
-/

namespace MinorDecomp

open WordRAM WordRAM.Sep WordRAM.Std MinorDecomp.Nest MinorDecomp.Wall MinorDecomp.Wram

/-! ## 1. Prefix, Mask-Length, and Memory-Grouping Helpers -/

private lemma free_peel (q a b : ℕ) :
    Assn.free q (a + b) = Assn.free q a * Assn.free (q + a) b := by
  unfold Assn.free; rw [List.replicate_add, Assn.list_append, List.length_replicate]

private lemma peel_lvl_buf (pLvlBuf L S nG mG : ℕ) :
    let pt := lcRunLevelsBuildPtrs pLvlBuf L S nG mG
    Assn.free pLvlBuf (lcRunSphereLevelsSpace L S nG mG) =
      Assn.free pt.pCutOut 8 * Assn.free pt.pTotals 3 * Assn.free pt.pOutLens 2 *
      Assn.free pt.pRMask nG * Assn.free pt.pReuseScr (lcRunLvlReuseSpace S nG) *
      Assn.free pt.pDVFlat (8 * L * S) * Assn.free pt.pDVOffs (L + 1) *
      Assn.free pt.pDEFlat (8 * L * S) * Assn.free pt.pDEOffs (L + 1) *
      Assn.free pt.pGamFlat (8 * L * S) * Assn.free pt.pGamOffs (L + 1) *
      Assn.free pt.pInVAll (L * nG) * Assn.free pt.pInEAll (L * mG) *
      Assn.free pt.pCoreEAll (L * mG) *
      Assn.free pt.pCoreVTop nG * Assn.free pt.pCoreETop mG := by
  dsimp only [lcRunLevelsBuildPtrs, lcRunLvlReuseSpace]
  have h1 : lcRunSphereLevelsSpace L S nG mG =
      8 + (3 + (2 + (nG + ((278 * S + 159 + nG) +
        (8 * L * S + ((L + 1) + (8 * L * S + ((L + 1) + (8 * L * S + ((L + 1) +
        (L * nG + (L * mG + (L * mG + (nG + mG)))))))))))))) := by
    unfold lcRunSphereLevelsSpace; ring
  rw [h1,
    free_peel pLvlBuf 8,
    free_peel (pLvlBuf + 8) 3,
    show pLvlBuf + 8 + 3 = pLvlBuf + 11 by wr_omega,
    free_peel (pLvlBuf + 11) 2,
    show pLvlBuf + 11 + 2 = pLvlBuf + 13 by wr_omega,
    free_peel (pLvlBuf + 13) nG,
    free_peel (pLvlBuf + 13 + nG) (278 * S + 159 + nG),
    show pLvlBuf + 13 + nG + (278 * S + 159 + nG) = pLvlBuf + 278 * S + 172 + 2 * nG by wr_omega,
    free_peel (pLvlBuf + 278 * S + 172 + 2 * nG) (8 * L * S),
    free_peel (pLvlBuf + 278 * S + 172 + 2 * nG + 8 * L * S) (L + 1),
    show pLvlBuf + 278 * S + 172 + 2 * nG + 8 * L * S + (L + 1) =
      pLvlBuf + 278 * S + 172 + 2 * nG + 8 * L * S + L + 1 by wr_omega,
    free_peel (pLvlBuf + 278 * S + 172 + 2 * nG + 8 * L * S + L + 1) (8 * L * S),
    free_peel (pLvlBuf + 278 * S + 172 + 2 * nG + 8 * L * S + L + 1 + 8 * L * S) (L + 1),
    show pLvlBuf + 278 * S + 172 + 2 * nG + 8 * L * S + L + 1 + 8 * L * S + (L + 1) =
      pLvlBuf + 278 * S + 172 + 2 * nG + 8 * L * S + L + 1 + 8 * L * S + L + 1 by wr_omega,
    free_peel (pLvlBuf + 278 * S + 172 + 2 * nG + 8 * L * S + L + 1 + 8 * L * S + L + 1) (8 * L * S),
    free_peel (pLvlBuf + 278 * S + 172 + 2 * nG + 8 * L * S + L + 1 + 8 * L * S + L + 1 + 8 * L * S) (L + 1),
    show pLvlBuf + 278 * S + 172 + 2 * nG + 8 * L * S + L + 1 + 8 * L * S + L + 1 + 8 * L * S + (L + 1) =
      pLvlBuf + 278 * S + 172 + 2 * nG + 8 * L * S + L + 1 + 8 * L * S + L + 1 + 8 * L * S + L + 1 by wr_omega,
    free_peel (pLvlBuf + 278 * S + 172 + 2 * nG + 8 * L * S + L + 1 + 8 * L * S + L + 1 + 8 * L * S + L + 1) (L * nG),
    free_peel (pLvlBuf + 278 * S + 172 + 2 * nG + 8 * L * S + L + 1 + 8 * L * S + L + 1 + 8 * L * S + L + 1 + L * nG) (L * mG),
    free_peel (pLvlBuf + 278 * S + 172 + 2 * nG + 8 * L * S + L + 1 + 8 * L * S + L + 1 + 8 * L * S + L + 1 + L * nG + L * mG) (L * mG),
    free_peel (pLvlBuf + 278 * S + 172 + 2 * nG + 8 * L * S + L + 1 + 8 * L * S + L + 1 + 8 * L * S + L + 1 + L * nG + L * mG + L * mG) nG]
  simp only [mul_assoc]

private lemma offs_pref_len (xss : List (List ℕ)) {i L : ℕ} (hi : i ≤ L) (hL : xss.length = L) :
    (lcOffsPref (xss.take i) ++ List.replicate (L + 1 - i) 0).length = L + 1 := by
  rw [List.length_append, lcOffsPref_length, List.length_take, List.length_replicate, hL]; wr_omega

private lemma offs_pref_set_step (xss : List (List ℕ)) {i L : ℕ} (hi : i < L)
    (hL : xss.length = L) :
    (lcOffsPref (xss.take i) ++ List.replicate (L + 1 - i) 0).set i
        (xss.take i).flatten.length =
      lcOffsPref (xss.take (i + 1)) ++ List.replicate (L + 1 - (i + 1)) 0 := by
  have h1 : (lcOffsPref (xss.take i)).length = i := by
    rw [lcOffsPref_length, List.length_take, hL]; wr_omega
  rw [glue_set_after (lcOffsPref (xss.take i)) (xss.take i).flatten.length (by wr_omega) h1.symm,
    ← lcOffsPref_append (xss.take i) (xss[i]'(by wr_omega)),
    ← List.take_succ_eq_append_getElem (by wr_omega),
    show L + 1 - i - 1 = L + 1 - (i + 1) by wr_omega]

private lemma offs_pref_set_final (xss : List (List ℕ)) :
    (lcOffsPref xss ++ List.replicate 1 0).set xss.length xss.flatten.length =
      csrListOffs xss := by
  rw [glue_set_after (lcOffsPref xss) xss.flatten.length (by wr_omega) (lcOffsPref_length xss).symm,
    ← csrListOffs_eq_lcOffsPref]
  simp

private lemma take_flatten_step {α : Type*} (xss : List (List α)) {i : ℕ} (hi : i < xss.length) :
    (xss.take (i + 1)).flatten = (xss.take i).flatten ++ xss[i]'hi := by
  rw [List.take_succ_eq_append_getElem hi, List.flatten_append, List.flatten_singleton]

private lemma take_flatten_le (xss : List (List ℕ)) (B : ℕ) (i : ℕ) (hi : i ≤ xss.length)
    (hB : ∀ j (hj : j < xss.length), (xss[j]'hj).length ≤ B) :
    (xss.take i).flatten.length ≤ i * B := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [take_flatten_step xss (by wr_omega), List.length_append]
    have h1 := ih (by wr_omega)
    have h2 := hB i (by wr_omega)
    have h3 : (i + 1) * B = i * B + B := Nat.succ_mul i B
    wr_omega

private lemma take_flatten_eq_mul (xss : List (List ℕ)) (B : ℕ) (i : ℕ) (hi : i ≤ xss.length)
    (hB : ∀ j (hj : j < xss.length), (xss[j]'hj).length = B) :
    (xss.take i).flatten.length = i * B := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [take_flatten_step xss (by wr_omega), List.length_append, ih (by wr_omega), hB i (by wr_omega),
      Nat.succ_mul]

private lemma take_flatten_eq_of_len_eq (xs ys : List (List ℕ)) (i : ℕ)
    (hx : i ≤ xs.length) (hy : i ≤ ys.length)
    (heq : ∀ j (hj : j < i), (xs[j]'(by wr_omega)).length = (ys[j]'(by wr_omega)).length) :
    (xs.take i).flatten.length = (ys.take i).flatten.length := by
  induction i with
  | zero => simp
  | succ k ih =>
    rw [take_flatten_step xs (by wr_omega), take_flatten_step ys (by wr_omega),
      List.length_append, List.length_append,
      ih (by wr_omega) (by wr_omega) (fun j hj => heq j (by wr_omega)), heq k (by wr_omega)]

private lemma list_merge_step (p : ℕ) (pref cur : List ℕ) :
    Assn.list p pref * Assn.list (p + pref.length) cur = Assn.list p (pref ++ cur) := by
  rw [Assn.list_append]

private lemma free_split_slice (q i L m : ℕ) (hi : i < L) :
    Assn.free (q + i * m) ((L - i) * m) =
      Assn.free (q + i * m) m * Assn.free (q + (i + 1) * m) ((L - (i + 1)) * m) := by
  rw [show (L - i) * m = m + (L - (i + 1)) * m by
    have h1 : L - i = (L - (i + 1)) + 1 := by wr_omega
    rw [h1, Nat.succ_mul]; wr_omega, free_peel,
    show q + i * m + m = q + (i + 1) * m by rw [Nat.succ_mul]; wr_omega]

private lemma levels_ro_cut_split (u : LcRunSphereLevelsInput)
    (pCyl pCropDesc pRectDesc pPrepBuf pPasteBuf pCellsBuf : ℕ) :
    lcRunSphereLevelsRO u pCyl pCropDesc pRectDesc pPrepBuf pPasteBuf pCellsBuf =
      (Assn.list pCyl (encParts u.ls) * Assn.list pCropDesc u.dCrop *
       Assn.list pRectDesc u.dRect * Assn.list u.pSelAll u.selAll) *
      lcSepBox (
        let ops := u.sphCells.map Cell.ports
        let ovs := u.sphCells.map Cell.verts
        let oes := u.sphCells.map Cell.edges
        Assn.list u.pBX0 u.bX0 * Assn.list u.pBY0 u.bY0 *
        Assn.list u.pRailsS (Transaction.mk u.rails_S).encode *
        Assn.list (pPrepBuf + 3 * u.nG + 2 * u.mG) (lcRunTxPathOffs u.rails_S) *
        Assn.list (pPasteBuf + lcRunPasteMetaOff) [u.A_sph.F, u.fOpen, u.fOut] *
        Assn.list (pPasteBuf + lcRunPasteSphTabOff u.S 0) (mapT0Table u.A_sph.toMap) *
        Assn.list (pPasteBuf + lcRunPasteSphTabOff u.S 1) (mapT1Table u.A_sph.toMap) *
        Assn.list (pPasteBuf + lcRunPasteSphTabOff u.S 2) (mapT2Table u.A_sph.toMap) *
        Assn.list (pPasteBuf + lcRunPasteSphTabOff u.S 3) (nodeMapLabEnc u.A_sph) *
        Assn.list pCellsBuf [u.sphCells.length, ops.flatten.length, ovs.flatten.length, oes.flatten.length] *
        Assn.list (pCellsBuf + 4) (lcNodeMaskDet u.A_sph u.nG) *
        Assn.list (pCellsBuf + u.S + 4) (lcEdgeCellTabDet u.sphCells u.mG) *
        Assn.list (pCellsBuf + 18 * u.S + 5) ovs.flatten *
        Assn.list (pCellsBuf + 22 * u.S + 5) (csrListOffs ovs) *
        Assn.list (pCellsBuf + 26 * u.S + 6) oes.flatten *
        Assn.list (pCellsBuf + 30 * u.S + 6) (csrListOffs oes) *
        Assn.list (pCellsBuf + 34 * u.S + 7) u.sphFaceAs *
        Assn.list (pCellsBuf + 42 * u.S + 7) u.sphChord) := by
  rw [lcSepBox_eq]; unfold lcRunSphereLevelsRO; dsimp only; ac_rfl

private lemma levels_ro_segs_split (u : LcRunSphereLevelsInput) (i : ℕ)
    (pCyl pCropDesc pRectDesc pPrepBuf pPasteBuf pCellsBuf pCutOut : ℕ) :
    lcRunSphereLevelsRO u pCyl pCropDesc pRectDesc pPrepBuf pPasteBuf pCellsBuf *
      Assn.list pCutOut (u.cutIn i (List.replicate 8 0)).cutOut =
      lcRunLvlSegsRO (u.segsIn i) pCyl pCropDesc pRectDesc pPrepBuf pCutOut *
      lcSepBox (
        let ops := u.sphCells.map Cell.ports
        let ovs := u.sphCells.map Cell.verts
        let oes := u.sphCells.map Cell.edges
        Assn.list (pPasteBuf + lcRunPasteMetaOff) [u.A_sph.F, u.fOpen, u.fOut] *
        Assn.list (pPasteBuf + lcRunPasteSphTabOff u.S 0) (mapT0Table u.A_sph.toMap) *
        Assn.list (pPasteBuf + lcRunPasteSphTabOff u.S 1) (mapT1Table u.A_sph.toMap) *
        Assn.list (pPasteBuf + lcRunPasteSphTabOff u.S 2) (mapT2Table u.A_sph.toMap) *
        Assn.list (pPasteBuf + lcRunPasteSphTabOff u.S 3) (nodeMapLabEnc u.A_sph) *
        Assn.list pCellsBuf [u.sphCells.length, ops.flatten.length, ovs.flatten.length, oes.flatten.length] *
        Assn.list (pCellsBuf + 4) (lcNodeMaskDet u.A_sph u.nG) *
        Assn.list (pCellsBuf + u.S + 4) (lcEdgeCellTabDet u.sphCells u.mG) *
        Assn.list (pCellsBuf + 18 * u.S + 5) ovs.flatten *
        Assn.list (pCellsBuf + 22 * u.S + 5) (csrListOffs ovs) *
        Assn.list (pCellsBuf + 26 * u.S + 6) oes.flatten *
        Assn.list (pCellsBuf + 30 * u.S + 6) (csrListOffs oes) *
        Assn.list (pCellsBuf + 34 * u.S + 7) u.sphFaceAs *
        Assn.list (pCellsBuf + 42 * u.S + 7) u.sphChord) := by
  rw [lcSepBox_eq]
  unfold lcRunSphereLevelsRO lcRunLvlSegsRO LcRunSphereLevelsInput.segsIn
  dsimp only
  have hcut : (u.cutIn i (List.replicate 8 0)).cutOut =
      [(u.cutIn i (List.replicate 8 0)).cutOut.getD 0 0,
       (u.cutIn i (List.replicate 8 0)).cutOut.getD 1 0,
       (u.cutIn i (List.replicate 8 0)).cutOut.getD 2 0,
       (u.cutIn i (List.replicate 8 0)).cutOut.getD 3 0,
       (u.cutIn i (List.replicate 8 0)).cutOut.getD 4 0,
       (u.cutIn i (List.replicate 8 0)).cutOut.getD 5 0,
       (u.cutIn i (List.replicate 8 0)).cutOut.getD 6 0,
       (u.cutIn i (List.replicate 8 0)).cutOut.getD 7 0] := by
    simp [LcRunLvlCutInput.cutOut]
  rw [← hcut]; ac_rfl

private lemma levels_ro_trace_split (u : LcRunSphereLevelsInput) (i dvCap gamCap : ℕ)
    (oldLens : List ℕ)
    (pCyl pCropDesc pRectDesc pPrepBuf pPasteBuf pCellsBuf : ℕ) :
    lcRunSphereLevelsRO u pCyl pCropDesc pRectDesc pPrepBuf pPasteBuf pCellsBuf =
      lcRunLvlTraceRO
        (LcRunLvlTraceInput.mk u.A_sph u.fOpen u.fOut u.sphCells u.sphFaceAs u.sphChord
          (u.segsIn i).segs oldLens u.nG u.mG u.S u.L i dvCap gamCap)
        pPasteBuf pCellsBuf *
      lcSepBox (
        Assn.list pCyl (encParts u.ls) *
        Assn.list pCropDesc u.dCrop * Assn.list pRectDesc u.dRect *
        Assn.list u.pBX0 u.bX0 * Assn.list u.pBY0 u.bY0 *
        Assn.list u.pSelAll u.selAll *
        Assn.list u.pRailsS (Transaction.mk u.rails_S).encode *
        Assn.list (pPrepBuf + 3 * u.nG + 2 * u.mG) (lcRunTxPathOffs u.rails_S)) := by
  rw [lcSepBox_eq]
  unfold lcRunSphereLevelsRO lcRunLvlTraceRO
  dsimp only
  ac_rfl

private lemma lvl_cut_len (u : LcRunSphereLevelsInput) (i : ℕ) (old : List ℕ) :
    (u.cutIn i old).cutOut.length = 8 := by simp [LcRunLvlCutInput.cutOut]

private lemma lvl_seg_out_unfold (u : LcRunSphereLevelsInput) (i pReuseScr : ℕ) :
    lcRunLvlSegsOut (u.segsIn i) pReuseScr =
      Assn.block pReuseScr (2 * u.S + 1) *
      Assn.list (pReuseScr + 2 * u.S + 1) ((u.segsIn i).segs.flatMap Path.verts) *
      Assn.block (pReuseScr + 2 * u.S + 1 + ((u.segsIn i).segs.flatMap Path.verts).length)
        (8 * u.S + 4 - ((u.segsIn i).segs.flatMap Path.verts).length) *
      Assn.list (pReuseScr + 10 * u.S + 5) ((u.segsIn i).segs.flatMap Path.edges) *
      Assn.block (pReuseScr + 10 * u.S + 5 + ((u.segsIn i).segs.flatMap Path.edges).length)
        (8 * u.S - ((u.segsIn i).segs.flatMap Path.edges).length) *
      Assn.list (pReuseScr + 18 * u.S + 5) (glueSegVOffs (u.segsIn i).segs) *
      Assn.list (pReuseScr + 18 * u.S + 10) (glueSegEOffs (u.segsIn i).segs) := rfl

private lemma reuse_peel_segs (pReuseScr S nG : ℕ) :
    Assn.free pReuseScr (lcRunLvlReuseSpace S nG) =
      Assn.free pReuseScr (lcRunLvlSegsSpace S) *
      Assn.free (pReuseScr + 18 * S + 15) (260 * S + 144 + nG) := by
  have h1 : lcRunLvlReuseSpace S nG = lcRunLvlSegsSpace S + (260 * S + 144 + nG) := by
    unfold lcRunLvlReuseSpace lcRunLvlSegsSpace; wr_omega
  rw [h1, free_peel pReuseScr (lcRunLvlSegsSpace S)]
  unfold lcRunLvlSegsSpace
  rw [show pReuseScr + (18 * S + 15) = pReuseScr + 18 * S + 15 by wr_omega]

private lemma list_set3_eq (a b c : ℕ) :
    ((((List.replicate 3 0).set 0 a).set 1 b).set 2 c) = [a, b, c] := rfl

private lemma foldl_set1_len (xs acc : List ℕ) :
    (xs.foldl (fun a v => if v < a.length then a.set v 1 else a) acc).length = acc.length := by
  induction xs generalizing acc with
  | nil => rfl
  | cons x tl ih =>
    simp only [List.foldl_cons]; rw [ih]; split_ifs <;> simp

private lemma lvl_inV_len (n : ℕ) (M : NodeMap) (side : List ℕ) (cells : List Cell)
    (fa : List ℕ) (D : Cycle) :
    (bandInsideVertMaskDet n M side cells fa D).length = n := by
  unfold bandInsideVertMaskDet; dsimp only
  have h1 : ∀ (zs acc : List ℕ),
      (zs.foldl (fun acc z =>
        if side.getD z 0 = 1 then
          if M.labN z = 0 then acc
          else if M.labN z - 1 < acc.length then acc.set (M.labN z - 1) 1 else acc
        else acc) acc).length = acc.length := by
    intro zs; induction zs with
    | nil => intro acc; rfl
    | cons z tl ih => intro acc; simp only [List.foldl_cons]; rw [ih]; split_ifs <;> simp
  have h2 : ∀ (ks acc : List ℕ),
      (ks.foldl (fun acc k =>
        if side.getD (fa.getD k 0) 0 = 1 then
          (cells.getD k ⟨[], [], [], 0⟩).verts.foldl
            (fun a v => if v < a.length then a.set v 1 else a) acc
        else acc) acc).length = acc.length := by
    intro ks; induction ks with
    | nil => intro acc; rfl
    | cons k tl ih =>
      intro acc; simp only [List.foldl_cons]; rw [ih]
      split_ifs; · exact foldl_set1_len _ _
      · rfl
  rw [foldl_set1_len, h2, h1, List.length_replicate]

private lemma lvl_inE_len (m : ℕ) (side : List ℕ) (cells : List Cell) (fa : List ℕ) (D : Cycle) :
    (bandInsideEdgeMaskDet m side cells fa D).length = m := by
  unfold bandInsideEdgeMaskDet; dsimp only
  have h2 : ∀ (ks acc : List ℕ),
      (ks.foldl (fun acc k =>
        if side.getD (fa.getD k 0) 0 = 1 then
          (cells.getD k ⟨[], [], [], 0⟩).edges.foldl
            (fun a e => if e < a.length then a.set e 1 else a) acc
        else acc) acc).length = acc.length := by
    intro ks; induction ks with
    | nil => intro acc; rfl
    | cons k tl ih =>
      intro acc; simp only [List.foldl_cons]; rw [ih]
      split_ifs; · exact foldl_set1_len _ _
      · rfl
  rw [foldl_set1_len, h2, List.length_replicate]

private lemma lvl_coreE_len (m : ℕ) (side : List ℕ) (cells : List Cell) (fa : List ℕ) :
    (bandCoreEdgeMaskDet m side cells fa).length = m := by
  unfold bandCoreEdgeMaskDet; dsimp only
  have h2 : ∀ (ks acc : List ℕ),
      (ks.foldl (fun acc k =>
        if side.getD (fa.getD k 0) 0 = 1 then
          (cells.getD k ⟨[], [], [], 0⟩).edges.foldl
            (fun a e => if e < a.length then a.set e 1 else a) acc
        else acc) acc).length = acc.length := by
    intro ks; induction ks with
    | nil => intro acc; rfl
    | cons k tl ih =>
      intro acc; simp only [List.foldl_cons]; rw [ih]
      split_ifs; · exact foldl_set1_len _ _
      · rfl
  rw [h2, List.length_replicate]

private lemma levels_seg_pre_extract {w : ℕ} {u : LcRunLvlSegsInput}
    {pCyl pCropDesc pRectDesc pPrepBuf pCutOut pSegBuf : ℕ}
    (h : LcRunLvlSegsPre w u pCyl pCropDesc pRectDesc pPrepBuf pCutOut pSegBuf) :
    let jA := u.selAll.getD (2 + u.i) 0
    let jB := u.selAll.getD (8 * u.n - 3 - u.i) 0
    0 < u.s ∧ 2 * u.r ≤ u.K ∧ u.g + 1 + u.i < u.s ∧ jA < u.r ∧ jB < u.r ∧
    9 + 2 * u.s + 2 * u.K ≤ u.ls.length ∧
    u.selAll.length = 8 * u.n ∧
    (u.ls.getD (9 + u.g + 1 + u.i) []).length ≤ u.S ∧
    (u.ls.getD (9 + 2 * u.s + jA) []).length ≤ u.S ∧
    (u.ls.getD (9 + 2 * u.s + u.r + jA) []).length ≤ u.S ∧
    (u.ls.getD (9 + 2 * u.s + jB) []).length ≤ u.S ∧
    (u.ls.getD (9 + 2 * u.s + u.r + jB) []).length ≤ u.S ∧
    u.dCrop.length = 46 ∧ u.dCrop[26]! = u.g ∧
    u.dRect.length = 38 ∧ u.dRect[2]! = u.pSelAll ∧
    pCyl + (encParts u.ls).length < 2 ^ w ∧
    pCropDesc + 46 < 2 ^ w ∧ pRectDesc + 38 < 2 ^ w ∧
    u.pSelAll + u.selAll.length < 2 ^ w ∧ 8 * u.n < 2 ^ w := by
  rcases h with ⟨_, _, hs0, hr2K, hgi, hjA, hjB, hlsL, _, _, hSelL, _,
    _, _, hCiS, _, _, _, _, _, _, _, _,
    _, _, _, _, _, _, _,
    hrXaS, _, hrYaS, _, _, _,
    _, _, _, _, _, _, _,
    hrXbS, _, hrYbS, _, _, _,
    hCrL, _, _, hCr26, hRcL, hRc2, _, hpCyl, hpCr, hpRc, _, _, _, hpSel, _, _, _, h8n, _⟩
  exact ⟨hs0, hr2K, hgi, hjA, hjB, hlsL, hSelL, hCiS, hrXaS, hrYaS, hrXbS, hrYbS,
    hCrL, hCr26, hRcL, hRc2, hpCyl, hpCr, hpRc, hpSel, h8n⟩

private lemma levels_ptrs_eqs (pLvlBuf L S nG mG : ℕ) :
    let pt := lcRunLevelsBuildPtrs pLvlBuf L S nG mG
    pt.pCutOut = pLvlBuf ∧ pt.pTotals = pLvlBuf + 8 ∧ pt.pOutLens = pLvlBuf + 11 ∧
    pt.pRMask = pLvlBuf + 13 ∧ pt.pReuseScr = pLvlBuf + 13 + nG ∧
    pt.pDVFlat = pLvlBuf + 278 * S + 172 + 2 * nG ∧
    pt.pDVOffs = pt.pDVFlat + 8 * L * S ∧
    pt.pDEFlat = pt.pDVOffs + L + 1 ∧
    pt.pDEOffs = pt.pDEFlat + 8 * L * S ∧
    pt.pGamFlat = pt.pDEOffs + L + 1 ∧
    pt.pGamOffs = pt.pGamFlat + 8 * L * S ∧
    pt.pInVAll = pt.pGamOffs + L + 1 ∧
    pt.pInEAll = pt.pInVAll + L * nG ∧
    pt.pCoreEAll = pt.pInEAll + L * mG ∧
    pt.pCoreVTop = pt.pCoreEAll + L * mG ∧
    pt.pCoreETop = pt.pCoreVTop + nG := by
  dsimp only [lcRunLevelsBuildPtrs]
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private lemma levels_prologue_bounds {w : ℕ} (pLvlBuf L S nG mG : ℕ)
    (hpLvl : pLvlBuf + lcRunSphereLevelsSpace L S nG mG < 2 ^ w) :
    let pt := lcRunLevelsBuildPtrs pLvlBuf L S nG mG
    pt.pCutOut + 8 < 2 ^ w ∧
    pt.pTotals + 3 < 2 ^ w ∧
    pt.pOutLens + 2 < 2 ^ w ∧
    pt.pRMask + nG < 2 ^ w ∧
    pt.pReuseScr + lcRunLvlReuseSpace S nG < 2 ^ w ∧
    pt.pDVFlat + 8 * (L * S) < 2 ^ w ∧
    pt.pDVOffs + L + 1 < 2 ^ w ∧
    pt.pDEFlat + 8 * (L * S) < 2 ^ w ∧
    pt.pDEOffs + L + 1 < 2 ^ w ∧
    pt.pGamFlat + 8 * (L * S) < 2 ^ w ∧
    pt.pGamOffs + L + 1 < 2 ^ w ∧
    pt.pInVAll + L * nG < 2 ^ w ∧
    pt.pInEAll + L * mG < 2 ^ w ∧
    pt.pCoreEAll + L * mG < 2 ^ w ∧
    pt.pCoreVTop + nG < 2 ^ w ∧
    pt.pCoreETop + mG < 2 ^ w ∧
    L * S < 2 ^ w ∧ 8 * (L * S) < 2 ^ w ∧
    L * nG < 2 ^ w ∧ L * mG < 2 ^ w ∧
    278 * S + 172 + 2 * nG < 2 ^ w := by
  dsimp only [lcRunLevelsBuildPtrs, lcRunSphereLevelsSpace, lcRunLvlReuseSpace] at hpLvl ⊢
  have h8 : 8 * L * S = 8 * (L * S) := Nat.mul_assoc _ _ _
  have h24 : 24 * L * S = 8 * (L * S) + 8 * (L * S) + 8 * (L * S) := by ring
  have h2m : 2 * L * mG = L * mG + L * mG := by ring
  rw [h24, h2m] at hpLvl
  rw [h8]
  refine ⟨by wr_omega, by wr_omega, by wr_omega, by wr_omega, by wr_omega, by wr_omega, by wr_omega, by wr_omega,
    by wr_omega, by wr_omega, by wr_omega, by wr_omega, by wr_omega, by wr_omega, by wr_omega, by wr_omega,
    by wr_omega, by wr_omega, by wr_omega, by wr_omega, by wr_omega⟩

/-! ## 2. Opaque Memory-Group Definitions for Fast Loop Verification -/

/-- The 15 level-accumulator atoms (`qDVF`, `qDVO`, `qDEF`, `qDEO`, `qGF`, `qGO`,
`qIV`, `qIE`, `qCE`) at the start of iteration `i`. -/
private noncomputable def levelsAccMem (u : LcRunSphereLevelsInput)
    (qDVF qDVO qDEF qDEO qGF qGO qIV qIE qCE i : ℕ) : Assn :=
  let dvs := u.allD.map Cycle.verts
  let des := u.allD.map Cycle.edges
  Assn.list qDVF (dvs.take i).flatten *
  Assn.free (qDVF + (dvs.take i).flatten.length) (8 * u.L * u.S - (dvs.take i).flatten.length) *
  Assn.list qDVO (lcOffsPref (dvs.take i) ++ List.replicate (u.L + 1 - i) 0) *
  Assn.list qDEF (des.take i).flatten *
  Assn.free (qDEF + (des.take i).flatten.length) (8 * u.L * u.S - (des.take i).flatten.length) *
  Assn.list qDEO (lcOffsPref (des.take i) ++ List.replicate (u.L + 1 - i) 0) *
  Assn.list qGF (u.allGam.take i).flatten *
  Assn.free (qGF + (u.allGam.take i).flatten.length) (8 * u.L * u.S - (u.allGam.take i).flatten.length) *
  Assn.list qGO (lcOffsPref (u.allGam.take i) ++ List.replicate (u.L + 1 - i) 0) *
  Assn.list qIV (u.allInV.take i).flatten *
  Assn.free (qIV + i * u.nG) ((u.L - i) * u.nG) *
  Assn.list qIE (u.allInE.take i).flatten *
  Assn.free (qIE + i * u.mG) ((u.L - i) * u.mG) *
  Assn.list qCE (u.allCoreE.take i).flatten *
  Assn.free (qCE + i * u.mG) ((u.L - i) * u.mG)

/-- The 12 non-offset accumulator atoms during the 3 CSR-offset writes of iteration `i`. -/
private noncomputable def levelsAccNoOffs (u : LcRunSphereLevelsInput)
    (qDVF qDEF qGF qIV qIE qCE i : ℕ) : Assn :=
  let dvs := u.allD.map Cycle.verts
  let des := u.allD.map Cycle.edges
  Assn.list qDVF (dvs.take i).flatten *
  Assn.free (qDVF + (dvs.take i).flatten.length) (8 * u.L * u.S - (dvs.take i).flatten.length) *
  Assn.list qDEF (des.take i).flatten *
  Assn.free (qDEF + (des.take i).flatten.length) (8 * u.L * u.S - (des.take i).flatten.length) *
  Assn.list qGF (u.allGam.take i).flatten *
  Assn.free (qGF + (u.allGam.take i).flatten.length) (8 * u.L * u.S - (u.allGam.take i).flatten.length) *
  Assn.list qIV (u.allInV.take i).flatten *
  Assn.free (qIV + i * u.nG) ((u.L - i) * u.nG) *
  Assn.list qIE (u.allInE.take i).flatten *
  Assn.free (qIE + i * u.mG) ((u.L - i) * u.mG) *
  Assn.list qCE (u.allCoreE.take i).flatten *
  Assn.free (qCE + i * u.mG) ((u.L - i) * u.mG)

/-- The 15 accumulator atoms after the 3 CSR-offset writes of iteration `i` (before `lvlTraceP`). -/
private noncomputable def levelsAccAfterOffs (u : LcRunSphereLevelsInput)
    (qDVF qDVO qDEF qDEO qGF qGO qIV qIE qCE i : ℕ) : Assn :=
  let dvs := u.allD.map Cycle.verts
  let des := u.allD.map Cycle.edges
  Assn.list qDVO (lcOffsPref (dvs.take (i + 1)) ++ List.replicate (u.L + 1 - (i + 1)) 0) *
  Assn.list qDEO (lcOffsPref (des.take (i + 1)) ++ List.replicate (u.L + 1 - (i + 1)) 0) *
  Assn.list qGO (lcOffsPref (u.allGam.take (i + 1)) ++ List.replicate (u.L + 1 - (i + 1)) 0) *
  levelsAccNoOffs u qDVF qDEF qGF qIV qIE qCE i

/-- The 12 accumulator atoms untouched by `lvlTraceP` during iteration `i`. -/
private noncomputable def levelsAccFrozen (u : LcRunSphereLevelsInput)
    (qDVF qDVO qDEF qDEO qGF qGO qIV qIE qCE i : ℕ) : Assn :=
  let dvs := u.allD.map Cycle.verts
  let des := u.allD.map Cycle.edges
  Assn.list qDVO (lcOffsPref (dvs.take (i + 1)) ++ List.replicate (u.L + 1 - (i + 1)) 0) *
  Assn.list qDEO (lcOffsPref (des.take (i + 1)) ++ List.replicate (u.L + 1 - (i + 1)) 0) *
  Assn.list qGO (lcOffsPref (u.allGam.take (i + 1)) ++ List.replicate (u.L + 1 - (i + 1)) 0) *
  Assn.list qDVF (dvs.take i).flatten *
  Assn.list qDEF (des.take i).flatten *
  Assn.list qGF (u.allGam.take i).flatten *
  Assn.list qIV (u.allInV.take i).flatten *
  Assn.free (qIV + (i + 1) * u.nG) ((u.L - (i + 1)) * u.nG) *
  Assn.list qIE (u.allInE.take i).flatten *
  Assn.free (qIE + (i + 1) * u.mG) ((u.L - (i + 1)) * u.mG) *
  Assn.list qCE (u.allCoreE.take i).flatten *
  Assn.free (qCE + (i + 1) * u.mG) ((u.L - (i + 1)) * u.mG)

/-- The top-level `(coreVTop, coreETop)` buffer invariant at iteration `i`. -/
private noncomputable def levelsTopMem (u : LcRunSphereLevelsInput) (qCVT qCET i : ℕ) : Assn :=
  if i = u.L then Assn.list qCVT (u.coreVAt (u.L - 1)) * Assn.list qCET (u.coreEAt (u.L - 1))
  else Assn.free qCVT u.nG * Assn.free qCET u.mG

private lemma lcOffsPref_nil : lcOffsPref [] = [] :=
  List.eq_nil_of_length_eq_zero (lcOffsPref_length [])

private lemma cycleAt_eq_def (u : LcRunSphereLevelsInput) (i : ℕ) :
    u.cycleAt i = gluePathsToCycle (u.segsIn i).segs := rfl

private lemma gamAt_eq_def (u : LcRunSphereLevelsInput) (i : ℕ) :
    u.gamAt i =
      let isNode := fun v => decide ((lcNodeMaskDet u.A_sph u.nG).getD v 0 ≠ 0)
      let edgeCell := fun e => (lcEdgeCellTabDet u.sphCells u.mG).getD e 0
      traceCycleDet (u.cycleAt i) isNode edgeCell (chordLookup10 u.sphChord) := rfl

private lemma inVAt_len (u : LcRunSphereLevelsInput) (i : ℕ) :
    (u.inVAt i).length = u.nG :=
  lvl_inV_len u.nG u.A_sph _ u.sphCells u.sphFaceAs _

private lemma inEAt_len (u : LcRunSphereLevelsInput) (i : ℕ) :
    (u.inEAt i).length = u.mG :=
  lvl_inE_len u.mG _ u.sphCells u.sphFaceAs _

private lemma coreEAt_len (u : LcRunSphereLevelsInput) (i : ℕ) :
    (u.coreEAt i).length = u.mG :=
  lvl_coreE_len u.mG _ u.sphCells u.sphFaceAs

private lemma gamAt_le_cycleAt (u : LcRunSphereLevelsInput) (i : ℕ) :
    (u.gamAt i).length ≤ (u.cycleAt i).verts.length := by
  simp only [LcRunSphereLevelsInput.gamAt, traceCycleDet, List.length_map, List.length_range]
  exact (List.length_filter_le _ _).trans (by simp)

private lemma trace_post_fold (u : LcRunSphereLevelsInput) (i dvCap gamCap : ℕ)
    (oldLens : List ℕ)
    (pDVCur pDECur pGamCur pInVCur pInECur pCoreECur pCoreVTop pCoreETop pOutLens : ℕ) :
    let t := LcRunLvlTraceInput.mk u.A_sph u.fOpen u.fOut u.sphCells u.sphFaceAs u.sphChord
      (u.segsIn i).segs oldLens u.nG u.mG u.S u.L i dvCap gamCap
    let D := gluePathsToCycle t.segs
    let isNode := fun v => decide ((lcNodeMaskDet t.A_sph t.nG).getD v 0 ≠ 0)
    let edgeCell := fun e => (lcEdgeCellTabDet t.sphCells t.mG).getD e 0
    let gam := traceCycleDet D isNode edgeCell (chordLookup10 t.sphChord)
    let Γf := lcFlagsFin t.A_sph gam
    let side := if h : t.fOpen < t.A_sph.F then lcSideMaskDet t.A_sph.toMap Γf ⟨t.fOpen, h⟩ else []
    let onC := cycleMarkArray t.A_sph.toMap Γf
    let inV := bandInsideVertMaskDet t.nG t.A_sph side t.sphCells t.sphFaceAs D
    let inE := bandInsideEdgeMaskDet t.mG side t.sphCells t.sphFaceAs D
    let coreV := bandCoreVertMaskDet t.nG t.A_sph side onC t.sphCells t.sphFaceAs
    let coreE := bandCoreEdgeMaskDet t.mG side t.sphCells t.sphFaceAs
    Assn.list pDVCur D.verts * Assn.free (pDVCur + D.verts.length) (t.dvCap - D.verts.length) *
    Assn.list pDECur D.edges * Assn.free (pDECur + D.edges.length) (t.dvCap - D.edges.length) *
    Assn.list pGamCur gam * Assn.free (pGamCur + gam.length) (t.gamCap - gam.length) *
    Assn.list pInVCur inV * Assn.list pInECur inE * Assn.list pCoreECur coreE *
    (if t.i + 1 = t.L then Assn.list pCoreVTop coreV * Assn.list pCoreETop coreE
     else Assn.free pCoreVTop t.nG * Assn.free pCoreETop t.mG) *
    Assn.list pOutLens [D.verts.length, gam.length] =
    Assn.list pDVCur (u.cycleAt i).verts * Assn.free (pDVCur + (u.cycleAt i).verts.length) (dvCap - (u.cycleAt i).verts.length) *
    Assn.list pDECur (u.cycleAt i).edges * Assn.free (pDECur + (u.cycleAt i).edges.length) (dvCap - (u.cycleAt i).edges.length) *
    Assn.list pGamCur (u.gamAt i) * Assn.free (pGamCur + (u.gamAt i).length) (gamCap - (u.gamAt i).length) *
    Assn.list pInVCur (u.inVAt i) * Assn.list pInECur (u.inEAt i) * Assn.list pCoreECur (u.coreEAt i) *
    (if i + 1 = u.L then Assn.list pCoreVTop (u.coreVAt i) * Assn.list pCoreETop (u.coreEAt i)
     else Assn.free pCoreVTop u.nG * Assn.free pCoreETop u.mG) *
    Assn.list pOutLens [(u.cycleAt i).verts.length, (u.gamAt i).length] := rfl

attribute [local irreducible] LcRunSphereLevelsInput.cycleAt LcRunSphereLevelsInput.gamAt
  LcRunSphereLevelsInput.sideAt LcRunSphereLevelsInput.inVAt LcRunSphereLevelsInput.inEAt
  LcRunSphereLevelsInput.coreVAt LcRunSphereLevelsInput.coreEAt

private lemma levelsAccMem_init (u : LcRunSphereLevelsInput)
    (qDVF qDVO qDEF qDEO qGF qGO qIV qIE qCE : ℕ) :
    Assn.free qDVF (8 * u.L * u.S) * Assn.free qDVO (u.L + 1) *
    Assn.free qDEF (8 * u.L * u.S) * Assn.free qDEO (u.L + 1) *
    Assn.free qGF (8 * u.L * u.S) * Assn.free qGO (u.L + 1) *
    Assn.free qIV (u.L * u.nG) * Assn.free qIE (u.L * u.mG) *
    Assn.free qCE (u.L * u.mG) =
      levelsAccMem u qDVF qDVO qDEF qDEO qGF qGO qIV qIE qCE 0 := by
  unfold levelsAccMem
  simp only [List.take_zero, List.flatten_nil, List.length_nil, add_zero, Nat.sub_zero,
    zero_mul, Assn.list, lcOffsPref_nil, List.nil_append, Assn.free, one_mul, mul_one]

private lemma levelsTopMem_init (u : LcRunSphereLevelsInput) (qCVT qCET : ℕ) (hL : 0 < u.L) :
    Assn.free qCVT u.nG * Assn.free qCET u.mG = levelsTopMem u qCVT qCET 0 := by
  unfold levelsTopMem; rw [ite_eq_right (by wr_omega)]

private lemma levelsTopMem_unfold_lt (u : LcRunSphereLevelsInput) (qCVT qCET i : ℕ) (hi : i < u.L) :
    levelsTopMem u qCVT qCET i = Assn.free qCVT u.nG * Assn.free qCET u.mG := by
  unfold levelsTopMem; rw [ite_eq_right (by wr_omega)]

private lemma levelsTopMem_step (u : LcRunSphereLevelsInput) (qCVT qCET i : ℕ) :
    (if i + 1 = u.L then Assn.list qCVT (u.coreVAt i) * Assn.list qCET (u.coreEAt i)
     else Assn.free qCVT u.nG * Assn.free qCET u.mG) =
      levelsTopMem u qCVT qCET (i + 1) := by
  unfold levelsTopMem
  split_ifs with hlast
  · rw [show i = u.L - 1 by wr_omega]
  · rfl

private lemma levelsAccMem_split_offs (u : LcRunSphereLevelsInput)
    (qDVF qDVO qDEF qDEO qGF qGO qIV qIE qCE i : ℕ) :
    let dvs := u.allD.map Cycle.verts
    let des := u.allD.map Cycle.edges
    levelsAccMem u qDVF qDVO qDEF qDEO qGF qGO qIV qIE qCE i =
      Assn.list qDVO (lcOffsPref (dvs.take i) ++ List.replicate (u.L + 1 - i) 0) *
      Assn.list qDEO (lcOffsPref (des.take i) ++ List.replicate (u.L + 1 - i) 0) *
      Assn.list qGO (lcOffsPref (u.allGam.take i) ++ List.replicate (u.L + 1 - i) 0) *
      levelsAccNoOffs u qDVF qDEF qGF qIV qIE qCE i := by
  unfold levelsAccMem levelsAccNoOffs; dsimp only; ac_rfl

private lemma levelsAccAfterOffs_mk (u : LcRunSphereLevelsInput)
    (qDVF qDVO qDEF qDEO qGF qGO qIV qIE qCE i : ℕ) (hi : i < u.L) :
    let dvs := u.allD.map Cycle.verts
    let des := u.allD.map Cycle.edges
    Assn.list qDVO ((lcOffsPref (dvs.take i) ++ List.replicate (u.L + 1 - i) 0).set i (dvs.take i).flatten.length) *
    Assn.list qDEO ((lcOffsPref (des.take i) ++ List.replicate (u.L + 1 - i) 0).set i (des.take i).flatten.length) *
    Assn.list qGO ((lcOffsPref (u.allGam.take i) ++ List.replicate (u.L + 1 - i) 0).set i (u.allGam.take i).flatten.length) *
    levelsAccNoOffs u qDVF qDEF qGF qIV qIE qCE i =
      levelsAccAfterOffs u qDVF qDVO qDEF qDEO qGF qGO qIV qIE qCE i := by
  have hDvsL : (u.allD.map Cycle.verts).length = u.L := by simp [LcRunSphereLevelsInput.allD]
  have hDesL : (u.allD.map Cycle.edges).length = u.L := by simp [LcRunSphereLevelsInput.allD]
  have hGamL : u.allGam.length = u.L := by simp [LcRunSphereLevelsInput.allGam]
  unfold levelsAccAfterOffs; dsimp only
  rw [offs_pref_set_step _ hi hDvsL, offs_pref_set_step _ hi hDesL, offs_pref_set_step _ hi hGamL]

private lemma levelsAccAfterOffs_split_trace (u : LcRunSphereLevelsInput)
    (qDVF qDVO qDEF qDEO qGF qGO qIV qIE qCE i : ℕ) (hi : i < u.L)
    (hDvDeEq : ((u.allD.map Cycle.edges).take i).flatten.length =
      ((u.allD.map Cycle.verts).take i).flatten.length) :
    let dvs := u.allD.map Cycle.verts
    let des := u.allD.map Cycle.edges
    levelsAccAfterOffs u qDVF qDVO qDEF qDEO qGF qGO qIV qIE qCE i =
      Assn.free (qDVF + (dvs.take i).flatten.length) (8 * u.L * u.S - (dvs.take i).flatten.length) *
      Assn.free (qDEF + (des.take i).flatten.length) (8 * u.L * u.S - (dvs.take i).flatten.length) *
      Assn.free (qGF + (u.allGam.take i).flatten.length) (8 * u.L * u.S - (u.allGam.take i).flatten.length) *
      Assn.free (qIV + i * u.nG) u.nG *
      Assn.free (qIE + i * u.mG) u.mG *
      Assn.free (qCE + i * u.mG) u.mG *
      levelsAccFrozen u qDVF qDVO qDEF qDEO qGF qGO qIV qIE qCE i := by
  unfold levelsAccAfterOffs levelsAccNoOffs levelsAccFrozen; dsimp only
  rw [hDvDeEq, free_split_slice qIV i u.L u.nG hi,
    free_split_slice qIE i u.L u.mG hi, free_split_slice qCE i u.L u.mG hi]
  ac_rfl

private lemma levelsAccFrozen_merge_next (u : LcRunSphereLevelsInput)
    (qDVF qDVO qDEF qDEO qGF qGO qIV qIE qCE i : ℕ) (hi : i < u.L)
    (hDvDeEq : ((u.allD.map Cycle.edges).take i).flatten.length =
      ((u.allD.map Cycle.verts).take i).flatten.length) :
    let dvs := u.allD.map Cycle.verts
    let des := u.allD.map Cycle.edges
    levelsAccFrozen u qDVF qDVO qDEF qDEO qGF qGO qIV qIE qCE i *
    Assn.list (qDVF + (dvs.take i).flatten.length) (u.cycleAt i).verts *
    Assn.free (qDVF + (dvs.take i).flatten.length + (u.cycleAt i).verts.length)
      (8 * u.L * u.S - (dvs.take i).flatten.length - (u.cycleAt i).verts.length) *
    Assn.list (qDEF + (des.take i).flatten.length) (u.cycleAt i).edges *
    Assn.free (qDEF + (des.take i).flatten.length + (u.cycleAt i).edges.length)
      (8 * u.L * u.S - (dvs.take i).flatten.length - (u.cycleAt i).edges.length) *
    Assn.list (qGF + (u.allGam.take i).flatten.length) (u.gamAt i) *
    Assn.free (qGF + (u.allGam.take i).flatten.length + (u.gamAt i).length)
      (8 * u.L * u.S - (u.allGam.take i).flatten.length - (u.gamAt i).length) *
    Assn.list (qIV + i * u.nG) (u.inVAt i) *
    Assn.list (qIE + i * u.mG) (u.inEAt i) *
    Assn.list (qCE + i * u.mG) (u.coreEAt i) =
      levelsAccMem u qDVF qDVO qDEF qDEO qGF qGO qIV qIE qCE (i + 1) := by
  dsimp only
  have hDvsL : (u.allD.map Cycle.verts).length = u.L := by simp [LcRunSphereLevelsInput.allD]
  have hDesL : (u.allD.map Cycle.edges).length = u.L := by simp [LcRunSphereLevelsInput.allD]
  have hGamL : u.allGam.length = u.L := by simp [LcRunSphereLevelsInput.allGam]
  have hInVL : u.allInV.length = u.L := by simp [LcRunSphereLevelsInput.allInV]
  have hInEL : u.allInE.length = u.L := by simp [LcRunSphereLevelsInput.allInE]
  have hCoreEL : u.allCoreE.length = u.L := by simp [LcRunSphereLevelsInput.allCoreE]
  have hDV_step : ((u.allD.map Cycle.verts).take (i + 1)).flatten =
      ((u.allD.map Cycle.verts).take i).flatten ++ (u.cycleAt i).verts := by
    rw [take_flatten_step _ (by wr_omega)]; simp [LcRunSphereLevelsInput.allD]
  have hDE_step : ((u.allD.map Cycle.edges).take (i + 1)).flatten =
      ((u.allD.map Cycle.edges).take i).flatten ++ (u.cycleAt i).edges := by
    rw [take_flatten_step _ (by wr_omega)]; simp [LcRunSphereLevelsInput.allD]
  have hGam_step : (u.allGam.take (i + 1)).flatten = (u.allGam.take i).flatten ++ u.gamAt i := by
    rw [take_flatten_step _ (by wr_omega)]; simp [LcRunSphereLevelsInput.allGam]
  have hInV_step : (u.allInV.take (i + 1)).flatten = (u.allInV.take i).flatten ++ u.inVAt i := by
    rw [take_flatten_step _ (by wr_omega)]; simp [LcRunSphereLevelsInput.allInV]
  have hInE_step : (u.allInE.take (i + 1)).flatten = (u.allInE.take i).flatten ++ u.inEAt i := by
    rw [take_flatten_step _ (by wr_omega)]; simp [LcRunSphereLevelsInput.allInE]
  have hCoreE_step : (u.allCoreE.take (i + 1)).flatten = (u.allCoreE.take i).flatten ++ u.coreEAt i := by
    rw [take_flatten_step _ (by wr_omega)]; simp [LcRunSphereLevelsInput.allCoreE]
  have hInV_pref : (u.allInV.take i).flatten.length = i * u.nG :=
    take_flatten_eq_mul u.allInV u.nG i (by wr_omega) fun j hj => by
      simp only [LcRunSphereLevelsInput.allInV, List.getElem_map, List.getElem_range]
      exact inVAt_len u j
  have hInE_pref : (u.allInE.take i).flatten.length = i * u.mG :=
    take_flatten_eq_mul u.allInE u.mG i (by wr_omega) fun j hj => by
      simp only [LcRunSphereLevelsInput.allInE, List.getElem_map, List.getElem_range]
      exact inEAt_len u j
  have hCoreE_pref : (u.allCoreE.take i).flatten.length = i * u.mG :=
    take_flatten_eq_mul u.allCoreE u.mG i (by wr_omega) fun j hj => by
      simp only [LcRunSphereLevelsInput.allCoreE, List.getElem_map, List.getElem_range]
      exact coreEAt_len u j
  unfold levelsAccFrozen levelsAccMem; dsimp only
  rw [hDV_step, hDE_step, hGam_step, hInV_step, hInE_step, hCoreE_step,
    ← list_merge_step qDVF, ← list_merge_step qDEF, ← list_merge_step qGF,
    ← list_merge_step qIV, ← list_merge_step qIE, ← list_merge_step qCE,
    List.length_append, List.length_append, List.length_append,
    hInV_pref, hInE_pref, hCoreE_pref]
  have h1 : qDVF + ((u.allD.map Cycle.verts).take i).flatten.length + (u.cycleAt i).verts.length =
      qDVF + (((u.allD.map Cycle.verts).take i).flatten.length + (u.cycleAt i).verts.length) := by wr_omega
  have h2 : 8 * u.L * u.S - ((u.allD.map Cycle.verts).take i).flatten.length - (u.cycleAt i).verts.length =
      8 * u.L * u.S - (((u.allD.map Cycle.verts).take i).flatten.length + (u.cycleAt i).verts.length) := by wr_omega
  have h3 : qDEF + ((u.allD.map Cycle.edges).take i).flatten.length + (u.cycleAt i).edges.length =
      qDEF + (((u.allD.map Cycle.edges).take i).flatten.length + (u.cycleAt i).edges.length) := by wr_omega
  have h4 : 8 * u.L * u.S - ((u.allD.map Cycle.verts).take i).flatten.length - (u.cycleAt i).edges.length =
      8 * u.L * u.S - (((u.allD.map Cycle.edges).take i).flatten.length + (u.cycleAt i).edges.length) := by
    rw [hDvDeEq]; wr_omega
  have h5 : qGF + (u.allGam.take i).flatten.length + (u.gamAt i).length =
      qGF + ((u.allGam.take i).flatten.length + (u.gamAt i).length) := by wr_omega
  have h6 : 8 * u.L * u.S - (u.allGam.take i).flatten.length - (u.gamAt i).length =
      8 * u.L * u.S - ((u.allGam.take i).flatten.length + (u.gamAt i).length) := by wr_omega
  rw [h1, h2, h3, h4, h5, h6]
  ac_rfl

private lemma levelsAccFinal_merge_out (u : LcRunSphereLevelsInput) (pLvlBuf : ℕ) :
    let pt := lcRunLevelsBuildPtrs pLvlBuf u.L u.S u.nG u.mG
    let dvs := u.allD.map Cycle.verts
    let des := u.allD.map Cycle.edges
    Assn.list pt.pTotals
      ((((List.replicate 3 0).set 0 (dvs.take u.L).flatten.length).set 1
        (des.take u.L).flatten.length).set 2 (u.allGam.take u.L).flatten.length) *
    Assn.list pt.pDVOffs ((lcOffsPref (dvs.take u.L) ++ List.replicate (u.L + 1 - u.L) 0).set u.L
      (dvs.take u.L).flatten.length) *
    Assn.list pt.pDEOffs ((lcOffsPref (des.take u.L) ++ List.replicate (u.L + 1 - u.L) 0).set u.L
      (des.take u.L).flatten.length) *
    Assn.list pt.pGamOffs ((lcOffsPref (u.allGam.take u.L) ++ List.replicate (u.L + 1 - u.L) 0).set u.L
      (u.allGam.take u.L).flatten.length) *
    levelsAccNoOffs u pt.pDVFlat pt.pDEFlat pt.pGamFlat pt.pInVAll pt.pInEAll pt.pCoreEAll u.L *
    levelsTopMem u pt.pCoreVTop pt.pCoreETop u.L ≤
      lcRunSphereLevelsOut u pLvlBuf * Assn.gc := by
  dsimp only
  have hDvsL : (u.allD.map Cycle.verts).length = u.L := by simp [LcRunSphereLevelsInput.allD]
  have hDesL : (u.allD.map Cycle.edges).length = u.L := by simp [LcRunSphereLevelsInput.allD]
  have hGamL : u.allGam.length = u.L := by simp [LcRunSphereLevelsInput.allGam]
  have hInVL : u.allInV.length = u.L := by simp [LcRunSphereLevelsInput.allInV]
  have hInEL : u.allInE.length = u.L := by simp [LcRunSphereLevelsInput.allInE]
  have hCoreEL : u.allCoreE.length = u.L := by simp [LcRunSphereLevelsInput.allCoreE]
  have hDvs_full : (u.allD.map Cycle.verts).take u.L = u.allD.map Cycle.verts :=
    List.take_of_length_le (by wr_omega)
  have hDes_full : (u.allD.map Cycle.edges).take u.L = u.allD.map Cycle.edges :=
    List.take_of_length_le (by wr_omega)
  have hGam_full : u.allGam.take u.L = u.allGam := List.take_of_length_le (by wr_omega)
  have hInV_full : u.allInV.take u.L = u.allInV := List.take_of_length_le (by wr_omega)
  have hInE_full : u.allInE.take u.L = u.allInE := List.take_of_length_le (by wr_omega)
  have hCoreE_full : u.allCoreE.take u.L = u.allCoreE := List.take_of_length_le (by wr_omega)
  unfold levelsAccNoOffs levelsTopMem lcRunSphereLevelsOut; dsimp only
  rw [list_set3_eq, hDvs_full, hDes_full, hGam_full, hInV_full, hInE_full, hCoreE_full,
    show u.L + 1 - u.L = 1 by wr_omega, ite_eq_left rfl]
  rw [show u.L = (u.allD.map Cycle.verts).length from hDvsL.symm, offs_pref_set_final]
  rw [show (u.allD.map Cycle.verts).length = (u.allD.map Cycle.edges).length by wr_omega,
    offs_pref_set_final]
  rw [show (u.allD.map Cycle.edges).length = u.allGam.length by wr_omega, offs_pref_set_final]
  rw [show u.allGam.length = u.L from hGamL]
  have hEq :
      Assn.list (lcRunLevelsBuildPtrs pLvlBuf u.L u.S u.nG u.mG).pTotals
          [(u.allD.map Cycle.verts).flatten.length, (u.allD.map Cycle.edges).flatten.length,
            u.allGam.flatten.length] *
        Assn.list (lcRunLevelsBuildPtrs pLvlBuf u.L u.S u.nG u.mG).pDVOffs (csrListOffs (u.allD.map Cycle.verts)) *
        Assn.list (lcRunLevelsBuildPtrs pLvlBuf u.L u.S u.nG u.mG).pDEOffs (csrListOffs (u.allD.map Cycle.edges)) *
        Assn.list (lcRunLevelsBuildPtrs pLvlBuf u.L u.S u.nG u.mG).pGamOffs (csrListOffs u.allGam) *
        (Assn.list (lcRunLevelsBuildPtrs pLvlBuf u.L u.S u.nG u.mG).pDVFlat (u.allD.map Cycle.verts).flatten *
          Assn.free ((lcRunLevelsBuildPtrs pLvlBuf u.L u.S u.nG u.mG).pDVFlat + (u.allD.map Cycle.verts).flatten.length)
            (8 * u.L * u.S - (u.allD.map Cycle.verts).flatten.length) *
          Assn.list (lcRunLevelsBuildPtrs pLvlBuf u.L u.S u.nG u.mG).pDEFlat (u.allD.map Cycle.edges).flatten *
          Assn.free ((lcRunLevelsBuildPtrs pLvlBuf u.L u.S u.nG u.mG).pDEFlat + (u.allD.map Cycle.edges).flatten.length)
            (8 * u.L * u.S - (u.allD.map Cycle.edges).flatten.length) *
          Assn.list (lcRunLevelsBuildPtrs pLvlBuf u.L u.S u.nG u.mG).pGamFlat u.allGam.flatten *
          Assn.free ((lcRunLevelsBuildPtrs pLvlBuf u.L u.S u.nG u.mG).pGamFlat + u.allGam.flatten.length)
            (8 * u.L * u.S - u.allGam.flatten.length) *
          Assn.list (lcRunLevelsBuildPtrs pLvlBuf u.L u.S u.nG u.mG).pInVAll u.allInV.flatten *
          Assn.free ((lcRunLevelsBuildPtrs pLvlBuf u.L u.S u.nG u.mG).pInVAll + u.L * u.nG) ((u.L - u.L) * u.nG) *
          Assn.list (lcRunLevelsBuildPtrs pLvlBuf u.L u.S u.nG u.mG).pInEAll u.allInE.flatten *
          Assn.free ((lcRunLevelsBuildPtrs pLvlBuf u.L u.S u.nG u.mG).pInEAll + u.L * u.mG) ((u.L - u.L) * u.mG) *
          Assn.list (lcRunLevelsBuildPtrs pLvlBuf u.L u.S u.nG u.mG).pCoreEAll u.allCoreE.flatten *
          Assn.free ((lcRunLevelsBuildPtrs pLvlBuf u.L u.S u.nG u.mG).pCoreEAll + u.L * u.mG) ((u.L - u.L) * u.mG)) *
        (Assn.list (lcRunLevelsBuildPtrs pLvlBuf u.L u.S u.nG u.mG).pCoreVTop (u.coreVAt (u.L - 1)) *
          Assn.list (lcRunLevelsBuildPtrs pLvlBuf u.L u.S u.nG u.mG).pCoreETop (u.coreEAt (u.L - 1))) =
      (Assn.list (lcRunLevelsBuildPtrs pLvlBuf u.L u.S u.nG u.mG).pTotals
          [(u.allD.map Cycle.verts).flatten.length, (u.allD.map Cycle.edges).flatten.length,
            u.allGam.flatten.length] *
        Assn.list (lcRunLevelsBuildPtrs pLvlBuf u.L u.S u.nG u.mG).pDVFlat (u.allD.map Cycle.verts).flatten *
        Assn.list (lcRunLevelsBuildPtrs pLvlBuf u.L u.S u.nG u.mG).pDVOffs (csrListOffs (u.allD.map Cycle.verts)) *
        Assn.list (lcRunLevelsBuildPtrs pLvlBuf u.L u.S u.nG u.mG).pDEFlat (u.allD.map Cycle.edges).flatten *
        Assn.list (lcRunLevelsBuildPtrs pLvlBuf u.L u.S u.nG u.mG).pDEOffs (csrListOffs (u.allD.map Cycle.edges)) *
        Assn.list (lcRunLevelsBuildPtrs pLvlBuf u.L u.S u.nG u.mG).pGamFlat u.allGam.flatten *
        Assn.list (lcRunLevelsBuildPtrs pLvlBuf u.L u.S u.nG u.mG).pGamOffs (csrListOffs u.allGam) *
        Assn.list (lcRunLevelsBuildPtrs pLvlBuf u.L u.S u.nG u.mG).pInVAll u.allInV.flatten *
        Assn.list (lcRunLevelsBuildPtrs pLvlBuf u.L u.S u.nG u.mG).pInEAll u.allInE.flatten *
        Assn.list (lcRunLevelsBuildPtrs pLvlBuf u.L u.S u.nG u.mG).pCoreEAll u.allCoreE.flatten *
        Assn.list (lcRunLevelsBuildPtrs pLvlBuf u.L u.S u.nG u.mG).pCoreVTop (u.coreVAt (u.L - 1)) *
        Assn.list (lcRunLevelsBuildPtrs pLvlBuf u.L u.S u.nG u.mG).pCoreETop (u.coreEAt (u.L - 1))) *
      (Assn.free ((lcRunLevelsBuildPtrs pLvlBuf u.L u.S u.nG u.mG).pDVFlat + (u.allD.map Cycle.verts).flatten.length)
          (8 * u.L * u.S - (u.allD.map Cycle.verts).flatten.length) *
        Assn.free ((lcRunLevelsBuildPtrs pLvlBuf u.L u.S u.nG u.mG).pDEFlat + (u.allD.map Cycle.edges).flatten.length)
          (8 * u.L * u.S - (u.allD.map Cycle.edges).flatten.length) *
        Assn.free ((lcRunLevelsBuildPtrs pLvlBuf u.L u.S u.nG u.mG).pGamFlat + u.allGam.flatten.length)
          (8 * u.L * u.S - u.allGam.flatten.length) *
        Assn.free ((lcRunLevelsBuildPtrs pLvlBuf u.L u.S u.nG u.mG).pInVAll + u.L * u.nG) ((u.L - u.L) * u.nG) *
        Assn.free ((lcRunLevelsBuildPtrs pLvlBuf u.L u.S u.nG u.mG).pInEAll + u.L * u.mG) ((u.L - u.L) * u.mG) *
        Assn.free ((lcRunLevelsBuildPtrs pLvlBuf u.L u.S u.nG u.mG).pCoreEAll + u.L * u.mG) ((u.L - u.L) * u.mG)) := by
    ac_rfl
  rw [hEq]
  exact Assn.mul_le_mul_gc Affine.noDebt

/-! ## 3. Proof of `lcRunSphereLevels_meets` -/

attribute [local irreducible] lcRunSphereLevelsRO lcRunSphereLevelsOut
  lcRunLvlSegsRO lcRunLvlSegsOut lcRunLvlTraceRO lcRunLevelsBuildPtrs
  LcRunSphereLevelsInput.allD LcRunSphereLevelsInput.allGam
  LcRunSphereLevelsInput.allInV LcRunSphereLevelsInput.allInE
  LcRunSphereLevelsInput.allCoreE
  levelsAccMem levelsAccNoOffs levelsAccAfterOffs levelsAccFrozen levelsTopMem

set_option maxHeartbeats 1200000 in
public theorem lcRunSphereLevels_meets {w : ℕ} {p : Program}
    {fn lvlCutP lvlSegsP lvlTraceP : ℕ}
    (hp : p.procs[fn]? = some (lcRunSphereLevels lvlCutP lvlSegsP lvlTraceP))
    (hCut : Meets w p lvlCutP ((lcRunSphereLvlCutSpec w).withCost fun x _ => lcRunSphereLvlCutCost x.S))
    (hSeg : Meets w p lvlSegsP ((lcRunSphereLvlSegsSpec w).withCost fun x _ => lcRunSphereLvlSegsCost x.S))
    (hTr : Meets w p lvlTraceP ((lcRunSphereLvlTraceSpec w).withCost fun x _ => lcRunSphereLvlTraceCost x.S)) :
    Meets w p fn ((lcRunSphereLevelsSpec w).withCost fun u _ => lcRunSphereLevelsCost u.L u.S) := by
  sep_enter u with hPre
  dsimp only [lcRunSphereLevelsCost]
  rcases hPre with ⟨hn10, hnGS, hmGS, hSphV, hfOpen, hSphF, hKcS, hVsS, hEsS,
    hFAL, hFABd, hChL, hpPa, hpCe, hpLvl, hAll⟩
  have hLpos : 0 < u.L := by unfold LcRunSphereLevelsInput.L; wr_omega
  have hLeq : u.L = 3 * u.n + 2 := rfl
  have hw1566 : 1566 < 2 ^ w := by
    have hpPa' := hpPa; dsimp only [lcRunSpherePasteSpace] at hpPa'
    exact lt_of_le_of_lt (Nat.le_trans (Nat.le_add_left _ _) (Nat.le_add_left _ _)) hpPa'
  have : 278 < 2 ^ w := lt_trans (by decide) hw1566
  -- Useful length facts on the full lists
  have hDLen : u.allD.length = u.L := by unfold LcRunSphereLevelsInput.allD; simp
  have hGamLen : u.allGam.length = u.L := by unfold LcRunSphereLevelsInput.allGam; simp
  have hD_get : ∀ i (hi : i < u.L), u.allD[i]'(by wr_omega) = u.cycleAt i := by
    intro i hi; unfold LcRunSphereLevelsInput.allD; simp
  have hGam_get : ∀ i (hi : i < u.L), u.allGam[i]'(by wr_omega) = u.gamAt i := by
    intro i hi; unfold LcRunSphereLevelsInput.allGam; simp
  have hD_edg_eq_v : ∀ i (hi : i < u.L), (u.cycleAt i).edges.length = (u.cycleAt i).verts.length := by
    intro i hi
    rw [cycleAt_eq_def]
    have hsegs := (hAll i hi).2.2.2.2.2.2.2.2.2.1
    exact (lcRun_gluePathsToCycle_lengths (u.segsIn i).segs hsegs).1
  have hGam_le_D : ∀ i (hi : i < u.L), (u.gamAt i).length ≤ (u.cycleAt i).verts.length :=
    fun i _ => gamAt_le_cycleAt u i
  -- Generalize `pt` to FVars so `omega` never unfolds the struct
  obtain ⟨qCut, qTot, qOL, qRM, qRe, qDVF, qDVO, qDEF, qDEO, qGF, qGO, qIV, qIE, qCE, qCVT, qCET, hq⟩ :
      ∃ qCut qTot qOL qRM qRe qDVF qDVO qDEF qDEO qGF qGO qIV qIE qCE qCVT qCET : ℕ,
        let pt := lcRunLevelsBuildPtrs pLvlBuf u.L u.S u.nG u.mG
        qCut = pt.pCutOut ∧ qTot = pt.pTotals ∧ qOL = pt.pOutLens ∧ qRM = pt.pRMask ∧
        qRe = pt.pReuseScr ∧ qDVF = pt.pDVFlat ∧ qDVO = pt.pDVOffs ∧
        qDEF = pt.pDEFlat ∧ qDEO = pt.pDEOffs ∧ qGF = pt.pGamFlat ∧ qGO = pt.pGamOffs ∧
        qIV = pt.pInVAll ∧ qIE = pt.pInEAll ∧ qCE = pt.pCoreEAll ∧
        qCVT = pt.pCoreVTop ∧ qCET = pt.pCoreETop :=
    ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
      rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  have hpeel := peel_lvl_buf pLvlBuf u.L u.S u.nG u.mG
  have hBds := levels_prologue_bounds pLvlBuf u.L u.S u.nG u.mG hpLvl
  have hEqs := levels_ptrs_eqs pLvlBuf u.L u.S u.nG u.mG
  dsimp only at hpeel hBds hEqs
  rcases hq with ⟨hqCut, hqTot, hqOL, hqRM, hqRe, hqDVF, hqDVO, hqDEF, hqDEO, hqGF, hqGO,
    hqIV, hqIE, hqCE, hqCVT, hqCET⟩
  rw [← hqCut, ← hqTot, ← hqOL, ← hqRM, ← hqRe, ← hqDVF, ← hqDVO, ← hqDEF, ← hqDEO,
    ← hqGF, ← hqGO, ← hqIV, ← hqIE, ← hqCE, ← hqCVT, ← hqCET] at hpeel hBds hEqs
  sep_apply hpeel
  clear hpeel hpLvl
  rcases hBds with ⟨hbCut, hbTot, hbOL, hbRM, hbRe, hbDVF, hbDVO, hbDEF, hbDEO, hbGF, hbGO,
    hbIV, hbIE, hbCE, hbCVT, hbCET, hbLS, hb8LS, hbLnG, hbLmG, hb278⟩
  rcases hEqs with ⟨haCut, haTot, haOL, haRM, haRe, haDVF, haDVO, haDEF, haDEO, haGF, haGO,
    haIV, haIE, haCE, haCVT, haCET⟩
  have hqSave :
      let pt := lcRunLevelsBuildPtrs pLvlBuf u.L u.S u.nG u.mG
      qCut = pt.pCutOut ∧ qTot = pt.pTotals ∧ qRe = pt.pReuseScr ∧
      qDVF = pt.pDVFlat ∧ qDVO = pt.pDVOffs ∧ qDEF = pt.pDEFlat ∧ qDEO = pt.pDEOffs ∧
      qGF = pt.pGamFlat ∧ qGO = pt.pGamOffs ∧ qIV = pt.pInVAll ∧ qIE = pt.pInEAll ∧
      qCE = pt.pCoreEAll ∧ qCVT = pt.pCoreVTop ∧ qCET = pt.pCoreETop :=
    ⟨hqCut, hqTot, hqRe, hqDVF, hqDVO, hqDEF, hqDEO, hqGF, hqGO, hqIV, hqIE, hqCE, hqCVT, hqCET⟩
  clear hqCut hqTot hqOL hqRM hqRe hqDVF hqDVO hqDEF hqDEO hqGF hqGO
    hqIV hqIE hqCE hqCVT hqCET
  have h8LS : 8 * (u.L * u.S) = 8 * u.L * u.S := (Nat.mul_assoc _ _ _).symm
  have hEqPack :
      qDVO = qDVF + 8 * (u.L * u.S) ∧ qDEF = qDVO + u.L + 1 ∧
      qDEO = qDEF + 8 * (u.L * u.S) ∧ qGF = qDEO + u.L + 1 ∧
      qGO = qGF + 8 * (u.L * u.S) ∧ qIV = qGO + u.L + 1 ∧
      qIE = qIV + u.L * u.nG ∧ qCE = qIE + u.L * u.mG ∧
      qCVT = qCE + u.L * u.mG ∧ qCET = qCVT + u.nG := by
    rw [h8LS]; exact ⟨haDVO, haDEF, haDEO, haGF, haGO, haIV, haIE, haCE, haCVT, haCET⟩
  clear haDVO haDEF haDEO haGF haGO haIV haIE haCE haCVT haCET
  -- Step through prologue register setup (`L`, `pCutOut`..`pCoreETop`, `dvPos`, `dePos`, `gamPos`)
  sep_step; have hL_eq : L = u.L := by wr_omega
  subst hL_eq
  sep_step; sep_step; sep_step; sep_step
  sep_step; have hpRe' : qRe = pReuseScr := haRe.trans hpReuseScr.symm; rcases hpRe' with rfl; clear haRe hpReuseScr
  sep_step; have hpDVF' : qDVF = pDVFlat := haDVF.trans hpDVFlat.symm; rcases hpDVF' with rfl; clear haDVF hpDVFlat
  sep_step; have hpDVO' : qDVO = pDVOffs := hEqPack.1.trans hpDVOffs.symm; rcases hpDVO' with rfl; clear hpDVOffs
  sep_step; have hpDEF' : qDEF = pDEFlat := hEqPack.2.1.trans hpDEFlat.symm; rcases hpDEF' with rfl; clear hpDEFlat
  sep_step; have hpDEO' : qDEO = pDEOffs := hEqPack.2.2.1.trans hpDEOffs.symm; rcases hpDEO' with rfl; clear hpDEOffs
  sep_step; have hpGF' : qGF = pGamFlat := hEqPack.2.2.2.1.trans hpGamFlat.symm; rcases hpGF' with rfl; clear hpGamFlat
  sep_step; have hpGO' : qGO = pGamOffs := hEqPack.2.2.2.2.1.trans hpGamOffs.symm; rcases hpGO' with rfl; clear hpGamOffs
  sep_step; have hpIV' : qIV = pInVAll := hEqPack.2.2.2.2.2.1.trans hpInVAll.symm; rcases hpIV' with rfl; clear hpInVAll
  sep_step; have hpIE' : qIE = pInEAll := hEqPack.2.2.2.2.2.2.1.trans hpInEAll.symm; rcases hpIE' with rfl; clear hpInEAll
  sep_step; have hpCE' : qCE = pCoreEAll := hEqPack.2.2.2.2.2.2.2.1.trans hpCoreEAll.symm; rcases hpCE' with rfl; clear hpCoreEAll
  sep_step; have hpCVT' : qCVT = pCoreVTop := hEqPack.2.2.2.2.2.2.2.2.1.trans hpCoreVTop.symm; rcases hpCVT' with rfl; clear hpCoreVTop
  sep_step; have hpCET' : qCET = pCoreETop := hEqPack.2.2.2.2.2.2.2.2.2.trans hpCoreETop.symm; rcases hpCET' with rfl; clear hpCoreETop hEqPack
  sep_step; sep_step; sep_step
  -- Pack initial loop state into the 8 invariant atoms
  let dvs := u.allD.map Cycle.verts
  let des := u.allD.map Cycle.edges
  let cutPrev : ℕ → List ℕ := fun i =>
    if i = 0 then List.replicate 8 0 else (u.cutIn (i - 1) (List.replicate 8 0)).cutOut
  let lenPrev : ℕ → List ℕ := fun i =>
    if i = 0 then [0, 0] else [(u.cycleAt (i - 1)).verts.length, (u.gamAt (i - 1)).length]
  have hInitCut : Assn.free qCut 8 = Assn.list qCut (cutPrev 0) := rfl
  have hInitOL : Assn.free qOL 2 = Assn.list qOL (lenPrev 0) := rfl
  sep_apply hInitCut
  sep_apply hInitOL
  sep_apply levelsAccMem_init u qDVF qDVO qDEF qDEO qGF qGO qIV qIE qCE
  sep_apply levelsTopMem_init u qCVT qCET hLpos
  have hCostInit : u.L * (70000 * u.S + 38000) = u.L * (70000 * u.S + 37900) + 100 * u.L := by ring
  -- Main `sep_for` loop over `i = 0 .. u.L` (only 8 memory atoms!)
  sep_for (fun i =>
    ⟨[pCyl, pCropDesc, pRectDesc, pPrepBuf, pPasteBuf, pCellsBuf,
      u.s, u.K, u.r, u.n, u.nG, u.mG, u.S, pLvlBuf,
      u.L, qCut, qTot, qOL, qRM, qRe, qDVF, qDVO, qDEF, qDEO, qGF, qGO,
      qIV, qIE, qCE, qCVT, qCET,
      (dvs.take i).flatten.length, (des.take i).flatten.length, (u.allGam.take i).flatten.length,
      i, 0,
      if i = 0 then 0 else (u.cycleAt (i - 1)).verts.length,
      if i = 0 then 0 else (u.gamAt (i - 1)).length],
     i ≤ u.L,
     (u.L - i) * (70000 * u.S + 37900) + 400,
     [lcRunSphereLevelsRO u pCyl pCropDesc pRectDesc pPrepBuf pPasteBuf pCellsBuf,
      Assn.free qTot 3,
      Assn.list qCut (cutPrev i),
      Assn.list qOL (lenPrev i),
      Assn.free qRM u.nG,
      Assn.free qRe (lcRunLvlReuseSpace u.S u.nG),
      levelsAccMem u qDVF qDVO qDEF qDEO qGF qGO qIV qIE qCE i,
      levelsTopMem u qCVT qCET i]⟩)
  · -- Loop body: level `i < u.L`
    have hi : i < u.L := by wr_omega
    have hDvsL : dvs.length = u.L := by simp [dvs, hDLen]
    have hDesL : des.length = u.L := by simp [des, hDLen]
    have hDvs_get : dvs[i]'(by wr_omega) = (u.cycleAt i).verts := by
      simp [dvs, hD_get i hi]
    have hDes_get : des[i]'(by wr_omega) = (u.cycleAt i).edges := by
      simp [des, hD_get i hi]
    have hDvs_le : (dvs.take i).flatten.length ≤ i * (8 * u.S) := by
      refine take_flatten_le dvs (8 * u.S) i (by wr_omega) fun j hj => ?_
      have hjL : j < u.L := by wr_omega
      have h1 : dvs[j]'hj = (u.cycleAt j).verts := by simp [dvs, hD_get j hjL]
      rw [h1]; exact (hAll j hjL).2.2.2.2.2.2.2.2.2.2.2.2.1
    have hDes_le : (des.take i).flatten.length ≤ i * (8 * u.S) := by
      refine take_flatten_le des (8 * u.S) i (by wr_omega) fun j hj => ?_
      have hjL : j < u.L := by wr_omega
      have h1 : des[j]'hj = (u.cycleAt j).edges := by simp [des, hD_get j hjL]
      rw [h1, hD_edg_eq_v j hjL]; exact (hAll j hjL).2.2.2.2.2.2.2.2.2.2.2.2.1
    have hGam_le : (u.allGam.take i).flatten.length ≤ i * (8 * u.S) := by
      refine take_flatten_le u.allGam (8 * u.S) i (by wr_omega) fun j hj => ?_
      have hjL : j < u.L := by wr_omega
      rw [hGam_get j hjL]
      exact (hGam_le_D j hjL).trans (hAll j hjL).2.2.2.2.2.2.2.2.2.2.2.2.1
    have hRem8S : i * (8 * u.S) + 8 * u.S ≤ 8 * u.L * u.S := by
      have h1 : (i + 1) * (8 * u.S) ≤ u.L * (8 * u.S) := Nat.mul_le_mul_right _ hi
      have h2 : (i + 1) * (8 * u.S) = i * (8 * u.S) + 8 * u.S := Nat.succ_mul _ _
      have h3 : u.L * (8 * u.S) = 8 * u.L * u.S := by ring
      wr_omega
    have hInV_end : i * u.nG + u.nG ≤ u.L * u.nG := by
      have h1 : (i + 1) * u.nG ≤ u.L * u.nG := Nat.mul_le_mul_right _ hi
      rw [Nat.succ_mul] at h1; exact h1
    have hInE_end : i * u.mG + u.mG ≤ u.L * u.mG := by
      have h1 : (i + 1) * u.mG ≤ u.L * u.mG := Nat.mul_le_mul_right _ hi
      rw [Nat.succ_mul] at h1; exact h1
    have hLvlI := hAll i hi
    rcases hLvlI with ⟨hrXaV, hrYaV, hrXbV, hrYbV, haxA, hayA, haxB, hayB,
      hSegPre, hSegOk, hVFL, hEFL, hDVL, hDVn, hDEm, hGamLt⟩
    obtain ⟨hs0, hr2K, hgi, hjA, hjB, hlsL, hSelL, hCiS, hrXaS, hrYaS, hrXbS, hrYbS,
      hCrL, hCr26, hRcL, hRc2, hpCyl, hpCr, hpRc, hpSel, h8n⟩ :=
      levels_seg_pre_extract hSegPre
    dsimp only [LcRunSphereLevelsInput.segsIn] at hs0 hr2K hgi hjA hjB hlsL hSelL hCiS hrXaS hrYaS hrXbS hrYbS hCrL hCr26 hRcL hRc2 hpCyl hpCr hpRc hpSel h8n
    have hGamAt_le : (u.gamAt i).length ≤ (u.cycleAt i).verts.length := hGam_le_D i hi
    have hD_e_v : (u.cycleAt i).edges.length = (u.cycleAt i).verts.length := hD_edg_eq_v i hi
    have hDvDeEq : (des.take i).flatten.length = (dvs.take i).flatten.length :=
      take_flatten_eq_of_len_eq des dvs i (by wr_omega) (by wr_omega) fun j hj => by
        have hjL : j < u.L := by wr_omega
        simp [des, dvs, hD_get j hjL, hD_edg_eq_v j hjL]
    -- 1. Write `pDVOffs[i]`, `pDEOffs[i]`, `pGamOffs[i]`
    have hDVO_len : (lcOffsPref ((u.allD.map Cycle.verts).take i) ++ List.replicate (u.L + 1 - i) 0).length = u.L + 1 :=
      offs_pref_len (u.allD.map Cycle.verts) (by wr_omega) hDvsL
    have hDEO_len : (lcOffsPref ((u.allD.map Cycle.edges).take i) ++ List.replicate (u.L + 1 - i) 0).length = u.L + 1 :=
      offs_pref_len (u.allD.map Cycle.edges) (by wr_omega) hDesL
    have hGO_len : (lcOffsPref (u.allGam.take i) ++ List.replicate (u.L + 1 - i) 0).length = u.L + 1 :=
      offs_pref_len u.allGam (by wr_omega) hGamLen
    have hSpOffs := levelsAccMem_split_offs u qDVF qDVO qDEF qDEO qGF qGO qIV qIE qCE i
    dsimp only at hSpOffs
    sep_apply hSpOffs
    sep_step
    sep_step
    sep_step
    have hMkAfter := levelsAccAfterOffs_mk u qDVF qDVO qDEF qDEO qGF qGO qIV qIE qCE i hi
    dsimp only at hMkAfter
    sep_apply hMkAfter
    -- 2. Call 1: `lcRunSphereLvlCut` (box the 5 untouched atoms)
    have hBoxCut :
        Assn.free qTot 3 * Assn.list qOL (lenPrev i) *
        Assn.free qRe (lcRunLvlReuseSpace u.S u.nG) *
        levelsAccAfterOffs u qDVF qDVO qDEF qDEO qGF qGO qIV qIE qCE i *
        levelsTopMem u qCVT qCET i =
        lcSepBox (
          Assn.free qTot 3 * Assn.list qOL (lenPrev i) *
          Assn.free qRe (lcRunLvlReuseSpace u.S u.nG) *
          levelsAccAfterOffs u qDVF qDVO qDEF qDEO qGF qGO qIV qIE qCE i *
          levelsTopMem u qCVT qCET i) := (lcSepBox_eq _).symm
    sep_apply hBoxCut
    sep_apply levels_ro_cut_split u pCyl pCropDesc pRectDesc pPrepBuf pPasteBuf pCellsBuf
    have hCutPrevL : (cutPrev i).length = 8 := by
      dsimp only [cutPrev]; split_ifs
      · simp
      · exact lvl_cut_len u (i - 1) _
    sep_step from (LcRunLvlCutInput.mk u.ls u.dCrop u.dRect u.selAll (cutPrev i)
      u.s u.r u.n u.g u.nG i u.S u.pSelAll)
    have hCutInd : Assn.list qCut
        (LcRunLvlCutInput.mk u.ls u.dCrop u.dRect u.selAll (cutPrev i)
          u.s u.r u.n u.g u.nG i u.S u.pSelAll).cutOut =
        Assn.list qCut (u.cutIn i (List.replicate 8 0)).cutOut := rfl
    sep_apply hCutInd
    sep_apply (levels_ro_cut_split u pCyl pCropDesc pRectDesc pPrepBuf pPasteBuf pCellsBuf).symm
    sep_apply hBoxCut.symm
    -- 3. Call 2: `lcRunSphereLvlSegs` (box the 5 untouched atoms)
    have hBoxSegs :
        Assn.free qTot 3 * Assn.list qOL (lenPrev i) * Assn.free qRM u.nG *
        levelsAccAfterOffs u qDVF qDVO qDEF qDEO qGF qGO qIV qIE qCE i *
        levelsTopMem u qCVT qCET i =
        lcSepBox (
          Assn.free qTot 3 * Assn.list qOL (lenPrev i) * Assn.free qRM u.nG *
          levelsAccAfterOffs u qDVF qDVO qDEF qDEO qGF qGO qIV qIE qCE i *
          levelsTopMem u qCVT qCET i) := (lcSepBox_eq _).symm
    sep_apply hBoxSegs
    sep_apply levels_ro_segs_split u i pCyl pCropDesc pRectDesc pPrepBuf pPasteBuf pCellsBuf qCut
    sep_apply reuse_peel_segs qRe u.S u.nG
    have hSegFree : Assn.free qRe (lcRunLvlSegsSpace u.S) =
        Assn.free qRe (lcRunLvlSegsSpace (u.segsIn i).S) := rfl
    sep_apply hSegFree
    have hSegPreQ : LcRunLvlSegsPre w (u.segsIn i) pCyl pCropDesc pRectDesc pPrepBuf qCut qRe := by
      rwa [hqSave.1, hqSave.2.2.1]
    sep_step from (u.segsIn i)
    sep_apply (levels_ro_segs_split u i pCyl pCropDesc pRectDesc pPrepBuf pPasteBuf pCellsBuf qCut).symm
    sep_apply hBoxSegs.symm
    -- 4. Call 3: `lcRunSphereLvlTrace` (split only the 6 needed buffers + box untouched)
    sep_apply levels_ro_trace_split u i
      (8 * u.L * u.S - (dvs.take i).flatten.length)
      (8 * u.L * u.S - (u.allGam.take i).flatten.length) (lenPrev i)
      pCyl pCropDesc pRectDesc pPrepBuf pPasteBuf pCellsBuf
    sep_apply lvl_seg_out_unfold u i qRe
    have hSpTr := levelsAccAfterOffs_split_trace u qDVF qDVO qDEF qDEO qGF qGO qIV qIE qCE i hi hDvDeEq
    dsimp only at hSpTr
    sep_apply hSpTr
    sep_apply levelsTopMem_unfold_lt u qCVT qCET i hi
    have hBoxTr :
        Assn.free qTot 3 * Assn.list qCut (u.cutIn i (List.replicate 8 0)).cutOut *
        Assn.free qRM u.nG *
        levelsAccFrozen u qDVF qDVO qDEF qDEO qGF qGO qIV qIE qCE i =
        lcSepBox (
          Assn.free qTot 3 * Assn.list qCut (u.cutIn i (List.replicate 8 0)).cutOut *
          Assn.free qRM u.nG *
          levelsAccFrozen u qDVF qDVO qDEF qDEO qGF qGO qIV qIE qCE i) := (lcSepBox_eq _).symm
    sep_apply hBoxTr
    have hLenPrevL : (lenPrev i).length = 2 := by dsimp only [lenPrev]; split_ifs <;> simp
    have hSegsLen4 : (u.segsIn i).segs.length = 4 := rfl
    have hDVL' : (gluePathsToCycle (u.segsIn i).segs).verts.length ≤ 8 * u.S := by
      rwa [← cycleAt_eq_def]
    have hDVn' : ∀ v ∈ (gluePathsToCycle (u.segsIn i).segs).verts, v < u.nG := by
      rwa [← cycleAt_eq_def]
    have hDEm' : ∀ e ∈ (gluePathsToCycle (u.segsIn i).segs).edges,
        e < u.mG ∧ 10 * (lcEdgeCellTabDet u.sphCells u.mG).getD e 0 + 10 ≤ u.sphChord.length := by
      rwa [← cycleAt_eq_def]
    have hGamLt' : ∀ z ∈ traceCycleDet (gluePathsToCycle (u.segsIn i).segs)
        (fun v => decide ((lcNodeMaskDet u.A_sph u.nG).getD v 0 ≠ 0))
        (fun e => (lcEdgeCellTabDet u.sphCells u.mG).getD e 0)
        (chordLookup10 u.sphChord), z < u.A_sph.F := by
      rwa [← cycleAt_eq_def, ← gamAt_eq_def]
    sep_step from (LcRunLvlTraceInput.mk u.A_sph u.fOpen u.fOut u.sphCells u.sphFaceAs u.sphChord
      (u.segsIn i).segs (lenPrev i) u.nG u.mG u.S u.L i
      (8 * u.L * u.S - (dvs.take i).flatten.length)
      (8 * u.L * u.S - (u.allGam.take i).flatten.length))
    have hTrFold := trace_post_fold u i
      (8 * u.L * u.S - (dvs.take i).flatten.length)
      (8 * u.L * u.S - (u.allGam.take i).flatten.length) (lenPrev i)
      (qDVF + (dvs.take i).flatten.length) (qDEF + (des.take i).flatten.length)
      (qGF + (u.allGam.take i).flatten.length)
      (qIV + i * u.nG) (qIE + i * u.mG) (qCE + i * u.mG) qCVT qCET qOL
    dsimp only at hTrFold
    sep_apply hTrFold
    sep_apply hBoxTr.symm
    sep_apply (levels_ro_trace_split u i
      (8 * u.L * u.S - (dvs.take i).flatten.length)
      (8 * u.L * u.S - (u.allGam.take i).flatten.length) (lenPrev i)
      pCyl pCropDesc pRectDesc pPrepBuf pPasteBuf pCellsBuf).symm
    -- 5. Merge level `i` outputs back into `levelsAccMem ... (i + 1)` and `levelsTopMem ... (i + 1)`
    have hMrg := levelsAccFrozen_merge_next u qDVF qDVO qDEF qDEO qGF qGO qIV qIE qCE i hi hDvDeEq
    dsimp only at hMrg
    sep_apply hMrg
    sep_apply levelsTopMem_step u qCVT qCET i
    -- 6. Read `dLen, gLen`, advance `dvPos, dePos, gamPos`
    have hDV_add_lt : (dvs.take i).flatten.length + (u.cycleAt i).verts.length < 2 ^ w := by wr_omega
    have hDE_add_lt : (des.take i).flatten.length + (u.cycleAt i).verts.length < 2 ^ w := by wr_omega
    have hGam_add_lt : (u.allGam.take i).flatten.length + (u.gamAt i).length < 2 ^ w := by wr_omega
    clear hs0 hr2K hgi hjA hjB hlsL hSelL hCiS hrXaS hrYaS hrXbS hrYbS
      hCrL hCr26 hRcL hRc2 hpCyl hpCr hpRc hpSel h8n
      hrXaV hrYaV hrXbV hrYbV haxA hayA haxB hayB hSegPre hSegOk hVFL hEFL hDVn hDEm hGamLt
      hSpOffs hMkAfter hBoxCut hCutPrevL hCutInd hBoxSegs hSegFree hSegPreQ
      hSpTr hBoxTr hLenPrevL hSegsLen4 hDVL' hDVn' hDEm' hGamLt' hTrFold hMrg
      hDVO_len hDEO_len hGO_len
    sep_step; simp only [List.getElem_cons_zero] at hdLen; subst dLen
    sep_step; simp only [List.getElem_cons_succ, List.getElem_cons_zero] at hgLen; subst gLen
    have hCutNext : Assn.list qCut (u.cutIn i (List.replicate 8 0)).cutOut =
        Assn.list qCut (cutPrev (i + 1)) := by simp [cutPrev]
    have hOLNext : Assn.list qOL [(u.cycleAt i).verts.length, (u.gamAt i).length] =
        Assn.list qOL (lenPrev (i + 1)) := by simp [lenPrev]
    sep_apply hCutNext
    sep_apply hOLNext
    have hDV_step : (dvs.take (i + 1)).flatten.length =
        (dvs.take i).flatten.length + (u.cycleAt i).verts.length := by
      rw [take_flatten_step dvs (by wr_omega), List.length_append, hDvs_get]
    have hDE_step : (des.take (i + 1)).flatten.length =
        (des.take i).flatten.length + (u.cycleAt i).verts.length := by
      rw [take_flatten_step des (by wr_omega), List.length_append, hDes_get, hD_e_v]
    have hGam_step : (u.allGam.take (i + 1)).flatten.length =
        (u.allGam.take i).flatten.length + (u.gamAt i).length := by
      rw [take_flatten_step u.allGam (by wr_omega), List.length_append, hGam_get i hi]
    dsimp only [lcRunSphereLvlCutCost, lcRunSphereLvlSegsCost, lcRunSphereLvlTraceCost]
    have hL_step : (u.L - i) * (70000 * u.S + 37900) =
        (u.L - (i + 1)) * (70000 * u.S + 37900) + (70000 * u.S + 37900) := by
      rw [show u.L - i = (u.L - (i + 1)) + 1 by wr_omega, Nat.succ_mul]
    sep_step; sep_step; sep_step
  -- Post-loop: `i = u.L`, write final CSR sentinels & totals `[dvPos, dePos, gamPos]`, return 0
  have hDvsL_fin : (u.allD.map Cycle.verts).length = u.L := by simp [hDLen]
  have hDesL_fin : (u.allD.map Cycle.edges).length = u.L := by simp [hDLen]
  have hDVO_len_fin : (lcOffsPref ((u.allD.map Cycle.verts).take u.L) ++ List.replicate (u.L + 1 - u.L) 0).length = u.L + 1 :=
    offs_pref_len (u.allD.map Cycle.verts) (le_refl u.L) hDvsL_fin
  have hDEO_len_fin : (lcOffsPref ((u.allD.map Cycle.edges).take u.L) ++ List.replicate (u.L + 1 - u.L) 0).length = u.L + 1 :=
    offs_pref_len (u.allD.map Cycle.edges) (le_refl u.L) hDesL_fin
  have hGO_len_fin : (lcOffsPref (u.allGam.take u.L) ++ List.replicate (u.L + 1 - u.L) 0).length = u.L + 1 :=
    offs_pref_len u.allGam (le_refl u.L) hGamLen
  have hSpFin := levelsAccMem_split_offs u qDVF qDVO qDEF qDEO qGF qGO qIV qIE qCE u.L
  dsimp only at hSpFin
  sep_apply hSpFin
  sep_step; sep_step; sep_step
  sep_step; sep_step; sep_step
  have hFinOut := levelsAccFinal_merge_out u pLvlBuf
  dsimp only at hFinOut
  rcases hqSave with ⟨_, hqTot, _, hqDVF, hqDVO, hqDEF, hqDEO, hqGF, hqGO,
    hqIV, hqIE, hqCE, hqCVT, hqCET⟩
  rw [← hqTot, ← hqDVF, ← hqDVO, ← hqDEF, ← hqDEO, ← hqGF, ← hqGO,
    ← hqIV, ← hqIE, ← hqCE, ← hqCVT, ← hqCET] at hFinOut
  sep_apply hFinOut
  sep_step

end MinorDecomp
