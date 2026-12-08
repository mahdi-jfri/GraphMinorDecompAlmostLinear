/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MinorDecomp.Nest.BandAlgoLetterCrossRunSphereSkel
public import MinorDecomp.Nest.BandAlgoLetterHandleRunSpherePaste
public import MinorDecomp.Nest.BandAlgoGlueMap
import MinorDecomp.Nest.BandAlgoLetterCrossRunCropMath
import WordRAM.Sep.Tactic
import WordRAM.Syntax
import MinorDecomp.Wram.FastArithHook

/-!
# Stage (d) Cycle-4 Paste and Sphere Map Unpacking (`BandAlgoLetterCrossRunSpherePaste`)

Implements and verifies `lcRunSpherePaste` (Stage (d), Call 19b): copies the four `otn` tables
into a contiguous tracked buffer, invokes `lhRunPasteRing` to paste the four chord pieces
`W1, S1, W2, S2` into `B4`, and unpacks the resulting sphere map `A_sph` into its four flat flag
tables `(pSphT0, pSphT1, pSphT2, pSphLb)` via `lcUnpackMap` (6 calls total, `O(S)` time and
`2692 * S + 1566` words of workspace).
-/

namespace MinorDecomp

open WordRAM WordRAM.Sep WordRAM.Std MinorDecomp.Nest MinorDecomp.Wall MinorDecomp.Wram

/-! ## 1. Workspace Layout, Program, and Specification -/

@[expose] public section

/-- Workspace size of `lcRunSpherePaste`:
- `0 .. 4`: `pPieces` (`[pE0, pE1, pE2, pE3]`);
- `4 .. 8`: `pLens` (`[F_A, F_R, F_A, F_R]`);
- `8 .. 9`: `pOutPtr` (receives `pFinal`);
- `9 .. 12`: `pSphMeta` (receives `[A_sph.F, fOpen, fOut]`);
- `12 .. 4 * S + 18`: `pTrack` (`[2, 6, 10, 14, 0, 16] ++ otn0 ++ otn1 ++ otn2 ++ otn3`);
- `4 * S + 18 .. 340 * S + 210`: four sphere tables `(pSphT0, pSphT1, pSphT2, pSphLb)`,
  each capacity `84 * S + 48`;
- `340 * S + 210 .. 2692 * S + 1566`: bump arena `2352 * S + 1356` for `lhRunPasteRing`. -/
def lcRunSpherePasteSpace (S : ℕ) : ℕ := 2692 * S + 1566

/-- Offset of `[A_sph.F, fOpen, fOut]` inside `pPasteBuf`. -/
def lcRunPasteMetaOff : ℕ := 9

/-- Offset of `[mp0, mp1, mp2, mp3]` inside `pPasteBuf` (`pTrack + 6`). -/
def lcRunPasteMpOff : ℕ := 18

/-- Offset of sphere table `k ∈ {0, 1, 2, 3}` (`T0, T1, T2, Lb`) inside `pPasteBuf`. -/
def lcRunPasteSphTabOff (S k : ℕ) : ℕ := 4 * S + 18 + k * (84 * S + 48)

/-- Paste `W1, S1, W2, S2` into `B4`, remap `fOpen, fOut, otn0..otn3`, and unpack `A_sph`
(6 calls: `4 × bandCopy`, `lhRunPasteRing`, `lcUnpackMap`). -/
wram_def lcRunSpherePaste (copyP pasteRingP unpackMapP : ℕ)
    (pWork, pSkelBuf, pRefDesc, S, pPasteBuf) {
  FA := mem[pRefDesc + 14]
  FR := mem[pRefDesc + 15]
  pB4 := pSkelBuf + 320 * S + 288
  pE0 := pSkelBuf + 640 * S + 481
  pE1 := pE0 + 4 * S + 1
  pE2 := pE1 + 4 * S + 1
  pE3 := pE2 + 4 * S + 1
  mem[pPasteBuf + 0] := pE0
  mem[pPasteBuf + 1] := pE1
  mem[pPasteBuf + 2] := pE2
  mem[pPasteBuf + 3] := pE3
  mem[pPasteBuf + 4] := FA
  mem[pPasteBuf + 5] := FR
  mem[pPasteBuf + 6] := FA
  mem[pPasteBuf + 7] := FR
  pTrack := pPasteBuf + 12
  mem[pTrack + 0] := 2
  mem[pTrack + 1] := 6
  mem[pTrack + 2] := 10
  mem[pTrack + 3] := 14
  mem[pTrack + 4] := 0
  mem[pTrack + 5] := 16
  blk := 37 * S + 18
  pB0 := pWork + 33 * S + 15
  r := copyP(pB0 + 32 * S + 12, pTrack + 6, FA)
  r := copyP(pB0 + blk + 32 * S + 12, pTrack + 6 + FA, FR)
  r := copyP(pB0 + 2 * blk + 32 * S + 12, pTrack + 6 + FA + FR, FA)
  r := copyP(pB0 + 3 * blk + 32 * S + 12, pTrack + 6 + 2 * FA + FR, FR)
  pGlue := pWork + 181 * S + 87 + 20 * S + 33
  pHp := pPasteBuf + 340 * S + 210
  r := pasteRingP(pB4, 4, pPasteBuf, pGlue, pPasteBuf + 4, 2, pTrack, pHp, pPasteBuf + 8)
  pFinal := mem[pPasteBuf + 8]
  tabCap := 84 * S + 48
  pT0 := pPasteBuf + 4 * S + 18
  pT1 := pT0 + tabCap
  pT2 := pT1 + tabCap
  pLb := pT2 + tabCap
  Fsph := unpackMapP(pFinal, pT0, pT1, pT2, pLb)
  fOpen := mem[pTrack + 4]
  fOut := mem[pTrack + 5]
  mem[pPasteBuf + 9] := Fsph
  mem[pPasteBuf + 10] := fOpen
  mem[pPasteBuf + 11] := fOut
  return Fsph
}

/-- Input of `lcRunSpherePaste`. -/
structure LcRunSpherePasteInput where
  B4 : NodeMap
  M0 : NodeMap
  M1 : NodeMap
  M2 : NodeMap
  M3 : NodeMap
  g0 : ℕ
  g1 : ℕ
  g2 : ℕ
  g3 : ℕ
  otn0 : List ℕ
  otn1 : List ℕ
  otn2 : List ℕ
  otn3 : List ℕ
  dRef : List ℕ
  FA : ℕ
  FR : ℕ
  S : ℕ

/-- The 4-piece list `[(2, M0, g0), (6, M1, g1), (10, M2, g2), (14, M3, g3)]`. -/
def LcRunSpherePasteInput.pcs (u : LcRunSpherePasteInput) : List (ℕ × NodeMap × ℕ) :=
  [(2, u.M0, u.g0), (6, u.M1, u.g1), (10, u.M2, u.g2), (14, u.M3, u.g3)]

/-- Explicit linear cost of `lcRunSpherePaste`: `O(S + 1)`. -/
def lcRunSpherePasteCost (S : ℕ) : ℕ := 255000 * S + 155000

/-- Read-only tables read by `lcRunSpherePaste`. -/
def lcRunSpherePasteRO (u : LcRunSpherePasteInput) (pWork pSkelBuf pRefDesc : ℕ) : Assn :=
  let blk := lcRunChordPieceBlockSpace u.S
  let b0 := lcRunChordPieceBufPtrs (pWork + 33 * u.S + 15) u.S
  let b1 := lcRunChordPieceBufPtrs (pWork + 33 * u.S + 15 + blk) u.S
  let b2 := lcRunChordPieceBufPtrs (pWork + 33 * u.S + 15 + 2 * blk) u.S
  let b3 := lcRunChordPieceBufPtrs (pWork + 33 * u.S + 15 + 3 * blk) u.S
  Assn.list pRefDesc u.dRef *
  Assn.list (pWork + 181 * u.S + 87 + 20 * u.S + 33) [u.g0, u.g1, u.g2, u.g3] *
  Assn.list b0.pOTN u.otn0 * Assn.list b1.pOTN u.otn1 *
  Assn.list b2.pOTN u.otn2 * Assn.list b3.pOTN u.otn3 *
  Assn.list (pSkelBuf + lcRunSkelB4Off u.S) u.B4.encode *
  Assn.list (pSkelBuf + lcRunSkelPieceOff u.S 0) u.M0.encode *
  Assn.list (pSkelBuf + lcRunSkelPieceOff u.S 1) u.M1.encode *
  Assn.list (pSkelBuf + lcRunSkelPieceOff u.S 2) u.M2.encode *
  Assn.list (pSkelBuf + lcRunSkelPieceOff u.S 3) u.M3.encode

/-- Output tables delivered inside `pPasteBuf` by `lcRunSpherePaste`:
`[A_sph.F, fOpen, fOut]`, the four remapped `otn` tables `mp0..mp3`, and the four unpacked flag
tables of `A_sph`. -/
noncomputable def lcRunSpherePasteOut (u : LcRunSpherePasteInput) (pPasteBuf : ℕ) : Assn :=
  let res := letterPasteRingDet u.B4 u.pcs
  let A_sph := res.1
  let liftB := res.2.1
  let liftP := res.2.2
  let mp0 := u.otn0.map (liftP.getD 0 id)
  let mp1 := u.otn1.map (liftP.getD 1 id)
  let mp2 := u.otn2.map (liftP.getD 2 id)
  let mp3 := u.otn3.map (liftP.getD 3 id)
  Assn.list (pPasteBuf + lcRunPasteMetaOff) [A_sph.F, liftB 0, liftB 16] *
  Assn.list (pPasteBuf + lcRunPasteMpOff) mp0 *
  Assn.list (pPasteBuf + lcRunPasteMpOff + u.FA) mp1 *
  Assn.list (pPasteBuf + lcRunPasteMpOff + u.FA + u.FR) mp2 *
  Assn.list (pPasteBuf + lcRunPasteMpOff + 2 * u.FA + u.FR) mp3 *
  Assn.list (pPasteBuf + lcRunPasteSphTabOff u.S 0) (mapT0Table A_sph.toMap) *
  Assn.list (pPasteBuf + lcRunPasteSphTabOff u.S 1) (mapT1Table A_sph.toMap) *
  Assn.list (pPasteBuf + lcRunPasteSphTabOff u.S 2) (mapT2Table A_sph.toMap) *
  Assn.list (pPasteBuf + lcRunPasteSphTabOff u.S 3) (nodeMapLabEnc A_sph)

/-- Specification of `lcRunSpherePaste`. -/
noncomputable def lcRunSpherePasteSpec (w : ℕ) : Spec LcRunSpherePasteInput where
  pre := fun u args =>
    ⨆ (pWork : ℕ) (pSkelBuf : ℕ) (pRefDesc : ℕ) (pPasteBuf : ℕ),
      ⌜args = [pWork, pSkelBuf, pRefDesc, u.S, pPasteBuf] ∧
        LhRunPasteRingValid u.B4 u.pcs ∧
        16 ≤ u.B4.F ∧ u.B4.F ≤ 80 * u.S + 48 ∧
        u.M0.F ≤ u.S ∧ u.M1.F ≤ u.S ∧ u.M2.F ≤ u.S ∧ u.M3.F ≤ u.S ∧
        (letterPasteRingDet u.B4 u.pcs).1.F ≤ 84 * u.S + 48 ∧
        u.FA ≤ u.S ∧ u.FR ≤ u.S ∧
        u.otn0.length = u.FA ∧ u.otn1.length = u.FR ∧
        u.otn2.length = u.FA ∧ u.otn3.length = u.FR ∧
        (∀ z ∈ u.otn0, z ≤ u.M0.F) ∧ (∀ z ∈ u.otn1, z ≤ u.M1.F) ∧
        (∀ z ∈ u.otn2, z ≤ u.M2.F) ∧ (∀ z ∈ u.otn3, z ≤ u.M3.F) ∧
        u.dRef.length = 16 ∧ u.dRef[14]! = u.FA ∧ u.dRef[15]! = u.FR ∧
        pWork + lcRunChordsWorkSpace u.S < 2 ^ w ∧
        pSkelBuf + lcRunSphereSkelSpace u.S < 2 ^ w ∧
        pRefDesc + 16 < 2 ^ w ∧
        pPasteBuf + lcRunSpherePasteSpace u.S < 2 ^ w ∧
        168 * u.S + 98 < 2 ^ w⌝ *
      lcRunSpherePasteRO u pWork pSkelBuf pRefDesc *
      Assn.free pPasteBuf (lcRunSpherePasteSpace u.S)
  post := fun u args ret =>
    ⨆ (pWork : ℕ) (pSkelBuf : ℕ) (pRefDesc : ℕ) (pPasteBuf : ℕ),
      ⌜args = [pWork, pSkelBuf, pRefDesc, u.S, pPasteBuf] ∧
        ret = (letterPasteRingDet u.B4 u.pcs).1.F⌝ *
      lcRunSpherePasteRO u pWork pSkelBuf pRefDesc *
      lcRunSpherePasteOut u pPasteBuf

end

/-! ## 2. Pure Bridge & Proof of `lcRunSpherePaste_meets` -/

private lemma free_peel (q a b : ℕ) :
    Assn.free q (a + b) = Assn.free q a * Assn.free (q + a) b := by
  unfold Assn.free; rw [List.replicate_add, Assn.list_append, List.length_replicate]

private lemma free_shrink {q n cap : ℕ} (h : n ≤ cap) :
    Assn.free q cap ≤ Assn.free q n * Assn.gc := by
  rw [show cap = n + (cap - n) by wr_omega, free_peel]
  exact Assn.mul_le_mul_gc (Assn.noDebt_free _ _)

private lemma tab_eq_mapT0 (p : ℕ) (M : Map) :
    Assn.list p (tab M.F M.t0N) = Assn.list p (mapT0Table M) := by
  have h := lcRun_tab_t0_merge p M (cap := M.F) le_rfl
  simpa [Assn.free, Assn.list] using h.symm

private lemma tab_eq_mapT1 (p : ℕ) (M : Map) :
    Assn.list p (tab M.F M.t1N) = Assn.list p (mapT1Table M) := by
  have h := lcRun_tab_t1_merge p M (cap := M.F) le_rfl
  simpa [Assn.free, Assn.list] using h.symm

private lemma tab_eq_mapT2 (p : ℕ) (M : Map) :
    Assn.list p (tab M.F M.t2N) = Assn.list p (mapT2Table M) := by
  have h := lcRun_tab_t2_merge p M (cap := M.F) le_rfl
  simpa [Assn.free, Assn.list] using h.symm

private lemma tab_eq_lab (p : ℕ) (M : NodeMap) :
    Assn.list p (tab M.F M.labN) = Assn.list p (nodeMapLabEnc M) := by
  have h := lcRun_tab_lab_merge p M (cap := M.F) le_rfl
  simpa [Assn.free, Assn.list] using h.symm

private lemma peel_paste_buf (pPasteBuf S FA FR : ℕ) (hFA : FA ≤ S) (hFR : FR ≤ S) :
    Assn.free pPasteBuf (lcRunSpherePasteSpace S) ≤
      Assn.free pPasteBuf 4 * Assn.free (pPasteBuf + 4) 4 *
      Assn.free (pPasteBuf + 8) 1 * Assn.free (pPasteBuf + 9) 3 *
      Assn.free (pPasteBuf + 12) 6 *
      Assn.free (pPasteBuf + 18) FA *
      Assn.free (pPasteBuf + 18 + FA) FR *
      Assn.free (pPasteBuf + 18 + FA + FR) FA *
      Assn.free (pPasteBuf + 18 + 2 * FA + FR) FR *
      Assn.free (pPasteBuf + lcRunPasteSphTabOff S 0) (84 * S + 48) *
      Assn.free (pPasteBuf + lcRunPasteSphTabOff S 1) (84 * S + 48) *
      Assn.free (pPasteBuf + lcRunPasteSphTabOff S 2) (84 * S + 48) *
      Assn.free (pPasteBuf + lcRunPasteSphTabOff S 3) (84 * S + 48) *
      Assn.free (pPasteBuf + 340 * S + 210) (2352 * S + 1356) * Assn.gc := by
  have h1 : lcRunSpherePasteSpace S = 4 + (4 + (1 + (3 + ((6 + (2 * FA + 2 * FR)) +
      ((4 * S - (2 * FA + 2 * FR)) + ((84 * S + 48) + ((84 * S + 48) + ((84 * S + 48) +
      ((84 * S + 48) + (2352 * S + 1356)))))))))) := by
    unfold lcRunSpherePasteSpace; wr_omega
  rw [h1,
    free_peel pPasteBuf 4,
    free_peel (pPasteBuf + 4) 4,
    show pPasteBuf + 4 + 4 = pPasteBuf + 8 by wr_omega,
    free_peel (pPasteBuf + 8) 1,
    show pPasteBuf + 8 + 1 = pPasteBuf + 9 by wr_omega,
    free_peel (pPasteBuf + 9) 3,
    show pPasteBuf + 9 + 3 = pPasteBuf + 12 by wr_omega,
    free_peel (pPasteBuf + 12) (6 + (2 * FA + 2 * FR)),
    free_peel (pPasteBuf + 12 + (6 + (2 * FA + 2 * FR))) (4 * S - (2 * FA + 2 * FR)),
    show pPasteBuf + 12 + (6 + (2 * FA + 2 * FR)) + (4 * S - (2 * FA + 2 * FR)) =
      pPasteBuf + lcRunPasteSphTabOff S 0 by unfold lcRunPasteSphTabOff; wr_omega,
    free_peel (pPasteBuf + lcRunPasteSphTabOff S 0) (84 * S + 48),
    show pPasteBuf + lcRunPasteSphTabOff S 0 + (84 * S + 48) = pPasteBuf + lcRunPasteSphTabOff S 1 by
      unfold lcRunPasteSphTabOff; wr_omega,
    free_peel (pPasteBuf + lcRunPasteSphTabOff S 1) (84 * S + 48),
    show pPasteBuf + lcRunPasteSphTabOff S 1 + (84 * S + 48) = pPasteBuf + lcRunPasteSphTabOff S 2 by
      unfold lcRunPasteSphTabOff; wr_omega,
    free_peel (pPasteBuf + lcRunPasteSphTabOff S 2) (84 * S + 48),
    show pPasteBuf + lcRunPasteSphTabOff S 2 + (84 * S + 48) = pPasteBuf + lcRunPasteSphTabOff S 3 by
      unfold lcRunPasteSphTabOff; wr_omega,
    free_peel (pPasteBuf + lcRunPasteSphTabOff S 3) (84 * S + 48),
    show pPasteBuf + lcRunPasteSphTabOff S 3 + (84 * S + 48) = pPasteBuf + 340 * S + 210 by
      unfold lcRunPasteSphTabOff; wr_omega]
  have htrk : Assn.free (pPasteBuf + 12) (6 + (2 * FA + 2 * FR)) =
      Assn.free (pPasteBuf + 12) 6 * Assn.free (pPasteBuf + 18) FA *
      Assn.free (pPasteBuf + 18 + FA) FR * Assn.free (pPasteBuf + 18 + FA + FR) FA *
      Assn.free (pPasteBuf + 18 + 2 * FA + FR) FR := by
    rw [show 6 + (2 * FA + 2 * FR) = 6 + (FA + (FR + (FA + FR))) by wr_omega,
      free_peel (pPasteBuf + 12) 6,
      show pPasteBuf + 12 + 6 = pPasteBuf + 18 by wr_omega,
      free_peel (pPasteBuf + 18) FA,
      free_peel (pPasteBuf + 18 + FA) FR,
      free_peel (pPasteBuf + 18 + FA + FR) FA,
      show pPasteBuf + 18 + FA + FR + FA = pPasteBuf + 18 + 2 * FA + FR by wr_omega]
    ac_rfl
  rw [htrk]
  have hdrop : ∀ (P Q : Assn) [Affine Q], P * Q ≤ P * Assn.gc :=
    fun _ _ _ => Assn.mul_le_mul_gc Affine.noDebt
  refine (by ac_rfl : _ = _ * Assn.free (pPasteBuf + 12 + (6 + (2 * FA + 2 * FR)))
    (4 * S - (2 * FA + 2 * FR))).trans_le (hdrop _ _)

private lemma track_buf_split (pTrack FA FR : ℕ) (hdr mp0 mp1 mp2 mp3 : List ℕ)
    (hH : hdr.length = 6) (h0 : mp0.length = FA) (h1 : mp1.length = FR)
    (h2 : mp2.length = FA) :
    Assn.list pTrack (hdr ++ mp0 ++ mp1 ++ mp2 ++ mp3) =
      Assn.list pTrack hdr *
      Assn.list (pTrack + 6) mp0 *
      Assn.list (pTrack + 6 + FA) mp1 *
      Assn.list (pTrack + 6 + FA + FR) mp2 *
      Assn.list (pTrack + 6 + 2 * FA + FR) mp3 := by
  rw [Assn.list_append, Assn.list_append, Assn.list_append, Assn.list_append]
  simp only [List.length_append, hH, h0, h1, h2]
  rw [show pTrack + (6 + FA) = pTrack + 6 + FA by wr_omega,
      show pTrack + (6 + FA + FR) = pTrack + 6 + FA + FR by wr_omega,
      show pTrack + (6 + FA + FR + FA) = pTrack + 6 + 2 * FA + FR by wr_omega]

private lemma paste_ro_unfold (u : LcRunSpherePasteInput) (pWork pSkelBuf pRefDesc : ℕ) :
    lcRunSpherePasteRO u pWork pSkelBuf pRefDesc =
      Assn.list pRefDesc u.dRef *
      Assn.list (pWork + 181 * u.S + 87 + 20 * u.S + 33) [u.g0, u.g1, u.g2, u.g3] *
      Assn.list (pWork + 33 * u.S + 15 + 32 * u.S + 12) u.otn0 *
      Assn.list (pWork + 33 * u.S + 15 + (37 * u.S + 18) + 32 * u.S + 12) u.otn1 *
      Assn.list (pWork + 33 * u.S + 15 + 2 * (37 * u.S + 18) + 32 * u.S + 12) u.otn2 *
      Assn.list (pWork + 33 * u.S + 15 + 3 * (37 * u.S + 18) + 32 * u.S + 12) u.otn3 *
      Assn.list (pSkelBuf + lcRunSkelB4Off u.S) u.B4.encode *
      Assn.list (pSkelBuf + lcRunSkelPieceOff u.S 0) u.M0.encode *
      Assn.list (pSkelBuf + lcRunSkelPieceOff u.S 1) u.M1.encode *
      Assn.list (pSkelBuf + lcRunSkelPieceOff u.S 2) u.M2.encode *
      Assn.list (pSkelBuf + lcRunSkelPieceOff u.S 3) u.M3.encode := by
  unfold lcRunSpherePasteRO
  dsimp only [lcRunChordPieceBlockSpace, lcRunChordPieceBufPtrs]

private lemma lhRunPasteTrackBuf_eq4 (u : LcRunSpherePasteInput) :
    let res := letterPasteRingDet u.B4 u.pcs
    lhRunPasteTrackBuf u.B4 u.pcs [0, 16] [u.otn0, u.otn1, u.otn2, u.otn3] u.pcs.length =
      [res.2.1 2, res.2.1 6, res.2.1 10, res.2.1 14, res.2.1 0, res.2.1 16] ++
      u.otn0.map (res.2.2.getD 0 id) ++ u.otn1.map (res.2.2.getD 1 id) ++
      u.otn2.map (res.2.2.getD 2 id) ++ u.otn3.map (res.2.2.getD 3 id) := by
  dsimp only [lhRunPasteTrackBuf, lhRunPasteTrackActive, lhRunPastePref]
  rw [List.take_length, show u.pcs.length = 4 from rfl]
  simp only [List.range_succ, List.range_zero, List.nil_append, List.flatMap_append,
    List.flatMap_cons, List.flatMap_nil, List.getD_cons_zero, List.getD_cons_succ,
    List.drop_succ_cons, List.drop_zero, List.flatten_nil, List.append_nil,
    LcRunSpherePasteInput.pcs, List.map_cons, List.map_nil, List.append_assoc,
    letterPasteRingDet]
  rfl

private lemma se_weaken_list {w : ℕ} {p : Program} {names : List String} {l : List ℕ} {c : ℤ}
    {Hs Hs' : List Assn} {s : Stmt} {Q : Outcome → Regs → Assn}
    (h : Hs.prod ≤ Hs'.prod * Assn.gc)
    (hSE : SE w p names l c Hs' s Q) : SE w p names l c Hs s Q := by
  have h1 : SE w p names l c [Hs'.prod] s Q := by
    unfold SE at hSE ⊢; simpa using hSE
  have h2 : SE w p names l c [Hs.prod] s Q :=
    SE.weaken (pre := []) (post := []) h h1
  unfold SE at h2 ⊢; simpa using h2

attribute [local irreducible] lcRunSpherePasteRO lcRunSpherePasteOut letterPasteRingDet lhRunPasteTrackBuf

set_option maxHeartbeats 800000 in
public theorem lcRunSpherePaste_meets {w : ℕ} {p : Program}
    {fn copyP pasteRingP unpackMapP : ℕ}
    (hp : p.procs[fn]? = some (lcRunSpherePaste copyP pasteRingP unpackMapP))
    (hCp : Meets w p copyP ((bandCopySpec w).withCost fun x _ => 40 * x.1.length + 20))
    (hPR : Meets w p pasteRingP ((lhRunPasteRingSpec w).withCost fun x _ => lhRunPasteRingCost x))
    (hUM : Meets w p unpackMapP ((lcUnpackMapSpec w).withCost fun x _ => lcUnpackMapCost x.1.F)) :
    Meets w p fn ((lcRunSpherePasteSpec w).withCost fun u _ => lcRunSpherePasteCost u.S) := by
  sep_enter u with hVal hB4Lo hB4Hi hF0 hF1 hF2 hF3 hSphF hFA hFR
    hO0L hO1L hO2L hO3L hO0Le hO1Le hO2Le hO3Le hRfL hRf14 hRf15
    hpWk hpSk hpRf hpPa hw168
  dsimp only [lcRunSpherePasteCost]
  dsimp only [lcRunChordsWorkSpace] at hpWk
  dsimp only [lcRunSphereSkelSpace] at hpSk
  dsimp only [lcRunSpherePasteSpace] at hpPa
  have hw1566 : 1566 < 2 ^ w :=
    lt_of_le_of_lt (Nat.le_trans (Nat.le_add_left _ _) (Nat.le_add_left _ _)) hpPa
  have : 288 < 2 ^ w := lt_trans (by decide) hw1566
  have : 320 < 2 ^ w := lt_trans (by decide) hw1566
  have : 340 < 2 ^ w := lt_trans (by decide) hw1566
  have : 481 < 2 ^ w := lt_trans (by decide) hw1566
  have : 640 < 2 ^ w := lt_trans (by decide) hw1566
  have hRf14' : u.dRef[14]'(by wr_omega) = u.FA := by rw [← getElem!_pos u.dRef 14 (by wr_omega)]; exact hRf14
  have hRf15' : u.dRef[15]'(by wr_omega) = u.FR := by rw [← getElem!_pos u.dRef 15 (by wr_omega)]; exact hRf15
  sep_apply paste_ro_unfold u pWork pSkelBuf pRefDesc
  sep_apply peel_paste_buf pPasteBuf u.S u.FA u.FR hFA hFR
  -- Read FA, FR, compute pointers, fill pPieces, pLens, pTrack[0..5]
  sep_step; rw [hRf14'] at hFA_1; subst FA
  sep_step; rw [hRf15'] at hFR_1; subst FR
  sep_step; subst pB4
  sep_step; subst pE0
  sep_step; subst pE1
  sep_step; subst pE2
  sep_step; subst pE3
  sep_step; sep_step; sep_step; sep_step
  sep_step; sep_step; sep_step; sep_step
  sep_step
  sep_step; sep_step; sep_step; sep_step; sep_step; sep_step
  sep_step; subst blk
  sep_step; subst pB0
  -- Box encoded maps & dRef & pSphMeta & pSphT0..pSphLb & pHp during the 4 bandCopy calls
  have heq_pE : pSkelBuf + 640 * u.S + 481 = pSkelBuf + lcRunSkelPieceOff u.S 0 ∧
      pSkelBuf + 640 * u.S + 481 + 4 * u.S + 1 = pSkelBuf + lcRunSkelPieceOff u.S 1 ∧
      pSkelBuf + 640 * u.S + 481 + 4 * u.S + 1 + 4 * u.S + 1 = pSkelBuf + lcRunSkelPieceOff u.S 2 ∧
      pSkelBuf + 640 * u.S + 481 + 4 * u.S + 1 + 4 * u.S + 1 + 4 * u.S + 1 = pSkelBuf + lcRunSkelPieceOff u.S 3 := by
    unfold lcRunSkelPieceOff; wr_omega
  sep_apply (lcSepBox_eq (
    Assn.list pRefDesc u.dRef *
    Assn.list (pWork + 181 * u.S + 87 + 20 * u.S + 33) [u.g0, u.g1, u.g2, u.g3] *
    Assn.list (pSkelBuf + lcRunSkelB4Off u.S) u.B4.encode *
    Assn.list (pSkelBuf + lcRunSkelPieceOff u.S 0) u.M0.encode *
    Assn.list (pSkelBuf + lcRunSkelPieceOff u.S 1) u.M1.encode *
    Assn.list (pSkelBuf + lcRunSkelPieceOff u.S 2) u.M2.encode *
    Assn.list (pSkelBuf + lcRunSkelPieceOff u.S 3) u.M3.encode *
    Assn.free (pPasteBuf + 8) 1 * Assn.free (pPasteBuf + 9) 3 *
    Assn.free (pPasteBuf + lcRunPasteSphTabOff u.S 0) (84 * u.S + 48) *
    Assn.free (pPasteBuf + lcRunPasteSphTabOff u.S 1) (84 * u.S + 48) *
    Assn.free (pPasteBuf + lcRunPasteSphTabOff u.S 2) (84 * u.S + 48) *
    Assn.free (pPasteBuf + lcRunPasteSphTabOff u.S 3) (84 * u.S + 48) *
    Assn.free (pPasteBuf + 340 * u.S + 210) (2352 * u.S + 1356))).symm
  -- Calls 1–4: 4 × bandCopy
  sep_apply (show Assn.list (pWork + 33 * u.S + 15 + 32 * u.S + 12) u.otn0 =
      Assn.list (pWork + 33 * u.S + 15 + 32 * u.S + 12) (u.otn0 ++ []) by simp)
  sep_step from (u.otn0, ([] : List ℕ), u.FA)
  sep_apply (show Assn.list (pWork + 33 * u.S + 15 + 32 * u.S + 12) (u.otn0 ++ []) =
      Assn.list (pWork + 33 * u.S + 15 + 32 * u.S + 12) u.otn0 by simp)
  sep_apply (show Assn.list (pPasteBuf + 12 + 6) (u.otn0 ++ List.replicate (u.FA - u.otn0.length) 0) =
      Assn.list (pPasteBuf + 18) u.otn0 by rw [hO0L, Nat.sub_self]; simp)
  sep_apply (show Assn.list (pWork + 33 * u.S + 15 + (37 * u.S + 18) + 32 * u.S + 12) u.otn1 =
      Assn.list (pWork + 33 * u.S + 15 + (37 * u.S + 18) + 32 * u.S + 12) (u.otn1 ++ []) by simp)
  sep_step from (u.otn1, ([] : List ℕ), u.FR)
  sep_apply (show Assn.list (pWork + 33 * u.S + 15 + (37 * u.S + 18) + 32 * u.S + 12) (u.otn1 ++ []) =
      Assn.list (pWork + 33 * u.S + 15 + (37 * u.S + 18) + 32 * u.S + 12) u.otn1 by simp)
  sep_apply (show Assn.list (pPasteBuf + 12 + 6 + u.FA) (u.otn1 ++ List.replicate (u.FR - u.otn1.length) 0) =
      Assn.list (pPasteBuf + 18 + u.FA) u.otn1 by rw [hO1L, Nat.sub_self]; simp)
  sep_apply (show Assn.list (pWork + 33 * u.S + 15 + 2 * (37 * u.S + 18) + 32 * u.S + 12) u.otn2 =
      Assn.list (pWork + 33 * u.S + 15 + 2 * (37 * u.S + 18) + 32 * u.S + 12) (u.otn2 ++ []) by simp)
  sep_step from (u.otn2, ([] : List ℕ), u.FA)
  sep_apply (show Assn.list (pWork + 33 * u.S + 15 + 2 * (37 * u.S + 18) + 32 * u.S + 12) (u.otn2 ++ []) =
      Assn.list (pWork + 33 * u.S + 15 + 2 * (37 * u.S + 18) + 32 * u.S + 12) u.otn2 by simp)
  sep_apply (show Assn.list (pPasteBuf + 12 + 6 + u.FA + u.FR) (u.otn2 ++ List.replicate (u.FA - u.otn2.length) 0) =
      Assn.list (pPasteBuf + 18 + u.FA + u.FR) u.otn2 by rw [hO2L, Nat.sub_self]; simp)
  sep_apply (show Assn.list (pWork + 33 * u.S + 15 + 3 * (37 * u.S + 18) + 32 * u.S + 12) u.otn3 =
      Assn.list (pWork + 33 * u.S + 15 + 3 * (37 * u.S + 18) + 32 * u.S + 12) (u.otn3 ++ []) by simp)
  sep_step from (u.otn3, ([] : List ℕ), u.FR)
  sep_apply (show Assn.list (pWork + 33 * u.S + 15 + 3 * (37 * u.S + 18) + 32 * u.S + 12) (u.otn3 ++ []) =
      Assn.list (pWork + 33 * u.S + 15 + 3 * (37 * u.S + 18) + 32 * u.S + 12) u.otn3 by simp)
  sep_apply (show Assn.list (pPasteBuf + 12 + 6 + 2 * u.FA + u.FR) (u.otn3 ++ List.replicate (u.FR - u.otn3.length) 0) =
      Assn.list (pPasteBuf + 18 + 2 * u.FA + u.FR) u.otn3 by rw [hO3L, Nat.sub_self]; simp)
  -- Unbox and merge pTrack + pack lhRunPieceMapsAssn for Call 5 (`lhRunPasteRing`)
  sep_apply lcSepBox_eq (
    Assn.list pRefDesc u.dRef *
    Assn.list (pWork + 181 * u.S + 87 + 20 * u.S + 33) [u.g0, u.g1, u.g2, u.g3] *
    Assn.list (pSkelBuf + lcRunSkelB4Off u.S) u.B4.encode *
    Assn.list (pSkelBuf + lcRunSkelPieceOff u.S 0) u.M0.encode *
    Assn.list (pSkelBuf + lcRunSkelPieceOff u.S 1) u.M1.encode *
    Assn.list (pSkelBuf + lcRunSkelPieceOff u.S 2) u.M2.encode *
    Assn.list (pSkelBuf + lcRunSkelPieceOff u.S 3) u.M3.encode *
    Assn.free (pPasteBuf + 8) 1 * Assn.free (pPasteBuf + 9) 3 *
    Assn.free (pPasteBuf + lcRunPasteSphTabOff u.S 0) (84 * u.S + 48) *
    Assn.free (pPasteBuf + lcRunPasteSphTabOff u.S 1) (84 * u.S + 48) *
    Assn.free (pPasteBuf + lcRunPasteSphTabOff u.S 2) (84 * u.S + 48) *
    Assn.free (pPasteBuf + lcRunPasteSphTabOff u.S 3) (84 * u.S + 48) *
    Assn.free (pPasteBuf + 340 * u.S + 210) (2352 * u.S + 1356))
  -- Box otn0..otn3 + dRef + pSphMeta + pSphT0..pSphLb during Call 5
  sep_apply (lcSepBox_eq (
    Assn.list pRefDesc u.dRef *
    Assn.list (pWork + 33 * u.S + 15 + 32 * u.S + 12) u.otn0 *
    Assn.list (pWork + 33 * u.S + 15 + (37 * u.S + 18) + 32 * u.S + 12) u.otn1 *
    Assn.list (pWork + 33 * u.S + 15 + 2 * (37 * u.S + 18) + 32 * u.S + 12) u.otn2 *
    Assn.list (pWork + 33 * u.S + 15 + 3 * (37 * u.S + 18) + 32 * u.S + 12) u.otn3 *
    Assn.free (pPasteBuf + 9) 3 *
    Assn.free (pPasteBuf + lcRunPasteSphTabOff u.S 0) (84 * u.S + 48) *
    Assn.free (pPasteBuf + lcRunPasteSphTabOff u.S 1) (84 * u.S + 48) *
    Assn.free (pPasteBuf + lcRunPasteSphTabOff u.S 2) (84 * u.S + 48) *
    Assn.free (pPasteBuf + lcRunPasteSphTabOff u.S 3) (84 * u.S + 48))).symm
  -- Join pTrack pieces and piece maps
  let slots : List (List ℕ) := [u.otn0, u.otn1, u.otn2, u.otn3]
  let pPtrs : List ℕ :=
    [pSkelBuf + lcRunSkelPieceOff u.S 0, pSkelBuf + lcRunSkelPieceOff u.S 1,
     pSkelBuf + lcRunSkelPieceOff u.S 2, pSkelBuf + lcRunSkelPieceOff u.S 3]
  let remHp : ℕ := (2352 * u.S + 1356) - lhRunPasteRingSpace u.B4 u.pcs
  have hTotF : lhRunPasteTotF u.B4 u.pcs ≤ 84 * u.S + 48 := by
    simp only [lhRunPasteTotF, LcRunSpherePasteInput.pcs, List.map_cons, List.map_nil,
      List.sum_cons, List.sum_nil]; wr_omega
  have hSpLe : lhRunPasteRingSpace u.B4 u.pcs ≤ 2352 * u.S + 1356 := by
    have hL4 : u.pcs.length = 4 := rfl
    simp only [lhRunPasteRingSpace, hL4]
    wr_omega
  have hTrkLen : lhRunPasteTrackLen u.pcs [0, 16] slots = 6 + 2 * u.FA + 2 * u.FR := by
    simp only [lhRunPasteTrackLen, LcRunSpherePasteInput.pcs, slots, List.length_cons,
      List.length_nil, List.flatten_cons, List.flatten_nil, List.length_append, hO0L, hO1L, hO2L, hO3L]
    wr_omega
  sep_apply (show Assn.list (pPasteBuf + 12) [2, 6, 10, 14, 0, 16] *
      Assn.list (pPasteBuf + 18) u.otn0 * Assn.list (pPasteBuf + 18 + u.FA) u.otn1 *
      Assn.list (pPasteBuf + 18 + u.FA + u.FR) u.otn2 *
      Assn.list (pPasteBuf + 18 + 2 * u.FA + u.FR) u.otn3 =
      Assn.list (pPasteBuf + 12) ((u.pcs.map fun pc => pc.1) ++ [0, 16] ++ slots.flatten) by
    have h := track_buf_split (pPasteBuf + 12) u.FA u.FR [2, 6, 10, 14, 0, 16]
      u.otn0 u.otn1 u.otn2 u.otn3 rfl hO0L hO1L hO2L
    simp only [show pPasteBuf + 12 + 6 = pPasteBuf + 18 by wr_omega] at h
    rw [← h]; congr 1
    simp [LcRunSpherePasteInput.pcs, slots, List.append_assoc])
  sep_apply (show Assn.list (pSkelBuf + lcRunSkelPieceOff u.S 0) u.M0.encode *
      Assn.list (pSkelBuf + lcRunSkelPieceOff u.S 1) u.M1.encode *
      Assn.list (pSkelBuf + lcRunSkelPieceOff u.S 2) u.M2.encode *
      Assn.list (pSkelBuf + lcRunSkelPieceOff u.S 3) u.M3.encode =
      lhRunPieceMapsAssn pPtrs u.pcs by
    simp only [lhRunPieceMapsAssn, pPtrs, LcRunSpherePasteInput.pcs,
      show Assn.emp = 1 from rfl, mul_one, mul_assoc])
  sep_apply (show Assn.free (pPasteBuf + 340 * u.S + 210) (2352 * u.S + 1356) =
      Assn.free (pPasteBuf + 340 * u.S + 210) (lhRunPasteRingSpace u.B4 u.pcs + remHp) by
    dsimp only [remHp]; rw [Nat.add_sub_cancel' hSpLe])
  sep_apply (show Assn.list (pSkelBuf + lcRunSkelB4Off u.S) u.B4.encode =
      Assn.list (pSkelBuf + 320 * u.S + 288) u.B4.encode by
    unfold lcRunSkelB4Off; rw [Nat.add_assoc])
  sep_step; subst pGlue
  sep_step; subst pHp
  -- Call 5: lhRunPasteRing
  have hSlotMem : ∀ i (hi : i < u.pcs.length), ∀ z ∈ slots.getD i [], z ≤ (u.pcs[i]'hi).2.1.F := by
    intro i hi z hz; have hi4 : i < 4 := hi
    interval_cases i <;> [exact hO0Le z hz; exact hO1Le z hz; exact hO2Le z hz; exact hO3Le z hz]
  have hPtrBd : ∀ i (hi : i < u.pcs.length), pPtrs.getD i 0 + 1 + 4 * (u.pcs[i]'hi).2.1.F < 2 ^ w := by
    intro i hi; have hi4 : i < 4 := hi
    interval_cases i <;>
      (simp only [pPtrs, LcRunSpherePasteInput.pcs, lcRunSkelPieceOff,
        List.getD_cons_zero, List.getD_cons_succ, List.getElem_cons_zero, List.getElem_cons_succ];
       wr_omega)
  have hPcQ : ∀ pc ∈ u.pcs, pc.1 ≤ u.B4.F := by
    intro pc hpc; simp only [LcRunSpherePasteInput.pcs, List.mem_cons, List.not_mem_nil, or_false] at hpc
    rcases hpc with rfl | rfl | rfl | rfl <;> wr_omega
  have hExQ : ∀ z ∈ ([0, 16] : List ℕ), z ≤ u.B4.F := by
    intro z hz; simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with rfl | rfl <;> wr_omega
  have hPcsL : u.pcs.length = 4 := rfl
  have hPRCost : lhRunPasteRingCost ⟨u.B4, u.pcs, [0, 16], slots, pPtrs, remHp⟩ ≤
      237120 * u.S + 141880 := by
    simp only [lhRunPasteRingCost, hPcsL]
    wr_omega
  sep_apply (show Assn.list pPasteBuf
      (((((List.replicate 4 0).set 0 (pSkelBuf + 640 * u.S + 481)).set 1
          (pSkelBuf + 640 * u.S + 481 + 4 * u.S + 1)).set 2
          (pSkelBuf + 640 * u.S + 481 + 4 * u.S + 1 + 4 * u.S + 1)).set 3
          (pSkelBuf + 640 * u.S + 481 + 4 * u.S + 1 + 4 * u.S + 1 + 4 * u.S + 1)) =
      Assn.list pPasteBuf pPtrs by
    congr 1; dsimp only [pPtrs]
    rw [heq_pE.2.2.2, heq_pE.2.2.1, heq_pE.2.1, heq_pE.1]; rfl)
  sep_apply (show Assn.list (pWork + 181 * u.S + 87 + 20 * u.S + 33) [u.g0, u.g1, u.g2, u.g3] =
      Assn.list (pWork + 181 * u.S + 87 + 20 * u.S + 33) (u.pcs.map fun pc => pc.2.2) by
    simp [LcRunSpherePasteInput.pcs])
  sep_apply (show Assn.list (pPasteBuf + 4)
      (((((List.replicate 4 0).set 0 u.FA).set 1 u.FR).set 2 u.FA).set 3 u.FR) =
      Assn.list (pPasteBuf + 4) (slots.map List.length) by
    simp [slots, hO0L, hO1L, hO2L, hO3L])
  sep_step from (⟨u.B4, u.pcs, [0, 16], slots, pPtrs, remHp⟩ : LhRunPasteRingInput)
  sep_apply (show Assn.list (pSkelBuf + 320 * u.S + 288) u.B4.encode =
      Assn.list (pSkelBuf + lcRunSkelB4Off u.S) u.B4.encode by
    unfold lcRunSkelB4Off; rw [Nat.add_assoc])
  -- Unpack lhRunPieceMapsAssn, unbox, and run Call 6 (`lcUnpackMap`)
  sep_apply (show lhRunPieceMapsAssn pPtrs u.pcs =
      Assn.list (pSkelBuf + lcRunSkelPieceOff u.S 0) u.M0.encode *
      Assn.list (pSkelBuf + lcRunSkelPieceOff u.S 1) u.M1.encode *
      Assn.list (pSkelBuf + lcRunSkelPieceOff u.S 2) u.M2.encode *
      Assn.list (pSkelBuf + lcRunSkelPieceOff u.S 3) u.M3.encode by
    simp only [lhRunPieceMapsAssn, pPtrs, LcRunSpherePasteInput.pcs,
      show Assn.emp = 1 from rfl, mul_one, mul_assoc])
  sep_apply lcSepBox_eq (
    Assn.list pRefDesc u.dRef *
    Assn.list (pWork + 33 * u.S + 15 + 32 * u.S + 12) u.otn0 *
    Assn.list (pWork + 33 * u.S + 15 + (37 * u.S + 18) + 32 * u.S + 12) u.otn1 *
    Assn.list (pWork + 33 * u.S + 15 + 2 * (37 * u.S + 18) + 32 * u.S + 12) u.otn2 *
    Assn.list (pWork + 33 * u.S + 15 + 3 * (37 * u.S + 18) + 32 * u.S + 12) u.otn3 *
    Assn.free (pPasteBuf + 9) 3 *
    Assn.free (pPasteBuf + lcRunPasteSphTabOff u.S 0) (84 * u.S + 48) *
    Assn.free (pPasteBuf + lcRunPasteSphTabOff u.S 1) (84 * u.S + 48) *
    Assn.free (pPasteBuf + lcRunPasteSphTabOff u.S 2) (84 * u.S + 48) *
    Assn.free (pPasteBuf + lcRunPasteSphTabOff u.S 3) (84 * u.S + 48))
  -- Split `lhRunPasteTrackBuf` into `[liftB 2, liftB 6, liftB 10, liftB 14, liftB 0, liftB 16]` + `mp0..mp3`
  wr_set res := letterPasteRingDet u.B4 u.pcs
  sep_apply (show Assn.list (pPasteBuf + 12)
      (lhRunPasteTrackBuf u.B4 u.pcs [0, 16] slots u.pcs.length) =
      Assn.list (pPasteBuf + 12) [res.2.1 2, res.2.1 6, res.2.1 10, res.2.1 14, res.2.1 0, res.2.1 16] *
      Assn.list (pPasteBuf + lcRunPasteMpOff) (u.otn0.map (res.2.2.getD 0 id)) *
      Assn.list (pPasteBuf + lcRunPasteMpOff + u.FA) (u.otn1.map (res.2.2.getD 1 id)) *
      Assn.list (pPasteBuf + lcRunPasteMpOff + u.FA + u.FR) (u.otn2.map (res.2.2.getD 2 id)) *
      Assn.list (pPasteBuf + lcRunPasteMpOff + 2 * u.FA + u.FR) (u.otn3.map (res.2.2.getD 3 id)) by
    have h := track_buf_split (pPasteBuf + 12) u.FA u.FR
      [res.2.1 2, res.2.1 6, res.2.1 10, res.2.1 14, res.2.1 0, res.2.1 16]
      (u.otn0.map (res.2.2.getD 0 id)) (u.otn1.map (res.2.2.getD 1 id))
      (u.otn2.map (res.2.2.getD 2 id)) (u.otn3.map (res.2.2.getD 3 id))
      rfl (by simp [hO0L]) (by simp [hO1L]) (by simp [hO2L])
    simp only [show pPasteBuf + 12 + 6 = pPasteBuf + lcRunPasteMpOff by unfold lcRunPasteMpOff; wr_omega] at h
    rw [← h]; congr 1
    exact lhRunPasteTrackBuf_eq4 u)
  -- Shrink the 4 sphere output tables to `res.1.F`
  sep_apply free_shrink (q := pPasteBuf + lcRunPasteSphTabOff u.S 0) (n := res.1.F) (cap := 84 * u.S + 48) hSphF
  sep_apply free_shrink (q := pPasteBuf + lcRunPasteSphTabOff u.S 1) (n := res.1.F) (cap := 84 * u.S + 48) hSphF
  sep_apply free_shrink (q := pPasteBuf + lcRunPasteSphTabOff u.S 2) (n := res.1.F) (cap := 84 * u.S + 48) hSphF
  sep_apply free_shrink (q := pPasteBuf + lcRunPasteSphTabOff u.S 3) (n := res.1.F) (cap := 84 * u.S + 48) hSphF
  -- Read pFinal, compute pT0..pLb, call lcUnpackMap
  sep_step; simp only [List.getElem_singleton] at hpFinal_1; subst pFinal_1
  sep_step; subst tabCap
  sep_step; subst pT0
  sep_step
  sep_step
  sep_step
  have hpSphTab : pPasteBuf + 4 * u.S + 18 = pPasteBuf + lcRunPasteSphTabOff u.S 0 ∧
      pPasteBuf + 4 * u.S + 18 + (84 * u.S + 48) = pPasteBuf + lcRunPasteSphTabOff u.S 1 ∧
      pPasteBuf + 4 * u.S + 18 + (84 * u.S + 48) + (84 * u.S + 48) = pPasteBuf + lcRunPasteSphTabOff u.S 2 ∧
      pPasteBuf + 4 * u.S + 18 + (84 * u.S + 48) + (84 * u.S + 48) + (84 * u.S + 48) =
        pPasteBuf + lcRunPasteSphTabOff u.S 3 := by
    unfold lcRunPasteSphTabOff; wr_omega
  sep_step from (res.1, res.1.F)
  -- Convert `tab res.1.F` back to `mapT*Table` / `nodeMapLabEnc`
  sep_apply tab_eq_mapT0 (pPasteBuf + lcRunPasteSphTabOff u.S 0) res.1.toMap
  sep_apply tab_eq_mapT1 (pPasteBuf + lcRunPasteSphTabOff u.S 1) res.1.toMap
  sep_apply tab_eq_mapT2 (pPasteBuf + lcRunPasteSphTabOff u.S 2) res.1.toMap
  sep_apply tab_eq_lab (pPasteBuf + lcRunPasteSphTabOff u.S 3) res.1
  -- Read fOpen, fOut, write pSphMeta[0..2]
  sep_step; simp only [List.getElem_cons_succ, List.getElem_cons_zero] at hfOpen; subst fOpen
  sep_step; simp only [List.getElem_cons_succ, List.getElem_cons_zero] at hfOut; subst fOut
  sep_step; sep_step; sep_step
  -- Pack RO/Out, drop junk and scratch via `se_weaken_list`, and return `Fsph`
  sep_apply (show Assn.list (pWork + 181 * u.S + 87 + 20 * u.S + 33) (u.pcs.map fun pc => pc.2.2) =
      Assn.list (pWork + 181 * u.S + 87 + 20 * u.S + 33) [u.g0, u.g1, u.g2, u.g3] by
    simp [LcRunSpherePasteInput.pcs])
  sep_apply (paste_ro_unfold u pWork pSkelBuf pRefDesc).symm
  sep_apply (show Assn.list (pPasteBuf + 9) [res.1.F, res.2.1 0, res.2.1 16] *
      Assn.list (pPasteBuf + lcRunPasteMpOff) (u.otn0.map (res.2.2.getD 0 id)) *
      Assn.list (pPasteBuf + lcRunPasteMpOff + u.FA) (u.otn1.map (res.2.2.getD 1 id)) *
      Assn.list (pPasteBuf + lcRunPasteMpOff + u.FA + u.FR) (u.otn2.map (res.2.2.getD 2 id)) *
      Assn.list (pPasteBuf + lcRunPasteMpOff + 2 * u.FA + u.FR) (u.otn3.map (res.2.2.getD 3 id)) *
      Assn.list (pPasteBuf + lcRunPasteSphTabOff u.S 0) (mapT0Table res.1.toMap) *
      Assn.list (pPasteBuf + lcRunPasteSphTabOff u.S 1) (mapT1Table res.1.toMap) *
      Assn.list (pPasteBuf + lcRunPasteSphTabOff u.S 2) (mapT2Table res.1.toMap) *
      Assn.list (pPasteBuf + lcRunPasteSphTabOff u.S 3) (nodeMapLabEnc res.1) =
      lcRunSpherePasteOut u pPasteBuf by unfold lcRunSpherePasteOut lcRunPasteMetaOff; rfl)
  refine se_weaken_list
    (Hs' := [lcRunSpherePasteRO u pWork pSkelBuf pRefDesc, lcRunSpherePasteOut u pPasteBuf]) ?_ ?_
  · have hDropJunk : Assn.list pFinal res.1.encode * junk ≤ Assn.gc :=
      ‹Assn.list pFinal res.1.encode * junk ≤ Assn.block _ _›.trans
        (Assn.noDebt_iSup fun _ => (Assn.noDebt_pure _).mul (Assn.noDebt_list _ _))
    simp only [List.prod_cons, List.prod_nil, mul_one]
    have hRest : (Assn.list pPasteBuf pPtrs *
        Assn.list (pPasteBuf + 4) (slots.map List.length) *
        Assn.list (pPasteBuf + 12) [res.2.1 2, res.2.1 6, res.2.1 10, res.2.1 14, res.2.1 0, res.2.1 16] *
        Assn.free r (pPasteBuf + 340 * u.S + 210 + lhRunPasteRingSpace u.B4 u.pcs + remHp - r) *
        Assn.list (pPasteBuf + 8) [pFinal]) ≤ Assn.gc := Affine.noDebt
    calc _ = (lcRunSpherePasteRO u pWork pSkelBuf pRefDesc * lcRunSpherePasteOut u pPasteBuf) *
            ((Assn.list pFinal res.1.encode * junk) *
             (Assn.list pPasteBuf pPtrs *
              Assn.list (pPasteBuf + 4) (slots.map List.length) *
              Assn.list (pPasteBuf + 12) [res.2.1 2, res.2.1 6, res.2.1 10, res.2.1 14, res.2.1 0, res.2.1 16] *
              Assn.free r (pPasteBuf + 340 * u.S + 210 + lhRunPasteRingSpace u.B4 u.pcs + remHp - r) *
              Assn.list (pPasteBuf + 8) [pFinal])) := by ac_rfl
      _ ≤ (lcRunSpherePasteRO u pWork pSkelBuf pRefDesc * lcRunSpherePasteOut u pPasteBuf) *
            (Assn.gc * Assn.gc) :=
          Assn.mul_le_mul_of_le le_rfl (Assn.mul_le_mul_of_le hDropJunk hRest)
      _ = (lcRunSpherePasteRO u pWork pSkelBuf pRefDesc * lcRunSpherePasteOut u pPasteBuf) * Assn.gc := by
          rw [Assn.gc_mul_gc]
  dsimp only [lcUnpackMapCost]
  sep_step

end MinorDecomp
