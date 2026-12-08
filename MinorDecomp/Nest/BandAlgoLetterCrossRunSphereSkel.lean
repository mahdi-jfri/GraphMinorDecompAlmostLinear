/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MinorDecomp.Nest.BandAlgoLetterCrossRunSphereHelpers
public import MinorDecomp.Nest.BandAlgoLetterCrossRunSphereChordsDescA
public import MinorDecomp.Nest.BandAlgoPasteTwo
import MinorDecomp.Nest.BandAlgoLetterCrossRunCropMath
import WordRAM.Sep.Tactic
import WordRAM.Syntax
import MinorDecomp.Wram.FastArithHook

/-!
# Stage (d) Cycle-4 Skeleton and Piece Map Encoding (`BandAlgoLetterCrossRunSphereSkel`)

Implements and verifies `lcRunSphereSkel` (Stage (d), Call 19a): emits the 4-gon prism skeleton
`B4.encode` via `lcRunWriteRing4Base` and `bandBuildSkelMain`, and serializes the four chord
piece maps `W1.piece, S1.piece, W2.piece, S2.piece` into `NodeMap.encode` via four calls to
`bandEmitEncodedMap` (6 calls total, `O(S)` time and `656 * S + 485` words of workspace).
-/

namespace MinorDecomp

open WordRAM WordRAM.Sep WordRAM.Std MinorDecomp.Nest MinorDecomp.Wall MinorDecomp.Wram

/-! ## 1. Workspace Layout, Program, and Specification -/

@[expose] public section

/-- Workspace size of `lcRunSphereSkel`:
- `0 .. 96`: `letterRing4BaseT1` (48) and `letterRing4BaseVCls` (48);
- `96 .. 288 + 320 * S`: four skeleton tables `(t0, t1, t2, lb)`, each `48 + 80 * S`;
- `288 + 320 * S .. 481 + 640 * S`: encoded skeleton `B4.encode` (capacity `193 + 320 * S`);
- `481 + 640 * S .. 485 + 656 * S`: four encoded pieces `P0..P3`, each capacity `4 * S + 1`. -/
def lcRunSphereSkelSpace (S : ℕ) : ℕ := 656 * S + 485

/-- Offset of encoded `B4` inside `pSkelBuf`. -/
def lcRunSkelB4Off (S : ℕ) : ℕ := 320 * S + 288

/-- Offset of encoded chord piece `k ∈ {0, 1, 2, 3}` inside `pSkelBuf`. -/
def lcRunSkelPieceOff (S k : ℕ) : ℕ := 640 * S + 481 + k * (4 * S + 1)

/-- Build `B4.encode` and the four encoded chord piece maps `W1, S1, W2, S2` inside `pSkelBuf`
(6 calls: `writeRing4`, `buildSkel`, `4 × emitMap`). -/
wram_def lcRunSphereSkel (writeRing4 buildSkel emitMap : ℕ) (pWork, S, pSkelBuf) {
  pBaseT1 := pSkelBuf
  pBaseVCls := pSkelBuf + 48
  r := writeRing4(pBaseT1, pBaseVCls)
  pCorners := pWork + 181 * S + 87 + 12
  pOffs := pWork + 181 * S + 87 + 20
  pFlat := pWork + 181 * S + 87 + 33
  pSkT0 := pSkelBuf + 96
  pSkT1 := pSkelBuf + 144 + 80 * S
  pSkT2 := pSkelBuf + 192 + 160 * S
  pSkLb := pSkelBuf + 240 + 240 * S
  pB4 := pSkelBuf + 288 + 320 * S
  r := buildSkel(12, pBaseT1, pBaseVCls, pCorners, pOffs, pFlat, pSkT0, pSkT1, pSkT2, pSkLb, pB4)
  blk := 37 * S + 18
  pB0 := pWork + 33 * S + 15
  F0 := mem[pB0 + 37 * S + 12 + 2]
  pE0 := pSkelBuf + 481 + 640 * S
  r := emitMap(pB0 + 33 * S + 12, pB0 + 34 * S + 12, pB0 + 35 * S + 12, pB0 + 36 * S + 12, F0, pE0)
  pB1 := pB0 + blk
  F1 := mem[pB1 + 37 * S + 12 + 2]
  pE1 := pSkelBuf + 482 + 644 * S
  r := emitMap(pB1 + 33 * S + 12, pB1 + 34 * S + 12, pB1 + 35 * S + 12, pB1 + 36 * S + 12, F1, pE1)
  pB2 := pB1 + blk
  F2 := mem[pB2 + 37 * S + 12 + 2]
  pE2 := pSkelBuf + 483 + 648 * S
  r := emitMap(pB2 + 33 * S + 12, pB2 + 34 * S + 12, pB2 + 35 * S + 12, pB2 + 36 * S + 12, F2, pE2)
  pB3 := pB2 + blk
  F3 := mem[pB3 + 37 * S + 12 + 2]
  pE3 := pSkelBuf + 484 + 652 * S
  r := emitMap(pB3 + 33 * S + 12, pB3 + 34 * S + 12, pB3 + 35 * S + 12, pB3 + 36 * S + 12, F3, pE3)
  return 0
}

/-- Input of `lcRunSphereSkel`. -/
structure LcRunSphereSkelInput where
  corners : List ℕ
  edges : List (List ℕ)
  M0 : NodeMap
  M1 : NodeMap
  M2 : NodeMap
  M3 : NodeMap
  meta0 : List ℕ
  meta1 : List ℕ
  meta2 : List ℕ
  meta3 : List ℕ
  S : ℕ

/-- Explicit linear cost of `lcRunSphereSkel`: `O(S + 1)`. -/
def lcRunSphereSkelCost (S : ℕ) : ℕ := 22000 * S + 17000

/-- Read-only piece-table and cycle-output tables read by `lcRunSphereSkel`. -/
def lcRunSphereSkelRO (u : LcRunSphereSkelInput) (pWork : ℕ) : Assn :=
  let blk := lcRunChordPieceBlockSpace u.S
  let b0 := lcRunChordPieceBufPtrs (pWork + 33 * u.S + 15) u.S
  let b1 := lcRunChordPieceBufPtrs (pWork + 33 * u.S + 15 + blk) u.S
  let b2 := lcRunChordPieceBufPtrs (pWork + 33 * u.S + 15 + 2 * blk) u.S
  let b3 := lcRunChordPieceBufPtrs (pWork + 33 * u.S + 15 + 3 * blk) u.S
  Assn.list (pWork + 181 * u.S + 87 + 12) u.corners *
  Assn.list (pWork + 181 * u.S + 87 + 20) (csrListOffs u.edges) *
  Assn.list (pWork + 181 * u.S + 87 + 33) u.edges.flatten *
  Assn.list b0.pNT0 (mapT0Table u.M0.toMap) * Assn.list b0.pNT1 (mapT1Table u.M0.toMap) *
  Assn.list b0.pNT2 (mapT2Table u.M0.toMap) * Assn.list b0.pNLab (nodeMapLabEnc u.M0) *
  Assn.list b0.pMeta u.meta0 *
  Assn.list b1.pNT0 (mapT0Table u.M1.toMap) * Assn.list b1.pNT1 (mapT1Table u.M1.toMap) *
  Assn.list b1.pNT2 (mapT2Table u.M1.toMap) * Assn.list b1.pNLab (nodeMapLabEnc u.M1) *
  Assn.list b1.pMeta u.meta1 *
  Assn.list b2.pNT0 (mapT0Table u.M2.toMap) * Assn.list b2.pNT1 (mapT1Table u.M2.toMap) *
  Assn.list b2.pNT2 (mapT2Table u.M2.toMap) * Assn.list b2.pNLab (nodeMapLabEnc u.M2) *
  Assn.list b2.pMeta u.meta2 *
  Assn.list b3.pNT0 (mapT0Table u.M3.toMap) * Assn.list b3.pNT1 (mapT1Table u.M3.toMap) *
  Assn.list b3.pNT2 (mapT2Table u.M3.toMap) * Assn.list b3.pNLab (nodeMapLabEnc u.M3) *
  Assn.list b3.pMeta u.meta3

/-- The 4-gon prism skeleton `mkBandSkelDet` on `(corners, edges)` for `edges.length = 12`. -/
def lcRunRing4B4 (corners : List ℕ) (edges : List (List ℕ)) (hEL : edges.length = 12) : NodeMap :=
  mkBandSkelDet letterRing4BaseMap letterRing4BaseVCls corners edges (by
    show 4 * edges.length ≤ 48; wr_omega)

/-- Output encoded maps produced inside `pSkelBuf` by `lcRunSphereSkel`. -/
def lcRunSphereSkelOut (u : LcRunSphereSkelInput) (pSkelBuf : ℕ) (hEL : u.edges.length = 12) :
    Assn :=
  Assn.list (pSkelBuf + lcRunSkelB4Off u.S) (lcRunRing4B4 u.corners u.edges hEL).encode *
  Assn.list (pSkelBuf + lcRunSkelPieceOff u.S 0) u.M0.encode *
  Assn.list (pSkelBuf + lcRunSkelPieceOff u.S 1) u.M1.encode *
  Assn.list (pSkelBuf + lcRunSkelPieceOff u.S 2) u.M2.encode *
  Assn.list (pSkelBuf + lcRunSkelPieceOff u.S 3) u.M3.encode

/-- Specification of `lcRunSphereSkel`. -/
def lcRunSphereSkelSpec (w : ℕ) : Spec LcRunSphereSkelInput where
  pre := fun u args =>
    ⨆ (pWork : ℕ) (pSkelBuf : ℕ),
      ⌜args = [pWork, u.S, pSkelBuf] ∧
        u.corners.length = 8 ∧ u.edges.length = 12 ∧ u.edges.flatten.length ≤ 20 * u.S ∧
        (∀ c ∈ u.corners, c + 1 < 2 ^ w) ∧
        (∀ v ∈ u.edges.flatten, v + 1 < 2 ^ w) ∧
        u.M0.F ≤ u.S ∧ u.M1.F ≤ u.S ∧ u.M2.F ≤ u.S ∧ u.M3.F ≤ u.S ∧
        u.meta0.length = 6 ∧ u.meta1.length = 6 ∧ u.meta2.length = 6 ∧ u.meta3.length = 6 ∧
        u.meta0[2]! = u.M0.F ∧ u.meta1[2]! = u.M1.F ∧
        u.meta2[2]! = u.M2.F ∧ u.meta3[2]! = u.M3.F ∧
        pWork + lcRunChordsWorkSpace u.S < 2 ^ w ∧
        pSkelBuf + lcRunSphereSkelSpace u.S < 2 ^ w ∧
        80 * u.S + 656 < 2 ^ w⌝ *
      lcRunSphereSkelRO u pWork *
      Assn.free pSkelBuf (lcRunSphereSkelSpace u.S)
  post := fun u args ret =>
    ⨆ (pWork : ℕ) (pSkelBuf : ℕ),
      ⌜args = [pWork, u.S, pSkelBuf] ∧ ret = 0⌝ *
      lcRunSphereSkelRO u pWork *
      (if hEL : u.edges.length = 12 then lcRunSphereSkelOut u pSkelBuf hEL else ⊥)

end

/-! ## 2. CSR Helper Lemmas & Proof of `lcRunSphereSkel_meets` -/

private lemma free_peel (q a b : ℕ) :
    Assn.free q (a + b) = Assn.free q a * Assn.free (q + a) b := by
  unfold Assn.free; rw [List.replicate_add, Assn.list_append, List.length_replicate]

private lemma free_shrink {q n cap : ℕ} (h : n ≤ cap) :
    Assn.free q cap ≤ Assn.free q n * Assn.gc := by
  rw [show cap = n + (cap - n) by wr_omega, free_peel]
  exact Assn.mul_le_mul_gc (Assn.noDebt_free _ _)

private lemma tab_eq_mapT0 (p : ℕ) (M : Map) :
    Assn.list p (mapT0Table M) = Assn.list p (tab M.F M.t0N) := by
  have h := lcRun_tab_t0_merge p M (cap := M.F) le_rfl
  simpa [Assn.free, Assn.list] using h

private lemma tab_eq_mapT1 (p : ℕ) (M : Map) :
    Assn.list p (mapT1Table M) = Assn.list p (tab M.F M.t1N) := by
  have h := lcRun_tab_t1_merge p M (cap := M.F) le_rfl
  simpa [Assn.free, Assn.list] using h

private lemma tab_eq_mapT2 (p : ℕ) (M : Map) :
    Assn.list p (mapT2Table M) = Assn.list p (tab M.F M.t2N) := by
  have h := lcRun_tab_t2_merge p M (cap := M.F) le_rfl
  simpa [Assn.free, Assn.list] using h

private lemma tab_eq_lab (p : ℕ) (M : NodeMap) :
    Assn.list p (nodeMapLabEnc M) = Assn.list p (tab M.F M.labN) := by
  have h := lcRun_tab_lab_merge p M (cap := M.F) le_rfl
  simpa [Assn.free, Assn.list] using h

private lemma piece_tabs_to_tab (base S : ℕ) (M : NodeMap) :
    Assn.list (base + 33 * S + 12) (mapT0Table M.toMap) *
      Assn.list (base + 34 * S + 12) (mapT1Table M.toMap) *
      Assn.list (base + 35 * S + 12) (mapT2Table M.toMap) *
      Assn.list (base + 36 * S + 12) (nodeMapLabEnc M) =
      Assn.list (base + 33 * S + 12) (tab M.F M.t0N) *
      Assn.list (base + 34 * S + 12) (tab M.F M.t1N) *
      Assn.list (base + 35 * S + 12) (tab M.F M.t2N) *
      Assn.list (base + 36 * S + 12) (tab M.F M.labN) := by
  rw [tab_eq_mapT0, tab_eq_mapT1, tab_eq_mapT2, tab_eq_lab]

private lemma skel_ro_unfold (u : LcRunSphereSkelInput) (pWork : ℕ) :
    lcRunSphereSkelRO u pWork =
      Assn.list (pWork + 181 * u.S + 87 + 12) u.corners *
      Assn.list (pWork + 181 * u.S + 87 + 20) (csrListOffs u.edges) *
      Assn.list (pWork + 181 * u.S + 87 + 33) u.edges.flatten *
      lcSepBox (
        Assn.list ((pWork + 33 * u.S + 15) + 33 * u.S + 12) (mapT0Table u.M0.toMap) *
        Assn.list ((pWork + 33 * u.S + 15) + 34 * u.S + 12) (mapT1Table u.M0.toMap) *
        Assn.list ((pWork + 33 * u.S + 15) + 35 * u.S + 12) (mapT2Table u.M0.toMap) *
        Assn.list ((pWork + 33 * u.S + 15) + 36 * u.S + 12) (nodeMapLabEnc u.M0) *
        Assn.list ((pWork + 33 * u.S + 15) + 37 * u.S + 12) u.meta0 *
        Assn.list ((pWork + 33 * u.S + 15 + (37 * u.S + 18)) + 33 * u.S + 12) (mapT0Table u.M1.toMap) *
        Assn.list ((pWork + 33 * u.S + 15 + (37 * u.S + 18)) + 34 * u.S + 12) (mapT1Table u.M1.toMap) *
        Assn.list ((pWork + 33 * u.S + 15 + (37 * u.S + 18)) + 35 * u.S + 12) (mapT2Table u.M1.toMap) *
        Assn.list ((pWork + 33 * u.S + 15 + (37 * u.S + 18)) + 36 * u.S + 12) (nodeMapLabEnc u.M1) *
        Assn.list ((pWork + 33 * u.S + 15 + (37 * u.S + 18)) + 37 * u.S + 12) u.meta1 *
        Assn.list ((pWork + 33 * u.S + 15 + (37 * u.S + 18) + (37 * u.S + 18)) + 33 * u.S + 12) (mapT0Table u.M2.toMap) *
        Assn.list ((pWork + 33 * u.S + 15 + (37 * u.S + 18) + (37 * u.S + 18)) + 34 * u.S + 12) (mapT1Table u.M2.toMap) *
        Assn.list ((pWork + 33 * u.S + 15 + (37 * u.S + 18) + (37 * u.S + 18)) + 35 * u.S + 12) (mapT2Table u.M2.toMap) *
        Assn.list ((pWork + 33 * u.S + 15 + (37 * u.S + 18) + (37 * u.S + 18)) + 36 * u.S + 12) (nodeMapLabEnc u.M2) *
        Assn.list ((pWork + 33 * u.S + 15 + (37 * u.S + 18) + (37 * u.S + 18)) + 37 * u.S + 12) u.meta2 *
        Assn.list ((pWork + 33 * u.S + 15 + (37 * u.S + 18) + (37 * u.S + 18) + (37 * u.S + 18)) + 33 * u.S + 12) (mapT0Table u.M3.toMap) *
        Assn.list ((pWork + 33 * u.S + 15 + (37 * u.S + 18) + (37 * u.S + 18) + (37 * u.S + 18)) + 34 * u.S + 12) (mapT1Table u.M3.toMap) *
        Assn.list ((pWork + 33 * u.S + 15 + (37 * u.S + 18) + (37 * u.S + 18) + (37 * u.S + 18)) + 35 * u.S + 12) (mapT2Table u.M3.toMap) *
        Assn.list ((pWork + 33 * u.S + 15 + (37 * u.S + 18) + (37 * u.S + 18) + (37 * u.S + 18)) + 36 * u.S + 12) (nodeMapLabEnc u.M3) *
        Assn.list ((pWork + 33 * u.S + 15 + (37 * u.S + 18) + (37 * u.S + 18) + (37 * u.S + 18)) + 37 * u.S + 12) u.meta3) := by
  rw [lcSepBox_eq]
  unfold lcRunSphereSkelRO
  dsimp only [lcRunChordPieceBlockSpace, lcRunChordPieceBufPtrs]
  simp only [show pWork + 33 * u.S + 15 + 2 * (37 * u.S + 18) =
      pWork + 33 * u.S + 15 + (37 * u.S + 18) + (37 * u.S + 18) by wr_omega,
    show pWork + 33 * u.S + 15 + 3 * (37 * u.S + 18) =
      pWork + 33 * u.S + 15 + (37 * u.S + 18) + (37 * u.S + 18) + (37 * u.S + 18) by wr_omega]
  ac_rfl

private lemma csrListOffs_getD_eq (edges : List (List ℕ)) (k : ℕ) (hk : k ≤ edges.length) :
    (csrListOffs edges).getD k 0 = (edges.take k).flatten.length := by
  have hlt : k < (csrListOffs edges).length := by simp [csrListOffs]; wr_omega
  rw [List.getD_eq_getElem _ _ hlt]
  simp only [csrListOffs, List.getElem_ofFn]

private lemma csrEdgeLists_csrListOffs {E0 : ℕ} (edges : List (List ℕ)) (hL : edges.length = E0) :
    csrEdgeLists E0 (csrListOffs edges) edges.flatten = edges := by
  apply List.ext_getElem
  · simp [csrEdgeLists, hL]
  · intro i hi1 hi2
    simp only [csrEdgeLists, List.getElem_ofFn]
    have hi : i < edges.length := by wr_omega
    rw [csrListOffs_getD_eq edges i (by wr_omega), csrListOffs_getD_eq edges (i + 1) (by wr_omega)]
    have hsplit : edges = edges.take i ++ [edges[i]'hi] ++ edges.drop (i + 1) := by
      have h1 := (List.take_append_drop (i + 1) edges).symm
      rw [List.take_succ_eq_append_getElem hi] at h1; exact h1
    have htake : edges.take (i + 1) = edges.take i ++ [edges[i]'hi] :=
      List.take_succ_eq_append_getElem hi
    have hlen : (edges.take (i + 1)).flatten.length - (edges.take i).flatten.length =
        (edges[i]'hi).length := by
      rw [htake, List.flatten_append, List.length_append, List.flatten_singleton]; wr_omega
    have hfl : edges.flatten = (edges.take i).flatten ++ edges[i]'hi ++ (edges.drop (i + 1)).flatten := by
      conv_lhs => rw [hsplit]
      simp only [List.flatten_append, List.flatten_singleton]
    rw [hlen, hfl, List.append_assoc, List.drop_left, List.take_left]

private lemma letterRing4BaseVCls_lt : ∀ z < 48, letterRing4BaseVCls.getD z 0 < 8 := by
  intro z hz; interval_cases z <;> decide

private lemma peel_skel_buf (pSkelBuf S : ℕ) :
    Assn.free pSkelBuf (lcRunSphereSkelSpace S) =
      Assn.free pSkelBuf 48 * Assn.free (pSkelBuf + 48) 48 *
      Assn.free (pSkelBuf + 96) (80 * S + 48) *
      Assn.free (pSkelBuf + 144 + 80 * S) (80 * S + 48) *
      Assn.free (pSkelBuf + 192 + 160 * S) (80 * S + 48) *
      Assn.free (pSkelBuf + 240 + 240 * S) (80 * S + 48) *
      Assn.free (pSkelBuf + lcRunSkelB4Off S) (320 * S + 193) *
      Assn.free (pSkelBuf + lcRunSkelPieceOff S 0) (4 * S + 1) *
      Assn.free (pSkelBuf + lcRunSkelPieceOff S 1) (4 * S + 1) *
      Assn.free (pSkelBuf + lcRunSkelPieceOff S 2) (4 * S + 1) *
      Assn.free (pSkelBuf + lcRunSkelPieceOff S 3) (4 * S + 1) := by
  have h1 : lcRunSphereSkelSpace S = 48 + (48 + ((80 * S + 48) + ((80 * S + 48) +
      ((80 * S + 48) + ((80 * S + 48) + ((320 * S + 193) +
      ((4 * S + 1) + ((4 * S + 1) + ((4 * S + 1) + (4 * S + 1)))))))))) := by
    unfold lcRunSphereSkelSpace; wr_omega
  rw [h1,
    free_peel pSkelBuf 48,
    free_peel (pSkelBuf + 48) 48,
    show pSkelBuf + 48 + 48 = pSkelBuf + 96 by wr_omega,
    free_peel (pSkelBuf + 96) (80 * S + 48),
    show pSkelBuf + 96 + (80 * S + 48) = pSkelBuf + 144 + 80 * S by wr_omega,
    free_peel (pSkelBuf + 144 + 80 * S) (80 * S + 48),
    show pSkelBuf + 144 + 80 * S + (80 * S + 48) = pSkelBuf + 192 + 160 * S by wr_omega,
    free_peel (pSkelBuf + 192 + 160 * S) (80 * S + 48),
    show pSkelBuf + 192 + 160 * S + (80 * S + 48) = pSkelBuf + 240 + 240 * S by wr_omega,
    free_peel (pSkelBuf + 240 + 240 * S) (80 * S + 48),
    show pSkelBuf + 240 + 240 * S + (80 * S + 48) = pSkelBuf + lcRunSkelB4Off S by
      unfold lcRunSkelB4Off; wr_omega,
    free_peel (pSkelBuf + lcRunSkelB4Off S) (320 * S + 193),
    show pSkelBuf + lcRunSkelB4Off S + (320 * S + 193) = pSkelBuf + lcRunSkelPieceOff S 0 by
      unfold lcRunSkelB4Off lcRunSkelPieceOff; wr_omega,
    free_peel (pSkelBuf + lcRunSkelPieceOff S 0) (4 * S + 1),
    show pSkelBuf + lcRunSkelPieceOff S 0 + (4 * S + 1) = pSkelBuf + lcRunSkelPieceOff S 1 by
      unfold lcRunSkelPieceOff; wr_omega,
    free_peel (pSkelBuf + lcRunSkelPieceOff S 1) (4 * S + 1),
    show pSkelBuf + lcRunSkelPieceOff S 1 + (4 * S + 1) = pSkelBuf + lcRunSkelPieceOff S 2 by
      unfold lcRunSkelPieceOff; wr_omega,
    free_peel (pSkelBuf + lcRunSkelPieceOff S 2) (4 * S + 1),
    show pSkelBuf + lcRunSkelPieceOff S 2 + (4 * S + 1) = pSkelBuf + lcRunSkelPieceOff S 3 by
      unfold lcRunSkelPieceOff; wr_omega]
  ac_rfl

private lemma mkBandSkel_eq_ring4 (corners : List ℕ) (edges : List (List ℕ)) (hEL : edges.length = 12)
    (hB : 4 * (csrEdgeLists 12 (csrListOffs edges) edges.flatten).length ≤ letterRing4BaseMap.F) :
    mkBandSkelDet letterRing4BaseMap letterRing4BaseVCls corners
      (csrEdgeLists 12 (csrListOffs edges) edges.flatten) hB =
      lcRunRing4B4 corners edges hEL := by
  unfold lcRunRing4B4; congr 1; exact csrEdgeLists_csrListOffs edges hEL

attribute [local irreducible] lcRunRing4B4 lcRunSphereSkelRO lcRunSphereSkelOut

set_option maxHeartbeats 800000 in
public theorem lcRunSphereSkel_meets {w : ℕ} {p : Program}
    {fn writeRing4 buildSkel emitMap : ℕ}
    (hp : p.procs[fn]? = some (lcRunSphereSkel writeRing4 buildSkel emitMap))
    (hWR : Meets w p writeRing4 ((lcRunWriteRing4BaseSpec w).withCost fun _ _ =>
      lcRunWriteRing4BaseCost))
    (hBS : Meets w p buildSkel ((bandBuildSkelMainSpec w).withCost fun x _ =>
      1100 * x.2.1 + 900 * x.2.2.2.2.2.2.2.length + 200))
    (hEM : Meets w p emitMap ((bandEmitEncodedMapSpec w).withCost fun x _ => 140 * x.1.F + 50)) :
    Meets w p fn ((lcRunSphereSkelSpec w).withCost fun u _ => lcRunSphereSkelCost u.S) := by
  sep_enter u with hCL hEL hFlLe hC_lt hFl_lt hF0 hF1 hF2 hF3
    hm0L hm1L hm2L hm3L hm0 hm1 hm2 hm3 hpWk hpSk hw80
  dsimp only [lcRunSphereSkelCost]
  dsimp only [lcRunWriteRing4BaseCost] at hWR
  dsimp only [lcRunChordsWorkSpace] at hpWk
  dsimp only [lcRunSphereSkelSpace] at hpSk
  have hw656 : 656 < 2 ^ w := lt_of_le_of_lt (Nat.le_add_left _ _) hw80
  have : 288 < 2 ^ w := lt_trans (by decide) hw656
  have : 320 < 2 ^ w := lt_trans (by decide) hw656
  have : 481 < 2 ^ w := lt_trans (by decide) hw656
  have : 482 < 2 ^ w := lt_trans (by decide) hw656
  have : 483 < 2 ^ w := lt_trans (by decide) hw656
  have : 484 < 2 ^ w := lt_trans (by decide) hw656
  have : 640 < 2 ^ w := lt_trans (by decide) hw656
  have : 644 < 2 ^ w := lt_trans (by decide) hw656
  have : 648 < 2 ^ w := lt_trans (by decide) hw656
  have : 652 < 2 ^ w := lt_trans (by decide) hw656
  have hM0_2 : u.meta0[2]'(by wr_omega) = u.M0.F := by rw [← getElem!_pos u.meta0 2 (by wr_omega)]; exact hm0
  have hM1_2 : u.meta1[2]'(by wr_omega) = u.M1.F := by rw [← getElem!_pos u.meta1 2 (by wr_omega)]; exact hm1
  have hM2_2 : u.meta2[2]'(by wr_omega) = u.M2.F := by rw [← getElem!_pos u.meta2 2 (by wr_omega)]; exact hm2
  have hM3_2 : u.meta3[2]'(by wr_omega) = u.M3.F := by rw [← getElem!_pos u.meta3 2 (by wr_omega)]; exact hm3
  sep_apply skel_ro_unfold u pWork
  sep_apply peel_skel_buf pSkelBuf u.S
  -- Call 1: lcRunWriteRing4Base
  sep_step; sep_step
  sep_step from ()
  have ht1_val : ∃ t1L : List ℕ, t1L = letterRing4BaseT1 := ⟨_, rfl⟩
  have hvc_val : ∃ vClsL : List ℕ, vClsL = letterRing4BaseVCls := ⟨_, rfl⟩
  rcases ht1_val with ⟨t1L, ht1_eq⟩
  rcases hvc_val with ⟨vClsL, hvc_eq⟩
  sep_apply (show Assn.list pSkelBuf letterRing4BaseT1 *
      Assn.list (pSkelBuf + 48) letterRing4BaseVCls =
      Assn.list pSkelBuf t1L * Assn.list (pSkelBuf + 48) vClsL by rw [ht1_eq, hvc_eq])
  -- Call 2: bandBuildSkelMain
  sep_step; subst pCorners
  sep_step; subst pOffs
  sep_step; subst pFlat
  sep_step
  sep_step; subst pSkT1
  sep_step; subst pSkT2
  sep_step; subst pSkLb
  sep_step; subst pB4
  have hOffL : (csrListOffs u.edges).length = 12 + 1 := by simp [csrListOffs, hEL]
  have hOff0 : (csrListOffs u.edges).getD 0 0 = 0 := by
    rw [csrListOffs_getD_eq u.edges 0 (by wr_omega)]; simp
  have hOffE : (csrListOffs u.edges).getD 12 0 = u.edges.flatten.length := by
    rw [csrListOffs_getD_eq u.edges 12 (by wr_omega), ← hEL, List.take_length]
  have hOffMono : ∀ e < 12, (csrListOffs u.edges).getD e 0 ≤ (csrListOffs u.edges).getD (e + 1) 0 := by
    intro e he
    rw [csrListOffs_getD_eq u.edges e (by wr_omega), csrListOffs_getD_eq u.edges (e + 1) (by wr_omega),
      List.take_succ_eq_append_getElem (by wr_omega), List.flatten_append, List.length_append]
    wr_omega
  have hM_val : ∃ M : Map, M = letterRing4BaseMap := ⟨letterRing4BaseMap, rfl⟩
  rcases hM_val with ⟨M, hM_eq⟩
  have hMF : M.F = 48 := hM_eq ▸ rfl
  have hCan : IsCanonicalBaseMap M 12 := hM_eq ▸ letterRing4BaseMap_canonical
  have hT1L : t1L.length = 48 := ht1_eq ▸ (by decide : letterRing4BaseT1.length = 48)
  have hVL : vClsL.length = 48 := hvc_eq ▸ (by decide : letterRing4BaseVCls.length = 48)
  have hT1Eq : ∀ z < 48, t1L.getD z 0 = M.t1N z := ht1_eq ▸ hM_eq ▸ letterRing4BaseT1_eq
  have hVLt : ∀ z < 48, vClsL.getD z 0 < u.corners.length := by
    rw [hvc_eq, hCL]; exact letterRing4BaseVCls_lt
  have hB4Off : pSkelBuf + 288 + 320 * u.S = pSkelBuf + lcRunSkelB4Off u.S := by
    unfold lcRunSkelB4Off; wr_omega
  have hB4Free : Assn.free (pSkelBuf + lcRunSkelB4Off u.S) (320 * u.S + 193) ≤
      Assn.free (pSkelBuf + lcRunSkelB4Off u.S) (1 + 4 * (4 * 12 + 4 * u.edges.flatten.length)) *
      Assn.gc := free_shrink (by wr_omega)
  sep_apply hB4Free
  sep_step from (M, 12, 80 * u.S + 48, t1L, vClsL,
    u.corners, csrListOffs u.edges, u.edges.flatten)
  sep_apply (show Assn.list pSkelBuf t1L * Assn.list (pSkelBuf + 48) vClsL ≤ Assn.gc from Affine.noDebt)
  have hB4_val : ∃ B4 : NodeMap, B4 = lcRunRing4B4 u.corners u.edges hEL := ⟨_, rfl⟩
  rcases hB4_val with ⟨B4, hB4_eq⟩
  sep_apply (show (if hB : 4 * (csrEdgeLists 12 (csrListOffs u.edges) u.edges.flatten).length ≤ M.F then
      let B := mkBandSkelDet M vClsL u.corners
        (csrEdgeLists 12 (csrListOffs u.edges) u.edges.flatten) hB
      Assn.list (pSkelBuf + 96) (tab (80 * u.S + 48) B.t0N) *
      Assn.list (pSkelBuf + 144 + 80 * u.S) (tab (80 * u.S + 48) B.t1N) *
      Assn.list (pSkelBuf + 192 + 160 * u.S) (tab (80 * u.S + 48) B.t2N) *
      Assn.list (pSkelBuf + 240 + 240 * u.S) (tab (80 * u.S + 48) B.labN) *
      Assn.list (pSkelBuf + 288 + 320 * u.S) B.encode
    else Assn.emp) ≤
      Assn.list (pSkelBuf + lcRunSkelB4Off u.S) B4.encode * Assn.gc by
    have hCsrEq : csrEdgeLists 12 (csrListOffs u.edges) u.edges.flatten = u.edges :=
      csrEdgeLists_csrListOffs u.edges hEL
    have hB4Cond : 4 * (csrEdgeLists 12 (csrListOffs u.edges) u.edges.flatten).length ≤ M.F := by
      rw [hCsrEq, hEL, hMF]
    rw [dite_eq_left hB4Cond]
    have hBeq : mkBandSkelDet M vClsL u.corners
        (csrEdgeLists 12 (csrListOffs u.edges) u.edges.flatten) hB4Cond = B4 := by
      rw [hB4_eq]; subst hM_eq hvc_eq; exact mkBandSkel_eq_ring4 u.corners u.edges hEL hB4Cond
    rw [hBeq, hB4Off]; dsimp only
    rw [mul_comm]; exact Assn.mul_le_mul_gc Affine.noDebt)
  -- Unbox the 4 pieces' tables and box skeleton + corners/offs/flat during Calls 3–6
  sep_apply lcSepBox_eq (
    Assn.list ((pWork + 33 * u.S + 15) + 33 * u.S + 12) (mapT0Table u.M0.toMap) *
    Assn.list ((pWork + 33 * u.S + 15) + 34 * u.S + 12) (mapT1Table u.M0.toMap) *
    Assn.list ((pWork + 33 * u.S + 15) + 35 * u.S + 12) (mapT2Table u.M0.toMap) *
    Assn.list ((pWork + 33 * u.S + 15) + 36 * u.S + 12) (nodeMapLabEnc u.M0) *
    Assn.list ((pWork + 33 * u.S + 15) + 37 * u.S + 12) u.meta0 *
    Assn.list ((pWork + 33 * u.S + 15 + (37 * u.S + 18)) + 33 * u.S + 12) (mapT0Table u.M1.toMap) *
    Assn.list ((pWork + 33 * u.S + 15 + (37 * u.S + 18)) + 34 * u.S + 12) (mapT1Table u.M1.toMap) *
    Assn.list ((pWork + 33 * u.S + 15 + (37 * u.S + 18)) + 35 * u.S + 12) (mapT2Table u.M1.toMap) *
    Assn.list ((pWork + 33 * u.S + 15 + (37 * u.S + 18)) + 36 * u.S + 12) (nodeMapLabEnc u.M1) *
    Assn.list ((pWork + 33 * u.S + 15 + (37 * u.S + 18)) + 37 * u.S + 12) u.meta1 *
    Assn.list ((pWork + 33 * u.S + 15 + (37 * u.S + 18) + (37 * u.S + 18)) + 33 * u.S + 12) (mapT0Table u.M2.toMap) *
    Assn.list ((pWork + 33 * u.S + 15 + (37 * u.S + 18) + (37 * u.S + 18)) + 34 * u.S + 12) (mapT1Table u.M2.toMap) *
    Assn.list ((pWork + 33 * u.S + 15 + (37 * u.S + 18) + (37 * u.S + 18)) + 35 * u.S + 12) (mapT2Table u.M2.toMap) *
    Assn.list ((pWork + 33 * u.S + 15 + (37 * u.S + 18) + (37 * u.S + 18)) + 36 * u.S + 12) (nodeMapLabEnc u.M2) *
    Assn.list ((pWork + 33 * u.S + 15 + (37 * u.S + 18) + (37 * u.S + 18)) + 37 * u.S + 12) u.meta2 *
    Assn.list ((pWork + 33 * u.S + 15 + (37 * u.S + 18) + (37 * u.S + 18) + (37 * u.S + 18)) + 33 * u.S + 12) (mapT0Table u.M3.toMap) *
    Assn.list ((pWork + 33 * u.S + 15 + (37 * u.S + 18) + (37 * u.S + 18) + (37 * u.S + 18)) + 34 * u.S + 12) (mapT1Table u.M3.toMap) *
    Assn.list ((pWork + 33 * u.S + 15 + (37 * u.S + 18) + (37 * u.S + 18) + (37 * u.S + 18)) + 35 * u.S + 12) (mapT2Table u.M3.toMap) *
    Assn.list ((pWork + 33 * u.S + 15 + (37 * u.S + 18) + (37 * u.S + 18) + (37 * u.S + 18)) + 36 * u.S + 12) (nodeMapLabEnc u.M3) *
    Assn.list ((pWork + 33 * u.S + 15 + (37 * u.S + 18) + (37 * u.S + 18) + (37 * u.S + 18)) + 37 * u.S + 12) u.meta3)
  sep_apply (lcSepBox_eq (
    Assn.list (pWork + 181 * u.S + 87 + 12) u.corners *
    Assn.list (pWork + 181 * u.S + 87 + 20) (csrListOffs u.edges) *
    Assn.list (pWork + 181 * u.S + 87 + 33) u.edges.flatten *
    Assn.list (pSkelBuf + lcRunSkelB4Off u.S) B4.encode)).symm
  -- Convert piece tables to `tab M.F` and shrink encoded output buffers
  sep_apply piece_tabs_to_tab (pWork + 33 * u.S + 15) u.S u.M0
  sep_apply piece_tabs_to_tab (pWork + 33 * u.S + 15 + (37 * u.S + 18)) u.S u.M1
  sep_apply piece_tabs_to_tab (pWork + 33 * u.S + 15 + (37 * u.S + 18) + (37 * u.S + 18)) u.S u.M2
  sep_apply piece_tabs_to_tab (pWork + 33 * u.S + 15 + (37 * u.S + 18) + (37 * u.S + 18) + (37 * u.S + 18)) u.S u.M3
  sep_apply free_shrink (q := pSkelBuf + lcRunSkelPieceOff u.S 0) (n := 1 + 4 * u.M0.F) (cap := 4 * u.S + 1) (by wr_omega)
  sep_apply free_shrink (q := pSkelBuf + lcRunSkelPieceOff u.S 1) (n := 1 + 4 * u.M1.F) (cap := 4 * u.S + 1) (by wr_omega)
  sep_apply free_shrink (q := pSkelBuf + lcRunSkelPieceOff u.S 2) (n := 1 + 4 * u.M2.F) (cap := 4 * u.S + 1) (by wr_omega)
  sep_apply free_shrink (q := pSkelBuf + lcRunSkelPieceOff u.S 3) (n := 1 + 4 * u.M3.F) (cap := 4 * u.S + 1) (by wr_omega)
  -- Calls 3–6: 4 × bandEmitEncodedMap
  have hE0 : pSkelBuf + 481 + 640 * u.S = pSkelBuf + lcRunSkelPieceOff u.S 0 := by
    unfold lcRunSkelPieceOff; wr_omega
  have hE1 : pSkelBuf + 482 + 644 * u.S = pSkelBuf + lcRunSkelPieceOff u.S 1 := by
    unfold lcRunSkelPieceOff; wr_omega
  have hE2 : pSkelBuf + 483 + 648 * u.S = pSkelBuf + lcRunSkelPieceOff u.S 2 := by
    unfold lcRunSkelPieceOff; wr_omega
  have hE3 : pSkelBuf + 484 + 652 * u.S = pSkelBuf + lcRunSkelPieceOff u.S 3 := by
    unfold lcRunSkelPieceOff; wr_omega
  sep_step; subst blk
  sep_step; subst pB0
  sep_step
  have hF0_eq : F0 = u.M0.F := by rw [hF0_1]; exact hM0_2
  subst hF0_eq
  sep_step; subst pE0
  sep_step from (u.M0, u.M0.F)
  sep_step; subst pB1
  sep_step
  have hF1_eq : F1 = u.M1.F := by rw [hF1_1]; exact hM1_2
  subst hF1_eq
  sep_step; subst pE1
  sep_step from (u.M1, u.M1.F)
  sep_step; subst pB2
  sep_step
  have hF2_eq : F2 = u.M2.F := by rw [hF2_1]; exact hM2_2
  subst hF2_eq
  sep_step; subst pE2
  sep_step from (u.M2, u.M2.F)
  sep_step; subst pB3
  sep_step
  have hF3_eq : F3 = u.M3.F := by rw [hF3_1]; exact hM3_2
  subst hF3_eq
  sep_step; subst pE3
  sep_step from (u.M3, u.M3.F)
  -- Restore `mapT*Table` / `nodeMapLabEnc`, unbox, pack RO & Out, and return 0
  sep_apply (piece_tabs_to_tab (pWork + 33 * u.S + 15) u.S u.M0).symm
  sep_apply (piece_tabs_to_tab (pWork + 33 * u.S + 15 + (37 * u.S + 18)) u.S u.M1).symm
  sep_apply (piece_tabs_to_tab (pWork + 33 * u.S + 15 + (37 * u.S + 18) + (37 * u.S + 18)) u.S u.M2).symm
  sep_apply (piece_tabs_to_tab (pWork + 33 * u.S + 15 + (37 * u.S + 18) + (37 * u.S + 18) + (37 * u.S + 18)) u.S u.M3).symm
  sep_apply (lcSepBox_eq (
    Assn.list ((pWork + 33 * u.S + 15) + 33 * u.S + 12) (mapT0Table u.M0.toMap) *
    Assn.list ((pWork + 33 * u.S + 15) + 34 * u.S + 12) (mapT1Table u.M0.toMap) *
    Assn.list ((pWork + 33 * u.S + 15) + 35 * u.S + 12) (mapT2Table u.M0.toMap) *
    Assn.list ((pWork + 33 * u.S + 15) + 36 * u.S + 12) (nodeMapLabEnc u.M0) *
    Assn.list ((pWork + 33 * u.S + 15) + 37 * u.S + 12) u.meta0 *
    Assn.list ((pWork + 33 * u.S + 15 + (37 * u.S + 18)) + 33 * u.S + 12) (mapT0Table u.M1.toMap) *
    Assn.list ((pWork + 33 * u.S + 15 + (37 * u.S + 18)) + 34 * u.S + 12) (mapT1Table u.M1.toMap) *
    Assn.list ((pWork + 33 * u.S + 15 + (37 * u.S + 18)) + 35 * u.S + 12) (mapT2Table u.M1.toMap) *
    Assn.list ((pWork + 33 * u.S + 15 + (37 * u.S + 18)) + 36 * u.S + 12) (nodeMapLabEnc u.M1) *
    Assn.list ((pWork + 33 * u.S + 15 + (37 * u.S + 18)) + 37 * u.S + 12) u.meta1 *
    Assn.list ((pWork + 33 * u.S + 15 + (37 * u.S + 18) + (37 * u.S + 18)) + 33 * u.S + 12) (mapT0Table u.M2.toMap) *
    Assn.list ((pWork + 33 * u.S + 15 + (37 * u.S + 18) + (37 * u.S + 18)) + 34 * u.S + 12) (mapT1Table u.M2.toMap) *
    Assn.list ((pWork + 33 * u.S + 15 + (37 * u.S + 18) + (37 * u.S + 18)) + 35 * u.S + 12) (mapT2Table u.M2.toMap) *
    Assn.list ((pWork + 33 * u.S + 15 + (37 * u.S + 18) + (37 * u.S + 18)) + 36 * u.S + 12) (nodeMapLabEnc u.M2) *
    Assn.list ((pWork + 33 * u.S + 15 + (37 * u.S + 18) + (37 * u.S + 18)) + 37 * u.S + 12) u.meta2 *
    Assn.list ((pWork + 33 * u.S + 15 + (37 * u.S + 18) + (37 * u.S + 18) + (37 * u.S + 18)) + 33 * u.S + 12) (mapT0Table u.M3.toMap) *
    Assn.list ((pWork + 33 * u.S + 15 + (37 * u.S + 18) + (37 * u.S + 18) + (37 * u.S + 18)) + 34 * u.S + 12) (mapT1Table u.M3.toMap) *
    Assn.list ((pWork + 33 * u.S + 15 + (37 * u.S + 18) + (37 * u.S + 18) + (37 * u.S + 18)) + 35 * u.S + 12) (mapT2Table u.M3.toMap) *
    Assn.list ((pWork + 33 * u.S + 15 + (37 * u.S + 18) + (37 * u.S + 18) + (37 * u.S + 18)) + 36 * u.S + 12) (nodeMapLabEnc u.M3) *
    Assn.list ((pWork + 33 * u.S + 15 + (37 * u.S + 18) + (37 * u.S + 18) + (37 * u.S + 18)) + 37 * u.S + 12) u.meta3)).symm
  sep_apply lcSepBox_eq (
    Assn.list (pWork + 181 * u.S + 87 + 12) u.corners *
    Assn.list (pWork + 181 * u.S + 87 + 20) (csrListOffs u.edges) *
    Assn.list (pWork + 181 * u.S + 87 + 33) u.edges.flatten *
    Assn.list (pSkelBuf + lcRunSkelB4Off u.S) B4.encode)
  sep_apply (skel_ro_unfold u pWork).symm
  sep_apply (show Assn.list (pSkelBuf + lcRunSkelB4Off u.S) B4.encode *
      Assn.list (pSkelBuf + 481 + 640 * u.S) u.M0.encode *
      Assn.list (pSkelBuf + 482 + 644 * u.S) u.M1.encode *
      Assn.list (pSkelBuf + 483 + 648 * u.S) u.M2.encode *
      Assn.list (pSkelBuf + 484 + 652 * u.S) u.M3.encode =
      (if h : u.edges.length = 12 then lcRunSphereSkelOut u pSkelBuf h else ⊥) by
    rw [dite_eq_left hEL, hE0, hE1, hE2, hE3, hB4_eq]; unfold lcRunSphereSkelOut; rfl)
  sep_step

end MinorDecomp
