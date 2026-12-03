/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MinorDecomp.Nest.BandAlgoGlueHandle
public import MinorDecomp.Nest.BandAlgoLetterHandleRunHostPasteA
public import MinorDecomp.Nest.BandAlgoLetterHandleRunSpherePaste
import MinorDecomp.Nest.BandAlgoLetterHandleRunSpherePrims
import WordRAM.Sep.Bridge
import WordRAM.Sep.Tactic
import WordRAM.Syntax

/-!
# Stage (e) Handle Host Cycle Paste (`BandAlgoLetterHandleRunHostPaste`)

Three-call procedure `lhRunHostPaste` composing `lhHostFlags`, `lhRunHostInitTrack`, and
`lhRunPasteRing` (with `k = 4`) to paste `[farA, farRA, farRB, nearM]` onto `B_host` and produce
the pasted host map encoding `H_map.encode` at `pFinal` together with the four piece flag-lift
tables `mpA`, `mpRA`, `mpRB`, `mpN` inside `pTrack`.
-/

namespace MinorDecomp

open WordRAM WordRAM.Sep MinorDecomp.Nest MinorDecomp.Wall MinorDecomp.Wram

@[expose] public section

/-- Input record for `lhRunHostPaste`. -/
structure LhRunHostPasteIn where
  flags : LhHostFlagsInput
  B : NodeMap
  rem : ℕ
  pXbA : ℕ
  pXbB : ℕ
  pFlat : ℕ
  pOffs : ℕ
  pAT0 : ℕ
  pAT1 : ℕ
  pEncA : ℕ
  pRAT0 : ℕ
  pRAT1 : ℕ
  pEncRA : ℕ
  pRBT0 : ℕ
  pRBT1 : ℕ
  pEncRB : ℕ
  pNT0 : ℕ
  pNT1 : ℕ
  pNLb : ℕ
  pEncN : ℕ
  pB : ℕ
  pTrack : ℕ
  hp0 : ℕ
  pOutPtr : ℕ
  pScr : ℕ

/-- The 4-piece list `[(0, farA, xA), (2, farRA, xRA), (10, farRB, xRB), (32, nearM, xN)]`
pasted onto `x.B`. -/
def LhRunHostPasteIn.pcs (x : LhRunHostPasteIn) : List (ℕ × NodeMap × ℕ) :=
  let f := x.flags
  let rA := (letterSeg f.XbA f.w4Start f.c0).length
  let rRA := (letterSeg f.XbA f.sa1Start f.c0).length
  let rRB := (letterSeg f.XbB f.sb1Start f.c2).length
  let xA := (f.farA.faceStep^[rA] f.farA_bdry).1
  let xRA := (f.farRA.faceStep^[rRA] f.farRA_bdry).1
  let xRB := (f.farRB.faceStep^[rRB] f.farRB_bdry).1
  let xN := lcAlignFlag f.nearM f.fOut_near f.c1 ((f.sR1 ++ [f.c4]).headD 0)
  [(0, f.farA, xA), (2, f.farRA, xRA), (10, f.farRB, xRB), (32, f.nearM, xN)]

/-- Track length `4 + farA.F + farRA.F + farRB.F + nearM.F`. -/
def LhRunHostPasteIn.trackLen (x : LhRunHostPasteIn) : ℕ :=
  4 + x.flags.farA.F + x.flags.farRA.F + x.flags.farRB.F + x.flags.nearM.F

/-- Heap space bound for `lhRunHostPaste`. -/
def lhRunHostPasteSpace (x : LhRunHostPasteIn) : ℕ :=
  lhRunPasteRingSpace x.B x.pcs

/-- Compute `[xA, xRA, xRB, xN]`, initialize `pTrack`, and run `lhRunPasteRing` with `k = 4`
(3 calls). Writes `pFinal` into `mem[pOutPtr]` and returns `hpOut`. -/
wram_def lhRunHostPaste (hostFlagsP initTrackP pasteRingP : ℕ)
    (pXbA, lenXbA, pXbB, lenXbB, w4Start, sa1Start, sb1Start, c0, c1, c2, c4, pFlat, pOffs,
     pAT0, pAT1, bdryA, farAF, pEncA,
     pRAT0, pRAT1, bdryRA, farRAF, pEncRA,
     pRBT0, pRBT1, bdryRB, farRBF, pEncRB,
     pNT0, pNT1, pNLb, nearF, fOutNear, pEncN,
     pB, pTrack, hp0, pOutPtr, pScr) {
  pPieces := pScr
  pXs := pScr + 4
  pLens := pScr + 8
  d := hostFlagsP(pXbA, lenXbA, pXbB, lenXbB, w4Start, sa1Start, sb1Start, c0, c1, c2, c4,
    pFlat, pOffs, pAT0, pAT1, bdryA, pRAT0, pRAT1, bdryRA, pRBT0, pRBT1, bdryRB,
    pNT0, pNT1, pNLb, nearF, fOutNear, pXs)
  mem[pPieces + 0] := pEncA
  mem[pPieces + 1] := pEncRA
  mem[pPieces + 2] := pEncRB
  mem[pPieces + 3] := pEncN
  mem[pLens + 0] := farAF
  mem[pLens + 1] := farRAF
  mem[pLens + 2] := farRBF
  mem[pLens + 3] := nearF
  d := initTrackP(pTrack, farAF, farRAF, farRBF, nearF)
  hpOut := pasteRingP(pB, 4, pPieces, pXs, pLens, 0, pTrack, hp0, pOutPtr)
  return hpOut
}

/-- Linear cost of `lhRunHostPaste`. -/
def lhRunHostPasteCost (x : LhRunHostPasteIn) : ℕ :=
  let f := x.flags
  lhHostFlagsCost f.XbA.length f.XbB.length f.nearM.F +
    lhRunHostInitTrackCost ⟨x.pTrack, f.farA.F, f.farRA.F, f.farRB.F, f.nearM.F⟩ +
    4 * (700 * lhRunPasteTotF x.B x.pcs + 120 * x.trackLen + 1120) + 400

/-- Read-only flag-alignment input tables of `lhRunHostPaste`. -/
def LhRunHostPasteIn.flagTabs (x : LhRunHostPasteIn) : Assn :=
  let f := x.flags
  Assn.list x.pXbA f.XbA * Assn.list x.pXbB f.XbB *
  Assn.list x.pFlat f.edgesFlat * Assn.list x.pOffs f.edgesOffs *
  Assn.list x.pAT0 (tab f.capA f.farA.t0N) * Assn.list x.pAT1 (tab f.capA f.farA.t1N) *
  Assn.list x.pRAT0 (tab f.capRA f.farRA.t0N) * Assn.list x.pRAT1 (tab f.capRA f.farRA.t1N) *
  Assn.list x.pRBT0 (tab f.capRB f.farRB.t0N) * Assn.list x.pRBT1 (tab f.capRB f.farRB.t1N) *
  Assn.list x.pNT0 (tab f.capN f.nearM.t0N) * Assn.list x.pNT1 (tab f.capN f.nearM.t1N) *
  Assn.list x.pNLb (tab f.capN f.nearM.labN)

/-- Read-only encoded piece maps and skeleton map of `lhRunHostPaste`. -/
def LhRunHostPasteIn.mapTabs (x : LhRunHostPasteIn) : Assn :=
  let f := x.flags
  Assn.list x.pB x.B.encode *
  Assn.list x.pEncA f.farA.encode * Assn.list x.pEncRA f.farRA.encode *
  Assn.list x.pEncRB f.farRB.encode * Assn.list x.pEncN f.nearM.encode

/-- Preconditions for `lhRunHostPaste`. -/
def LhRunHostPasteIn.Ok (x : LhRunHostPasteIn) (w : ℕ) : Prop :=
  let f := x.flags
  let pcs := x.pcs
  let totF := lhRunPasteTotF x.B pcs
  let space := lhRunHostPasteSpace x
  f.XbA.idxOf f.w4Start < f.XbA.length ∧ f.XbA.idxOf f.sa1Start < f.XbA.length ∧
  f.XbA.idxOf f.c0 < f.XbA.length ∧
  f.XbB.idxOf f.sb1Start < f.XbB.length ∧ f.XbB.idxOf f.c2 < f.XbB.length ∧
  f.edgesOffs.length = 13 ∧
  (f.edgesFlat.drop (f.edgesOffs.getD 8 0)).take
    (f.edgesOffs.getD 9 0 - f.edgesOffs.getD 8 0) = f.sR1 ∧
  f.edgesOffs.getD 8 0 ≤ f.edgesOffs.getD 9 0 ∧
  f.edgesOffs.getD 9 0 ≤ f.edgesFlat.length ∧
  f.farA.F ≤ f.capA ∧ f.farRA.F ≤ f.capRA ∧ f.farRB.F ≤ f.capRB ∧ f.nearM.F ≤ f.capN ∧
  LhRunPasteRingValid x.B pcs ∧ 32 ≤ x.B.F ∧
  x.pXbA + f.XbA.length < 2 ^ w ∧ x.pXbB + f.XbB.length < 2 ^ w ∧
  x.pFlat + f.edgesFlat.length < 2 ^ w ∧ x.pOffs + 13 < 2 ^ w ∧
  x.pAT0 + f.capA < 2 ^ w ∧ x.pAT1 + f.capA < 2 ^ w ∧ x.pEncA + 1 + 4 * f.farA.F < 2 ^ w ∧
  x.pRAT0 + f.capRA < 2 ^ w ∧ x.pRAT1 + f.capRA < 2 ^ w ∧ x.pEncRA + 1 + 4 * f.farRA.F < 2 ^ w ∧
  x.pRBT0 + f.capRB < 2 ^ w ∧ x.pRBT1 + f.capRB < 2 ^ w ∧ x.pEncRB + 1 + 4 * f.farRB.F < 2 ^ w ∧
  x.pNT0 + f.capN < 2 ^ w ∧ x.pNT1 + f.capN < 2 ^ w ∧ x.pNLb + f.capN < 2 ^ w ∧
  x.pEncN + 1 + 4 * f.nearM.F < 2 ^ w ∧
  x.pB + 1 + 4 * x.B.F < 2 ^ w ∧ x.pTrack + x.trackLen < 2 ^ w ∧
  x.hp0 + space + x.rem < 2 ^ w ∧ x.pOutPtr + 1 < 2 ^ w ∧ x.pScr + 12 < 2 ^ w ∧
  2 * totF + 2 < 2 ^ w ∧
  f.w4Start < 2 ^ w ∧ f.sa1Start < 2 ^ w ∧ f.sb1Start < 2 ^ w ∧
  f.c0 < 2 ^ w ∧ f.c1 + 1 < 2 ^ w ∧ f.c2 < 2 ^ w ∧ f.c4 + 1 < 2 ^ w ∧
  ((f.sR1 ++ [f.c4]).headD 0) + 1 < 2 ^ w ∧ 32 < 2 ^ w

/-- Specification of `lhRunHostPaste`. -/
def lhRunHostPasteSpec (w : ℕ) : Spec LhRunHostPasteIn where
  pre := fun x args =>
    let f := x.flags
    ⌜args = [x.pXbA, f.XbA.length, x.pXbB, f.XbB.length, f.w4Start, f.sa1Start, f.sb1Start,
        f.c0, f.c1, f.c2, f.c4, x.pFlat, x.pOffs,
        x.pAT0, x.pAT1, f.farA_bdry.1, f.farA.F, x.pEncA,
        x.pRAT0, x.pRAT1, f.farRA_bdry.1, f.farRA.F, x.pEncRA,
        x.pRBT0, x.pRBT1, f.farRB_bdry.1, f.farRB.F, x.pEncRB,
        x.pNT0, x.pNT1, x.pNLb, f.nearM.F, f.fOut_near.1, x.pEncN,
        x.pB, x.pTrack, x.hp0, x.pOutPtr, x.pScr] ∧ x.Ok w⌝ *
    x.flagTabs * x.mapTabs *
    Assn.free x.pTrack x.trackLen *
    Assn.free x.hp0 (lhRunHostPasteSpace x + x.rem) *
    Assn.free x.pOutPtr 1 *
    Assn.free x.pScr 12
  post := fun x args ret =>
    let f := x.flags
    let res := letterPasteRingDet x.B x.pcs
    let space := lhRunHostPasteSpace x
    ⨆ (pFinal : ℕ) (junk : Assn),
      ⌜args = [x.pXbA, f.XbA.length, x.pXbB, f.XbB.length, f.w4Start, f.sa1Start, f.sb1Start,
          f.c0, f.c1, f.c2, f.c4, x.pFlat, x.pOffs,
          x.pAT0, x.pAT1, f.farA_bdry.1, f.farA.F, x.pEncA,
          x.pRAT0, x.pRAT1, f.farRA_bdry.1, f.farRA.F, x.pEncRA,
          x.pRBT0, x.pRBT1, f.farRB_bdry.1, f.farRB.F, x.pEncRB,
          x.pNT0, x.pNT1, x.pNLb, f.nearM.F, f.fOut_near.1, x.pEncN,
          x.pB, x.pTrack, x.hp0, x.pOutPtr, x.pScr] ∧
        x.hp0 ≤ ret ∧ ret ≤ x.hp0 + space ∧
        pFinal + res.1.encode.length ≤ ret ∧
        Assn.list pFinal res.1.encode * junk ≤ Assn.block x.hp0 (ret - x.hp0)⌝ *
      x.flagTabs * x.mapTabs *
      Assn.block x.pTrack 4 *
      Assn.list (x.pTrack + 4) ((List.range f.farA.F).map (res.2.2.getD 0 id)) *
      Assn.list (x.pTrack + 4 + f.farA.F) ((List.range f.farRA.F).map (res.2.2.getD 1 id)) *
      Assn.list (x.pTrack + 4 + f.farA.F + f.farRA.F) ((List.range f.farRB.F).map (res.2.2.getD 2 id)) *
      Assn.list (x.pTrack + 4 + f.farA.F + f.farRA.F + f.farRB.F)
        ((List.range f.nearM.F).map (res.2.2.getD 3 id)) *
      Assn.list pFinal res.1.encode *
      Assn.free ret (x.hp0 + space + x.rem - ret) *
      Assn.list x.pOutPtr [pFinal] *
      Assn.block x.pScr 12 *
      junk

end

private lemma trackBuf_four (B : NodeMap) (q0 q1 q2 q3 x0 x1 x2 x3 : ℕ) (M0 M1 M2 M3 : NodeMap) :
    let pcs := [(q0, M0, x0), (q1, M1, x1), (q2, M2, x2), (q3, M3, x3)]
    let slots := [List.range M0.F, List.range M1.F, List.range M2.F, List.range M3.F]
    let res := letterPasteRingDet B pcs
    lhRunPasteTrackBuf B pcs [] slots 4 =
      [res.2.1 q0, res.2.1 q1, res.2.1 q2, res.2.1 q3] ++
      (List.range M0.F).map (res.2.2.getD 0 id) ++
      (List.range M1.F).map (res.2.2.getD 1 id) ++
      (List.range M2.F).map (res.2.2.getD 2 id) ++
      (List.range M3.F).map (res.2.2.getD 3 id) := by
  dsimp only [lhRunPasteTrackBuf, lhRunPasteTrackActive]
  have hpref : lhRunPastePref B [(q0, M0, x0), (q1, M1, x1), (q2, M2, x2), (q3, M3, x3)] 4 =
      letterPasteRingDet B [(q0, M0, x0), (q1, M1, x1), (q2, M2, x2), (q3, M3, x3)] := by
    simp [lhRunPastePref, letterPasteRingDet]
  rw [hpref]
  simp [List.range_succ, List.append_assoc]

private lemma paste_track_split (p : ℕ) (h0 l0 l1 l2 l3 : List ℕ) (hh : h0.length = 4) :
    Assn.list p (h0 ++ l0 ++ l1 ++ l2 ++ l3) ≤
    Assn.block p 4 * Assn.list (p + 4) l0 * Assn.list (p + 4 + l0.length) l1 *
    Assn.list (p + 4 + l0.length + l1.length) l2 *
    Assn.list (p + 4 + l0.length + l1.length + l2.length) l3 := by
  rw [Assn.list_append, Assn.list_append, Assn.list_append, Assn.list_append]
  simp only [List.length_append, hh, Nat.add_assoc]
  have h1 := Assn.list_le_block (a := p) hh
  gcongr

private lemma paste_scr_split (p : ℕ) :
    Assn.free p 12 =
    Assn.list p [0, 0, 0, 0] * Assn.free (p + 4) 4 * Assn.list (p + 8) [0, 0, 0, 0] := by
  have h12 : (12 : ℕ) = 4 + (4 + 4) := rfl
  rw [h12, lhRunSph_free_peel p 4, lhRunSph_free_peel (p + 4) 4, show p + 4 + 4 = p + 8 by wr_omega]
  change Assn.list p [0, 0, 0, 0] * (Assn.free (p + 4) 4 * Assn.list (p + 8) [0, 0, 0, 0]) = _
  ac_rfl

private lemma paste_scr_merge (p : ℕ) :
    Assn.block p 4 * Assn.block (p + 4) 4 * Assn.block (p + 8) 4 = Assn.block p 12 := by
  rw [lhRunSph_block_add_eq rfl, lhRunSph_block_add_eq (by wr_omega)]

private def lhHostFlagsDirectSpec (w : ℕ) : Spec LhRunHostPasteIn where
  pre := fun x args =>
    let f := x.flags
    ⌜args = [x.pXbA, f.XbA.length, x.pXbB, f.XbB.length, f.w4Start, f.sa1Start, f.sb1Start,
        f.c0, f.c1, f.c2, f.c4, x.pFlat, x.pOffs,
        x.pAT0, x.pAT1, f.farA_bdry.1, x.pRAT0, x.pRAT1, f.farRA_bdry.1,
        x.pRBT0, x.pRBT1, f.farRB_bdry.1, x.pNT0, x.pNT1, x.pNLb, f.nearM.F, f.fOut_near.1,
        x.pScr + 4] ∧
      f.XbA.idxOf f.w4Start < f.XbA.length ∧ f.XbA.idxOf f.sa1Start < f.XbA.length ∧
      f.XbA.idxOf f.c0 < f.XbA.length ∧
      f.XbB.idxOf f.sb1Start < f.XbB.length ∧ f.XbB.idxOf f.c2 < f.XbB.length ∧
      f.edgesOffs.length = 13 ∧
      (f.edgesFlat.drop (f.edgesOffs.getD 8 0)).take
        (f.edgesOffs.getD 9 0 - f.edgesOffs.getD 8 0) = f.sR1 ∧
      f.edgesOffs.getD 8 0 ≤ f.edgesOffs.getD 9 0 ∧
      f.edgesOffs.getD 9 0 ≤ f.edgesFlat.length ∧
      f.farA.F ≤ f.capA ∧ f.farRA.F ≤ f.capRA ∧ f.farRB.F ≤ f.capRB ∧ f.nearM.F ≤ f.capN ∧
      x.pXbA + f.XbA.length < 2 ^ w ∧ x.pXbB + f.XbB.length < 2 ^ w ∧
      x.pFlat + f.edgesFlat.length < 2 ^ w ∧ x.pOffs + 13 < 2 ^ w ∧
      x.pAT0 + f.capA < 2 ^ w ∧ x.pAT1 + f.capA < 2 ^ w ∧
      x.pRAT0 + f.capRA < 2 ^ w ∧ x.pRAT1 + f.capRA < 2 ^ w ∧
      x.pRBT0 + f.capRB < 2 ^ w ∧ x.pRBT1 + f.capRB < 2 ^ w ∧
      x.pNT0 + f.capN < 2 ^ w ∧ x.pNT1 + f.capN < 2 ^ w ∧ x.pNLb + f.capN < 2 ^ w ∧
      x.pScr + 4 + 4 < 2 ^ w ∧
      f.w4Start < 2 ^ w ∧ f.sa1Start < 2 ^ w ∧ f.sb1Start < 2 ^ w ∧
      f.c0 < 2 ^ w ∧ f.c1 + 1 < 2 ^ w ∧ f.c2 < 2 ^ w ∧ f.c4 + 1 < 2 ^ w ∧
      ((f.sR1 ++ [f.c4]).headD 0) + 1 < 2 ^ w ∧ 9 < 2 ^ w⌝ *
    x.flagTabs * Assn.free (x.pScr + 4) 4
  post := fun x args ret =>
    let f := x.flags
    ⌜args = [x.pXbA, f.XbA.length, x.pXbB, f.XbB.length, f.w4Start, f.sa1Start, f.sb1Start,
        f.c0, f.c1, f.c2, f.c4, x.pFlat, x.pOffs,
        x.pAT0, x.pAT1, f.farA_bdry.1, x.pRAT0, x.pRAT1, f.farRA_bdry.1,
        x.pRBT0, x.pRBT1, f.farRB_bdry.1, x.pNT0, x.pNT1, x.pNLb, f.nearM.F, f.fOut_near.1,
        x.pScr + 4] ∧
      ret = 0⌝ *
    x.flagTabs * Assn.list (x.pScr + 4) (x.pcs.map fun pc => pc.2.2)

private lemma lhHostFlags_direct {w : ℕ} {p : Program} {hostFlagsP : ℕ}
    (hF : Meets w p hostFlagsP ((lhHostFlagsSpec w).withCost fun x _ =>
      lhHostFlagsCost x.XbA.length x.XbB.length x.nearM.F)) :
    Meets w p hostFlagsP ((lhHostFlagsDirectSpec w).withCost fun x _ =>
      lhHostFlagsCost x.flags.XbA.length x.flags.XbB.length x.flags.nearM.F) := by
  refine Meets.weaken hF ?_
  intro y args _ h c _ hpre
  refine ⟨y.flags, ?_, ?_⟩
  · dsimp only [Spec.withCost, lhHostFlagsDirectSpec, lhHostFlagsSpec,
      LhRunHostPasteIn.flagTabs] at hpre ⊢
    rw [mul_comm _ ($ _), Assn.credits_mul_apply] at hpre ⊢
    simp only [mul_assoc] at hpre
    obtain ⟨hP, hh⟩ := Assn.pure_mul_apply.mp hpre
    refine (Assn.iSup_apply _ _ _).mpr ⟨y.pXbA,
      (Assn.iSup_apply _ _ _).mpr ⟨y.pXbB,
      (Assn.iSup_apply _ _ _).mpr ⟨y.pFlat,
      (Assn.iSup_apply _ _ _).mpr ⟨y.pOffs,
      (Assn.iSup_apply _ _ _).mpr ⟨y.pAT0,
      (Assn.iSup_apply _ _ _).mpr ⟨y.pAT1,
      (Assn.iSup_apply _ _ _).mpr ⟨y.pRAT0,
      (Assn.iSup_apply _ _ _).mpr ⟨y.pRAT1,
      (Assn.iSup_apply _ _ _).mpr ⟨y.pRBT0,
      (Assn.iSup_apply _ _ _).mpr ⟨y.pRBT1,
      (Assn.iSup_apply _ _ _).mpr ⟨y.pNT0,
      (Assn.iSup_apply _ _ _).mpr ⟨y.pNT1,
      (Assn.iSup_apply _ _ _).mpr ⟨y.pNLb,
      (Assn.iSup_apply _ _ _).mpr ⟨y.pScr + 4, ?_⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
    simp only [mul_assoc]
    exact Assn.pure_mul_apply.mpr ⟨hP, hh⟩
  · intro v h' c' hpost
    dsimp only [Spec.withCost, lhHostFlagsSpec, lhHostFlagsDirectSpec,
      LhRunHostPasteIn.flagTabs, LhRunHostPasteIn.pcs] at hpre hpost ⊢
    rw [mul_comm _ ($ _), Assn.credits_mul_apply] at hpre
    simp only [mul_assoc] at hpre
    obtain ⟨⟨hargsY, _⟩, _⟩ := Assn.pure_mul_apply.mp hpre
    obtain ⟨p1, hpost⟩ := (Assn.iSup_apply _ _ _).mp hpost
    obtain ⟨p2, hpost⟩ := (Assn.iSup_apply _ _ _).mp hpost
    obtain ⟨p3, hpost⟩ := (Assn.iSup_apply _ _ _).mp hpost
    obtain ⟨p4, hpost⟩ := (Assn.iSup_apply _ _ _).mp hpost
    obtain ⟨p5, hpost⟩ := (Assn.iSup_apply _ _ _).mp hpost
    obtain ⟨p6, hpost⟩ := (Assn.iSup_apply _ _ _).mp hpost
    obtain ⟨p7, hpost⟩ := (Assn.iSup_apply _ _ _).mp hpost
    obtain ⟨p8, hpost⟩ := (Assn.iSup_apply _ _ _).mp hpost
    obtain ⟨p9, hpost⟩ := (Assn.iSup_apply _ _ _).mp hpost
    obtain ⟨p10, hpost⟩ := (Assn.iSup_apply _ _ _).mp hpost
    obtain ⟨p11, hpost⟩ := (Assn.iSup_apply _ _ _).mp hpost
    obtain ⟨p12, hpost⟩ := (Assn.iSup_apply _ _ _).mp hpost
    obtain ⟨p13, hpost⟩ := (Assn.iSup_apply _ _ _).mp hpost
    obtain ⟨p14, hpost⟩ := (Assn.iSup_apply _ _ _).mp hpost
    simp only [mul_assoc] at hpost
    obtain ⟨⟨hargs, hret⟩, hh⟩ := Assn.pure_mul_apply.mp hpost
    have hEq := hargs
    rw [hargsY] at hEq
    simp only [List.cons.injEq] at hEq
    rcases hEq with ⟨rfl, _, rfl, _, _, _, _, _, _, _, _, rfl, rfl,
      rfl, rfl, _, rfl, rfl, _, rfl, rfl, _, rfl, rfl, rfl, _, _, rfl, _⟩
    refine Assn.le_mul_gc _ _ _ ?_
    simp only [mul_assoc, List.map_cons, List.map_nil]
    exact Assn.pure_mul_apply.mpr ⟨⟨hargsY, hret⟩, hh⟩

private lemma paste_mapTabs_eq (x : LhRunHostPasteIn) :
    x.mapTabs = Assn.list x.pB x.B.encode *
      lhRunPieceMapsAssn [x.pEncA, x.pEncRA, x.pEncRB, x.pEncN] x.pcs := by
  unfold LhRunHostPasteIn.mapTabs LhRunHostPasteIn.pcs
  simp only [lhRunPieceMapsAssn, mul_assoc]
  rw [show Assn.emp = 1 from rfl, mul_one]

private lemma paste_scr_bounds {pScr w : ℕ} (h : pScr + 12 < 2 ^ w) (hw32 : 32 < 2 ^ w) :
    9 < 2 ^ w ∧ 1 < 2 ^ w ∧
    pScr + 4 < 2 ^ w ∧ pScr + 8 < 2 ^ w ∧
    pScr + 4 + 4 < 2 ^ w ∧ pScr + 8 + 4 < 2 ^ w := by
  wr_omega

attribute [local irreducible] LhRunHostPasteIn.flagTabs LhRunHostPasteIn.mapTabs
  LhRunHostPasteIn.pcs letterPasteRingDet lhRunPasteRingSpace lhRunPasteTotF

public section

set_option maxHeartbeats 400000 in
/-- Verification of `lhRunHostPaste`. -/
theorem lhRunHostPaste_meets {w : ℕ} {p : Program}
    {fn hostFlagsP initTrackP pasteRingP : ℕ}
    (hp : p.procs[fn]? = some (lhRunHostPaste hostFlagsP initTrackP pasteRingP))
    (hFlags : Meets w p hostFlagsP ((lhHostFlagsSpec w).withCost fun x _ =>
      lhHostFlagsCost x.XbA.length x.XbB.length x.nearM.F))
    (hInit : Meets w p initTrackP ((lhRunHostInitTrackSpec w).withCost fun x _ =>
      lhRunHostInitTrackCost x))
    (hPaste : Meets w p pasteRingP ((lhRunPasteRingSpec w).withCost fun x _ =>
      lhRunPasteRingCost x)) :
    Meets w p fn ((lhRunHostPasteSpec w).withCost fun x _ => lhRunHostPasteCost x) := by
  have hF' := lhHostFlags_direct hFlags
  clear hFlags
  sep_enter x with hOk
  rcases hOk with ⟨hw4, hsa1, hc0, hsb1, hc2, hoL, hsR1, ho89, ho9F,
    hcA, hcRA, hcRB, hcN, hRingV, hBF32,
    hpXbA, hpXbB, hpFl, hpOf, hpAT0, hpAT1, hpEA, hpRAT0, hpRAT1, hpERA,
    hpRBT0, hpRBT1, hpERB, hpNT0, hpNT1, hpNL, hpEN,
    hpB, hpTr, hhp0, hpOut, hpScr, htotF,
    hw4W, hsa1W, hsb1W, hc0W, hc1W, hc2W, hc4W, hnxW, hw32⟩
  obtain ⟨hw9, hw1, hpS4, hpS8, hpS44, hpS84⟩ := paste_scr_bounds hpScr hw32
  wr_set f := x.flags
  wr_set slots : List (List ℕ) :=
    [List.range f.farA.F, List.range f.farRA.F, List.range f.farRB.F, List.range f.nearM.F]
  wr_set ptrs : List ℕ := [x.pEncA, x.pEncRA, x.pEncRB, x.pEncN]
  have hpcsL : x.pcs.length = 4 := by unfold LhRunHostPasteIn.pcs; rfl
  have hpcsQ : x.pcs.map (fun pc => pc.1) = [0, 2, 10, 32] := by
    unfold LhRunHostPasteIn.pcs; rfl
  have hpcB : ∀ pc ∈ x.pcs, pc.1 ≤ x.B.F := by
    unfold LhRunHostPasteIn.pcs; intro pc hpc
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hpc
    rcases hpc with rfl | rfl | rfl | rfl <;> wr_omega
  have hslotsB : ∀ i (hi : i < x.pcs.length), ∀ z ∈ slots.getD i [], z ≤ (x.pcs[i]'hi).2.1.F := by
    intro i hi z hz
    have hi4 : i < 4 := by wr_omega
    have h4 : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by wr_omega
    rcases h4 with rfl | rfl | rfl | rfl <;>
      · unfold LhRunHostPasteIn.pcs; simp only [slots, List.getD_eq_getElem?_getD,
          List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some,
          List.mem_range] at hz; simp [f] at hz ⊢; wr_omega
  have hptrsB : ∀ i (hi : i < x.pcs.length),
      ptrs.getD i 0 + 1 + 4 * (x.pcs[i]'hi).2.1.F < 2 ^ w := by
    intro i hi
    have hi4 : i < 4 := by wr_omega
    have h4 : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by wr_omega
    rcases h4 with rfl | rfl | rfl | rfl <;>
      · unfold LhRunHostPasteIn.pcs; simpa [ptrs]
  have hTrLen : lhRunPasteTrackLen x.pcs [] slots = x.trackLen := by
    simp only [lhRunPasteTrackLen, hpcsL, slots, List.length_nil, Nat.add_zero,
      List.flatten_cons, List.flatten_nil, List.append_nil, List.length_append, List.length_range,
      LhRunHostPasteIn.trackLen, f]
    wr_omega
  have hSpEq : lhRunPasteRingSpace x.B x.pcs = lhRunHostPasteSpace x := rfl
  have hLensEq : slots.map List.length = [f.farA.F, f.farRA.F, f.farRB.F, f.nearM.F] := by
    simp [slots]
  let inInit : LhRunHostInitTrackIn := ⟨x.pTrack, f.farA.F, f.farRA.F, f.farRB.F, f.nearM.F⟩
  let inRing : LhRunPasteRingInput := ⟨x.B, x.pcs, [], slots, ptrs, x.rem⟩
  dsimp only [lhRunHostPasteCost]
  sep_apply paste_scr_split x.pScr
  sep_step; sep_step; sep_step
  subst pXs pLens
  sep_step from x
  sep_step; sep_step; sep_step; sep_step
  sep_step; sep_step; sep_step; sep_step
  have hpInitTr : inInit.pTrack + (4 + inInit.fA + inInit.fRA + inInit.fRB + inInit.fN) < 2 ^ w := hpTr
  sep_apply (show Assn.free x.pTrack x.trackLen =
      Assn.free inInit.pTrack (4 + inInit.fA + inInit.fRA + inInit.fRB + inInit.fN) from rfl)
  sep_step from inInit
  sep_apply paste_mapTabs_eq x
  dsimp only [List.set]
  rw [← hLensEq]
  have hTrPre : [0, 2, 10, 32] ++ slots.flatten =
      (x.pcs.map fun pc => pc.1) ++ [] ++ slots.flatten := by
    rw [hpcsQ, List.append_nil]
  rw [hTrPre]
  have hPosRing : 0 < inRing.pcs.length := by rw [show inRing.pcs.length = 4 from hpcsL]; wr_omega
  have hSlLRing : inRing.slots.length = inRing.pcs.length := by
    rw [show inRing.pcs.length = 4 from hpcsL]; rfl
  have hPtLRing : inRing.piecePtrs.length = inRing.pcs.length := by
    rw [show inRing.pcs.length = 4 from hpcsL]; rfl
  have hExRing : ∀ z ∈ inRing.extras, z ≤ inRing.B.F := by simp [inRing]
  have hpS0L : x.pScr + inRing.pcs.length < 2 ^ w := by
    rw [show inRing.pcs.length = 4 from hpcsL]; exact hpS4
  have hpS4L : x.pScr + 4 + inRing.pcs.length < 2 ^ w := by
    rw [show inRing.pcs.length = 4 from hpcsL]; exact hpS44
  have hpS8L : x.pScr + 8 + inRing.pcs.length < 2 ^ w := by
    rw [show inRing.pcs.length = 4 from hpcsL]; exact hpS84
  have hpTrRing : x.pTrack + lhRunPasteTrackLen inRing.pcs inRing.extras inRing.slots < 2 ^ w := by
    rw [show lhRunPasteTrackLen inRing.pcs inRing.extras inRing.slots = x.trackLen from hTrLen]
    exact hpTr
  have hhpRing : x.hp0 + lhRunPasteRingSpace inRing.B inRing.pcs + inRing.rem < 2 ^ w := hhp0
  sep_apply (show Assn.free x.hp0 (lhRunHostPasteSpace x + x.rem) =
      Assn.free x.hp0 (lhRunPasteRingSpace inRing.B inRing.pcs + inRing.rem) from rfl)
  sep_step from inRing
  have hhpOut_le : hpOut_1 ≤ x.hp0 + lhRunHostPasteSpace x := by assumption
  sep_apply (paste_mapTabs_eq x).symm
  have hBufEq : lhRunPasteTrackBuf x.B x.pcs [] slots x.pcs.length =
      [(letterPasteRingDet x.B x.pcs).2.1 0, (letterPasteRingDet x.B x.pcs).2.1 2,
       (letterPasteRingDet x.B x.pcs).2.1 10, (letterPasteRingDet x.B x.pcs).2.1 32] ++
      (List.range f.farA.F).map ((letterPasteRingDet x.B x.pcs).2.2.getD 0 id) ++
      (List.range f.farRA.F).map ((letterPasteRingDet x.B x.pcs).2.2.getD 1 id) ++
      (List.range f.farRB.F).map ((letterPasteRingDet x.B x.pcs).2.2.getD 2 id) ++
      (List.range f.nearM.F).map ((letterPasteRingDet x.B x.pcs).2.2.getD 3 id) := by
    rw [hpcsL]
    unfold LhRunHostPasteIn.pcs
    exact trackBuf_four x.B _ _ _ _ _ _ _ _ _ _ _ _
  rw [hBufEq]
  sep_apply paste_track_split x.pTrack
    [(letterPasteRingDet x.B x.pcs).2.1 0, (letterPasteRingDet x.B x.pcs).2.1 2,
     (letterPasteRingDet x.B x.pcs).2.1 10, (letterPasteRingDet x.B x.pcs).2.1 32]
    ((List.range f.farA.F).map ((letterPasteRingDet x.B x.pcs).2.2.getD 0 id))
    ((List.range f.farRA.F).map ((letterPasteRingDet x.B x.pcs).2.2.getD 1 id))
    ((List.range f.farRB.F).map ((letterPasteRingDet x.B x.pcs).2.2.getD 2 id))
    ((List.range f.nearM.F).map ((letterPasteRingDet x.B x.pcs).2.2.getD 3 id)) rfl
  simp only [List.length_map, List.length_range]
  sep_apply (Assn.list_le_block (a := x.pScr) (l := ptrs) (n := 4) rfl)
  sep_apply (Assn.list_le_block (a := x.pScr + 4) (l := x.pcs.map fun pc => pc.2.2) (n := 4)
    (by rw [List.length_map, hpcsL]))
  sep_apply (Assn.list_le_block (a := x.pScr + 8) (l := slots.map List.length) (n := 4) rfl)
  sep_apply paste_scr_merge x.pScr
  dsimp only [lhRunHostPasteSpec, lhRunPasteRingCost, inRing, inInit, Spec.withCost]
  rw [hpcsL, hTrLen]
  sep_run
  dsimp only [f]; wr_omega

end

end MinorDecomp
