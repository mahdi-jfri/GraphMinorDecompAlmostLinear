/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MinorDecomp.Nest.BandAlgoLetterHandleRunSphereSkelA
public import MinorDecomp.Nest.BandAlgoLetterHandleRunSphereSkelB
import WordRAM.Sep.Tactic
import MinorDecomp.Wram.FastArithHook

/-!
# Stage (d), Part 1d: Composed Sphere Skeleton + 8-Piece Paste (`lhRunSphereSkelPaste`)

Composes `lhRunSphereSkelA` and `lhRunSphereSkelB` (2 calls) to construct `sp.A_sph.encode`,
`sp.fOpen`, `sp.fOut`, and the 8 lifted source-flag arrays `pLifted[0..7]` on the bump heap,
writing `[pSphEnc, fOpen, fOut, pLifted]` to `pOut[0..3]`.
-/

namespace MinorDecomp

open WordRAM WordRAM.Sep WordRAM.Std MinorDecomp.Nest MinorDecomp.Wall MinorDecomp.Wram

@[expose] public section

/-- Input index for `lhRunSphereSkelPaste`. -/
structure LhRunSphSkelInput where
  corners : List ℕ
  edges : List (List ℕ)
  pcs : List (ℕ × NodeMap × ℕ)
  slots : List (List ℕ)
  srcFA : ℕ
  srcFR0 : ℕ
  srcFR1 : ℕ
  piecePtrs : List ℕ
  otnPtrs : List ℕ
  rem : ℕ

/-- Bump space upper bound for `lhRunSphereSkelPaste`. -/
def lhRunSphSkelSpace (x : LhRunSphSkelInput) : ℕ :=
  let B := lhRunSphSkelMap x.corners x.edges
  1 + lhRunSphSkelASpace x.edges.flatten.length +
    lhRunSphSkelBSpace B x.pcs x.srcFA x.srcFR0 x.srcFR1

/-- Linear cost bound for `lhRunSphereSkelPaste`. -/
def lhRunSphSkelCost (x : LhRunSphSkelInput) : ℕ :=
  let B := lhRunSphSkelMap x.corners x.edges
  lhRunSphSkelACost x.edges.flatten.length +
    lhRunSphSkelBCost B x.pcs x.srcFA x.srcFR0 x.srcFR1 + 600

/-- Precondition bundle for `lhRunSphereSkelPaste`. -/
structure LhRunSphSkelValid (w : ℕ) (x : LhRunSphSkelInput)
    (pCorners pOffs pFlat pPieces pXs pOtns hp pOut : ℕ) : Prop where
  hC16 : x.corners.length = 16
  hE24 : x.edges.length = 24
  hCLt : ∀ c ∈ x.corners, c + 1 < 2 ^ w
  hELt : ∀ u ∈ x.edges.flatten, u + 1 < 2 ^ w
  hpC : pCorners + 16 < 2 ^ w
  hpO : pOffs + 25 < 2 ^ w
  hpFl : pFlat + x.edges.flatten.length < 2 ^ w
  hP8 : x.pcs.length = 8
  hS8 : x.slots.length = 8
  hPP8 : x.piecePtrs.length = 8
  hOP8 : x.otnPtrs.length = 8
  hPcsFst : x.pcs.map Prod.fst = [2, 6, 10, 14, 18, 22, 26, 30]
  hSlotLens : x.slots.map List.length = [x.srcFA, x.srcFR1, x.srcFA, x.srcFR0,
    x.srcFA, x.srcFR1, x.srcFA, x.srcFR0]
  hPasteVal : LhRunPasteRingValid (lhRunSphSkelMap x.corners x.edges) x.pcs
  hSlotLe : ∀ i (hi : i < 8), ∀ z ∈ x.slots.getD i [], z ≤ (x.pcs[i]'(by wr_omega)).2.1.F
  hPPFit : ∀ i (hi : i < 8), x.piecePtrs.getD i 0 + 1 + 4 * (x.pcs[i]'(by wr_omega)).2.1.F < 2 ^ w
  hOFit : ∀ i < 8, x.otnPtrs.getD i 0 + (x.slots.getD i []).length < 2 ^ w
  hpP : pPieces + 8 < 2 ^ w
  hpX : pXs + 8 < 2 ^ w
  hpOt : pOtns + 8 < 2 ^ w
  hhpFit : hp + lhRunSphSkelSpace x + x.rem < 2 ^ w
  hpOut : pOut + 4 < 2 ^ w
  hTotFit : 2 * lhRunPasteTotF (lhRunSphSkelMap x.corners x.edges) x.pcs + 2 < 2 ^ w
  hw128 : 128 < 2 ^ w

/-- Build the cycle-8 skeleton and paste all 8 pieces, writing `[pSphEnc, fOpen, fOut, pLifted]`
at `pOut[0..3]` and returning the updated bump pointer `hp3`. -/
wram_def lhRunSphereSkelPaste (skelAP skelBP : ℕ)
    (pCorners, pOffs, pFlat, flatLen, pPieces, pXs, pOtns, srcFA, srcFR0, srcFR1, hp, pOut) {
  pSkelOut := hp
  hp1 := pSkelOut + 1
  hp2 := skelAP(pCorners, pOffs, pFlat, flatLen, hp1, pSkelOut)
  pSkelEnc := mem[pSkelOut]
  hp3 := skelBP(pSkelEnc, pPieces, pXs, pOtns, srcFA, srcFR0, srcFR1, hp2, pOut)
  return hp3
}

/-- Specification of `lhRunSphereSkelPaste`. -/
def lhRunSphereSkelPasteSpec (w : ℕ) : Spec LhRunSphSkelInput where
  pre := fun x args =>
    ⨆ (pCorners : ℕ) (pOffs : ℕ) (pFlat : ℕ) (pPieces : ℕ) (pXs : ℕ) (pOtns : ℕ)
      (hp : ℕ) (pOut : ℕ),
      let space := lhRunSphSkelSpace x
      ⌜args = [pCorners, pOffs, pFlat, x.edges.flatten.length,
          pPieces, pXs, pOtns, x.srcFA, x.srcFR0, x.srcFR1, hp, pOut] ∧
        LhRunSphSkelValid w x pCorners pOffs pFlat pPieces pXs pOtns hp pOut⌝ *
      Assn.list pCorners x.corners *
      Assn.list pOffs (csrListOffs x.edges) *
      Assn.list pFlat x.edges.flatten *
      lhRunPieceMapsAssn x.piecePtrs x.pcs *
      Assn.list pPieces x.piecePtrs *
      Assn.list pXs (x.pcs.map fun pc => pc.2.2) *
      Assn.list pOtns x.otnPtrs *
      lhRunListArrAssn x.otnPtrs x.slots *
      Assn.free hp (space + x.rem) *
      Assn.free pOut 4
  post := fun x args ret =>
    ⨆ (pCorners : ℕ) (pOffs : ℕ) (pFlat : ℕ) (pPieces : ℕ) (pXs : ℕ) (pOtns : ℕ)
      (hp : ℕ) (pOut : ℕ) (pSphEnc : ℕ) (pasteJunk : Assn),
      let B := lhRunSphSkelMap x.corners x.edges
      let res := letterPasteRingDet B x.pcs
      let hp2 := hp + 1 + lhRunSphSkelASpace x.edges.flatten.length
      let totSlots := 4 * x.srcFA + 2 * x.srcFR0 + 2 * x.srcFR1
      let space := lhRunSphSkelSpace x
      let liftedPtrs := (List.range 8).map fun j => hp2 + 26 + (x.slots.take j).flatten.length
      let lifted := (List.range 8).map fun j => (x.slots.getD j []).map (res.2.2.getD j id)
      ⌜args = [pCorners, pOffs, pFlat, x.edges.flatten.length,
          pPieces, pXs, pOtns, x.srcFA, x.srcFR0, x.srcFR1, hp, pOut] ∧
        hp ≤ ret ∧ ret ≤ hp + space ∧
        pSphEnc + res.1.encode.length ≤ ret ∧
        hp2 + 16 ≤ ret ∧
        (∀ j < 8, liftedPtrs.getD j 0 + (x.slots.getD j []).length ≤ ret) ∧
        Assn.list pSphEnc res.1.encode *
          Assn.list (hp2 + 8) liftedPtrs *
          lhRunListArrAssn liftedPtrs lifted *
          (Assn.block hp (hp2 - hp + 8) * Assn.block (hp2 + 16) 10 *
            Assn.block (hp2 + 26 + totSlots) 1 * pasteJunk) ≤ Assn.block hp (ret - hp)⌝ *
      Assn.list pCorners x.corners *
      Assn.list pOffs (csrListOffs x.edges) *
      Assn.list pFlat x.edges.flatten *
      lhRunPieceMapsAssn x.piecePtrs x.pcs *
      Assn.list pPieces x.piecePtrs *
      Assn.list pXs (x.pcs.map fun pc => pc.2.2) *
      Assn.list pOtns x.otnPtrs *
      lhRunListArrAssn x.otnPtrs x.slots *
      Assn.list pSphEnc res.1.encode *
      Assn.list (hp2 + 8) liftedPtrs *
      lhRunListArrAssn liftedPtrs lifted *
      Assn.block hp (hp2 - hp + 8) *
      Assn.block (hp2 + 16) 10 *
      Assn.block (hp2 + 26 + totSlots) 1 *
      Assn.free ret (hp + space + x.rem - ret) *
      Assn.list pOut [pSphEnc, res.2.1 0, res.2.1 32, hp2 + 8] *
      pasteJunk

end

set_option maxHeartbeats 600000 in
/-- Verification of `lhRunSphereSkelPaste`. -/
public theorem lhRunSphereSkelPaste_meets {w : ℕ} {p : Program} {fn skelAP skelBP : ℕ}
    (hfn : p.procs[fn]? = some (lhRunSphereSkelPaste skelAP skelBP))
    (hA : Meets w p skelAP ((lhRunSphereSkelASpec w).withCost fun x _ =>
      lhRunSphSkelACost x.edges.flatten.length))
    (hB : Meets w p skelBP ((lhRunSphereSkelBSpec w).withCost fun x _ =>
      lhRunSphSkelBCost x.B x.pcs x.srcFA x.srcFR0 x.srcFR1)) :
    Meets w p fn ((lhRunSphereSkelPasteSpec w).withCost fun x _ => lhRunSphSkelCost x) := by
  sep_enter x with hVal
  rcases x with ⟨corners, edges, pcs, slots, srcFA, srcFR0, srcFR1, piecePtrs, otnPtrs, rem⟩
  obtain ⟨hC16, hE24, hCLt, hELt, hpC, hpO, hpFl, hP8, hS8, hPP8, hOP8, hPcsFst, hSlotLens,
    hPasteVal, hSlotLe, hPPFit, hOFit, hpP, hpX, hpOt, hhpFit, hpOut, hTotFit, hw128⟩ := hVal
  dsimp only [lhRunSphSkelCost, lhRunSphSkelSpace] at *
  wr_set B := lhRunSphSkelMap corners edges
  wr_set spA := lhRunSphSkelASpace edges.flatten.length
  wr_set spB := lhRunSphSkelBSpace B pcs srcFA srcFR0 srcFR1
  wr_set space := 1 + spA + spB
  have hBF : B.F = 96 + 4 * edges.flatten.length := lhRunSphSkelMap_F corners edges hE24
  have hspSplit : Assn.free hp (space + rem) =
      Assn.free hp 1 * Assn.free (hp + 1) (spA + (spB + rem)) := by
    calc Assn.free hp (space + rem)
        = Assn.free hp (1 + (spA + (spB + rem))) := by congr 1; dsimp only [space]; wr_omega
      _ = Assn.free hp 1 * Assn.free (hp + 1) (spA + (spB + rem)) := lhRunSph_free_peel hp 1 _
  sep_apply hspSplit
  sep_step; sep_step
  have hAVal : LhRunSphSkelAValid w ⟨corners, edges, spB + rem⟩ pCorners pOffs pFlat (hp + 1) hp :=
    ⟨hC16, hE24, hCLt, hELt, hpC, hpO, hpFl, by dsimp only [space, spA, spB] at hhpFit ⊢; wr_omega,
     by dsimp only [space, spA, spB] at hhpFit; wr_omega, hw128⟩
  sep_step from (⟨corners, edges, spB + rem⟩ : LhRunSphSkelAInput)
  have hhp2Eq : hp2 = hp + 1 + spA := by dsimp only [spA]; exact hhp2
  have hpSkelLo : hp + 1 ≤ pSkelEnc := h_1
  have hpSkelEnd : pSkelEnc + B.encode.length = hp2 := by
    rw [hhp2Eq]; exact h_2
  have hABlk : Assn.block (hp + 1) (pSkelEnc - (hp + 1)) * Assn.list pSkelEnc B.encode ≤
      Assn.block (hp + 1) (hp2 - (hp + 1)) := by
    rw [hhp2Eq]; exact h_3
  sep_step
  have hpSkelEq : pSkelEnc_1 = pSkelEnc := by simpa using hpSkelEnc_1
  rw [hpSkelEq] at *
  have hBFit : pSkelEnc + 1 + 4 * B.F < 2 ^ w := by
    have hel : B.encode.length = 1 + 4 * B.F := nodeMap_encode_length B
    dsimp only [space, spA, spB] at hhpFit; wr_omega
  have hB32 : 32 ≤ B.F := by rw [hBF]; wr_omega
  have hBVal : LhRunSphSkelBValid w
      ⟨B, pcs, slots, srcFA, srcFR0, srcFR1, piecePtrs, otnPtrs, rem⟩
      pSkelEnc pPieces pXs pOtns hp2 pOut :=
    ⟨hP8, hS8, hPP8, hOP8, hPcsFst, hSlotLens, hPasteVal, hB32,
     hSlotLe, hPPFit, hOFit, hBFit, hpP, hpX, hpOt,
     by dsimp only [space, spA, spB] at hhpFit ⊢; wr_omega, hpOut, hTotFit, by wr_omega⟩
  sep_step from (⟨B, pcs, slots, srcFA, srcFR0, srcFR1, piecePtrs, otnPtrs, rem⟩ : LhRunSphSkelBInput)
  wr_set res := letterPasteRingDet B pcs
  wr_set totSlots := 4 * srcFA + 2 * srcFR0 + 2 * srcFR1
  wr_set lifted := (List.range 8).map fun j => (slots.getD j []).map (res.2.2.getD j id)
  wr_set liftedPtrs := (List.range 8).map fun j => hp2 + 26 + (slots.take j).flatten.length
  have hhp3Lo : hp2 ≤ hp3 := by assumption
  have hhp3Hi : hp3 ≤ hp2 + spB := by assumption
  have hBBlk : Assn.list pSphEnc res.1.encode * Assn.list (hp2 + 8) liftedPtrs *
      lhRunListArrAssn liftedPtrs lifted *
      (Assn.block hp2 8 * Assn.block (hp2 + 16) 10 * Assn.block (hp2 + 26 + totSlots) 1 *
        pasteJunk) ≤ Assn.block hp2 (hp3 - hp2) := by assumption
  have hPreCollapse : Assn.list hp [pSkelEnc] *
      Assn.block (hp + 1) (pSkelEnc - (hp + 1)) * Assn.list pSkelEnc B.encode *
      Assn.block hp2 8 ≤ Assn.block hp (hp2 - hp + 8) := by
    have h0 : Assn.list hp [pSkelEnc] ≤ Assn.block hp 1 := Assn.list_le_block rfl
    have hall : Assn.block hp 1 * Assn.block (hp + 1) (hp2 - (hp + 1)) * Assn.block hp2 8 =
        Assn.block hp (hp2 - hp + 8) := by
      rw [lhRunSph_block_add_eq (by wr_omega), lhRunSph_block_add_eq (by wr_omega)]
      congr 1; wr_omega
    rw [← hall]
    calc _ = Assn.list hp [pSkelEnc] *
          (Assn.block (hp + 1) (pSkelEnc - (hp + 1)) * Assn.list pSkelEnc B.encode) *
          Assn.block hp2 8 := by ac_rfl
      _ ≤ _ := by gcongr
  have hFullBlk : Assn.list pSphEnc res.1.encode * Assn.list (hp2 + 8) liftedPtrs *
      lhRunListArrAssn liftedPtrs lifted *
      (Assn.block hp (hp2 - hp + 8) * Assn.block (hp2 + 16) 10 *
        Assn.block (hp2 + 26 + totSlots) 1 * pasteJunk) ≤ Assn.block hp (hp3 - hp) := by
    have hsp : Assn.block hp (hp2 - hp + 8) = Assn.block hp (hp2 - hp) * Assn.block hp2 8 :=
      (lhRunSph_block_add_eq (by wr_omega)).symm
    have hcomb : Assn.block hp (hp2 - hp) * Assn.block hp2 (hp3 - hp2) = Assn.block hp (hp3 - hp) := by
      rw [lhRunSph_block_add_eq (by wr_omega)]; congr 1; wr_omega
    rw [hsp, ← hcomb]
    calc _ = Assn.block hp (hp2 - hp) *
          (Assn.list pSphEnc res.1.encode * Assn.list (hp2 + 8) liftedPtrs *
            lhRunListArrAssn liftedPtrs lifted *
            (Assn.block hp2 8 * Assn.block (hp2 + 16) 10 *
              Assn.block (hp2 + 26 + totSlots) 1 * pasteJunk)) := by ac_rfl
      _ ≤ _ := by gcongr
  have hRemEq : hp2 + spB + rem - hp3 =
      hp + lhRunSphSkelSpace ⟨corners, edges, pcs, slots, srcFA, srcFR0, srcFR1,
        piecePtrs, otnPtrs, rem⟩ + rem - hp3 := by
    dsimp only [lhRunSphSkelSpace, spA, spB, B]; wr_omega
  sep_apply hPreCollapse
  sep_apply (show Assn.free hp3 (hp2 + spB + rem - hp3) =
      Assn.free hp3 (hp + lhRunSphSkelSpace ⟨corners, edges, pcs, slots, srcFA, srcFR0, srcFR1,
        piecePtrs, otnPtrs, rem⟩ + rem - hp3) by rw [hRemEq])
  have hhp2Sub : hp2 = hp + 1 + lhRunSphSkelASpace edges.flatten.length := hhp2Eq
  rw [hhp2Sub] at hFullBlk hhp3Lo hhp3Hi
  sep_apply (show Assn.list (hp2 + 8) liftedPtrs =
      Assn.list (hp + 1 + lhRunSphSkelASpace edges.flatten.length + 8)
        ((List.range 8).map fun j => hp + 1 + lhRunSphSkelASpace edges.flatten.length + 26 +
          (slots.take j).flatten.length) by
    dsimp only [liftedPtrs]; rw [hhp2Sub])
  sep_apply (show lhRunListArrAssn liftedPtrs lifted =
      lhRunListArrAssn
        ((List.range 8).map fun j => hp + 1 + lhRunSphSkelASpace edges.flatten.length + 26 +
          (slots.take j).flatten.length) lifted by
    dsimp only [liftedPtrs]; rw [hhp2Sub])
  sep_apply (show Assn.block hp (hp2 - hp + 8) =
      Assn.block hp (hp + 1 + lhRunSphSkelASpace edges.flatten.length - hp + 8) by rw [hhp2Sub])
  sep_apply (show Assn.block (hp2 + 16) 10 =
      Assn.block (hp + 1 + lhRunSphSkelASpace edges.flatten.length + 16) 10 by rw [hhp2Sub])
  sep_apply (show Assn.block (hp2 + 26 + totSlots) 1 =
      Assn.block (hp + 1 + lhRunSphSkelASpace edges.flatten.length + 26 + totSlots) 1 by
    rw [hhp2Sub])
  sep_apply (show Assn.list pOut [pSphEnc, res.2.1 0, res.2.1 32, hp2 + 8] =
      Assn.list pOut [pSphEnc, res.2.1 0, res.2.1 32,
        hp + 1 + lhRunSphSkelASpace edges.flatten.length + 8] by rw [hhp2Sub])
  sep_step
  dsimp only [lhRunSphSkelSpace, spA, spB, space, B] at *; wr_omega

end MinorDecomp
