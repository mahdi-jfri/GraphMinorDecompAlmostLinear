/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MinorDecomp.Nest.BandAlgoLetterHandleRunSpherePack
public import MinorDecomp.Nest.BandAlgoLetterHandleRunSpherePaste
import WordRAM.Sep.Tactic
import MinorDecomp.Wram.FastArithHook

/-!
# Stage (d), Part 1c: 8-Piece Sphere Paste Driver (`lhRunSphereSkelB`)

Second half of `lhRunSphereSkelPaste` (2 calls):
1. `lhRunPackSphTrack` fills `pLens`, `pLifted`, and the initial `pTrack` buffer on the bump heap,
2. `lhRunPasteRing` executes all 8 simple-face pastes (`letterPasteRingDet B pcs`) and remaps
   `pTrack` in place, then writes `[pSphEnc, fOpen, fOut, pLifted]` to `pOut[0..3]`.
-/

namespace MinorDecomp

open WordRAM WordRAM.Sep WordRAM.Std MinorDecomp.Nest MinorDecomp.Wall MinorDecomp.Wram

@[expose] public section

/-- Input index for `lhRunSphereSkelB`. -/
structure LhRunSphSkelBInput where
  B : NodeMap
  pcs : List (ℕ × NodeMap × ℕ)
  slots : List (List ℕ)
  srcFA : ℕ
  srcFR0 : ℕ
  srcFR1 : ℕ
  piecePtrs : List ℕ
  otnPtrs : List ℕ
  rem : ℕ

/-- Bump space upper bound for `lhRunSphereSkelB`. -/
def lhRunSphSkelBSpace (B : NodeMap) (pcs : List (ℕ × NodeMap × ℕ))
    (srcFA srcFR0 srcFR1 : ℕ) : ℕ :=
  27 + (4 * srcFA + 2 * srcFR0 + 2 * srcFR1) + lhRunPasteRingSpace B pcs

/-- Linear cost bound for `lhRunSphereSkelB`. -/
def lhRunSphSkelBCost (B : NodeMap) (pcs : List (ℕ × NodeMap × ℕ))
    (srcFA srcFR0 srcFR1 : ℕ) : ℕ :=
  lhRunPackSphTrackCost srcFA srcFR0 srcFR1 +
  8 * (700 * lhRunPasteTotF B pcs +
    120 * (10 + (4 * srcFA + 2 * srcFR0 + 2 * srcFR1)) + 1120) + 800

/-- Precondition bundle for `lhRunSphereSkelB`. -/
structure LhRunSphSkelBValid (w : ℕ) (x : LhRunSphSkelBInput)
    (pSkelEnc pPieces pSides pOtns hp pOut : ℕ) : Prop where
  hP8 : x.pcs.length = 8
  hS8 : x.slots.length = 8
  hPP8 : x.piecePtrs.length = 8
  hOP8 : x.otnPtrs.length = 8
  hPcsFst : x.pcs.map Prod.fst = [2, 6, 10, 14, 18, 22, 26, 30]
  hSlotLens : x.slots.map List.length = [x.srcFA, x.srcFR1, x.srcFA, x.srcFR0,
    x.srcFA, x.srcFR1, x.srcFA, x.srcFR0]
  hPasteVal : LhRunPasteRingValid x.B x.pcs
  hB32 : 32 ≤ x.B.F
  hSlotLe : ∀ i (hi : i < 8), ∀ z ∈ x.slots.getD i [], z ≤ (x.pcs[i]'(by wr_omega)).2.1.F
  hPPFit : ∀ i (hi : i < 8), x.piecePtrs.getD i 0 + 1 + 4 * (x.pcs[i]'(by wr_omega)).2.1.F < 2 ^ w
  hOFit : ∀ i < 8, x.otnPtrs.getD i 0 + (x.slots.getD i []).length < 2 ^ w
  hBFit : pSkelEnc + 1 + 4 * x.B.F < 2 ^ w
  hpP : pPieces + 8 < 2 ^ w
  hpS : pSides + 8 < 2 ^ w
  hpO : pOtns + 8 < 2 ^ w
  hhpFit : hp + lhRunSphSkelBSpace x.B x.pcs x.srcFA x.srcFR0 x.srcFR1 + x.rem < 2 ^ w
  hpOut : pOut + 4 < 2 ^ w
  hTotFit : 2 * lhRunPasteTotF x.B x.pcs + 2 < 2 ^ w
  hw32 : 32 < 2 ^ w

/-- Pack the 8-piece tracking buffer and run `lhRunPasteRing`, storing
`[pSphEnc, fOpen, fOut, pLifted]` at `pOut[0..3]`. -/
wram_def lhRunSphereSkelB (packP pasteRingP : ℕ)
    (pSkelEnc, pPieces, pSides, pOtns, srcFA, srcFR0, srcFR1, hp, pOut) {
  totSlots := 4 * srcFA + 2 * srcFR0 + 2 * srcFR1
  pLens := hp
  pLifted := pLens + 8
  pTrack := pLifted + 8
  pOutPtr := pTrack + 10 + totSlots
  hp1 := pOutPtr + 1
  d0 := packP(pOtns, srcFA, srcFR0, srcFR1, pLens, pLifted, pTrack)
  hp2 := pasteRingP(pSkelEnc, 8, pPieces, pSides, pLens, 2, pTrack, hp1, pOutPtr)
  pSphEnc := mem[pOutPtr]
  fOpen := mem[pTrack + 8]
  fOut := mem[pTrack + 9]
  mem[pOut + 0] := pSphEnc
  mem[pOut + 1] := fOpen
  mem[pOut + 2] := fOut
  mem[pOut + 3] := pLifted
  return hp2
}

/-- Specification of `lhRunSphereSkelB`. -/
def lhRunSphereSkelBSpec (w : ℕ) : Spec LhRunSphSkelBInput where
  pre := fun x args =>
    ⨆ (pSkelEnc : ℕ) (pPieces : ℕ) (pSides : ℕ) (pOtns : ℕ) (hp : ℕ) (pOut : ℕ),
      let space := lhRunSphSkelBSpace x.B x.pcs x.srcFA x.srcFR0 x.srcFR1
      ⌜args = [pSkelEnc, pPieces, pSides, pOtns, x.srcFA, x.srcFR0, x.srcFR1, hp, pOut] ∧
        LhRunSphSkelBValid w x pSkelEnc pPieces pSides pOtns hp pOut⌝ *
      Assn.list pSkelEnc x.B.encode *
      lhRunPieceMapsAssn x.piecePtrs x.pcs *
      Assn.list pPieces x.piecePtrs *
      Assn.list pSides (x.pcs.map fun pc => pc.2.2) *
      Assn.list pOtns x.otnPtrs *
      lhRunListArrAssn x.otnPtrs x.slots *
      Assn.free hp (space + x.rem) *
      Assn.free pOut 4
  post := fun x args ret =>
    ⨆ (pSkelEnc : ℕ) (pPieces : ℕ) (pSides : ℕ) (pOtns : ℕ) (hp : ℕ) (pOut : ℕ)
      (pSphEnc : ℕ) (pasteJunk : Assn),
      let res := letterPasteRingDet x.B x.pcs
      let totSlots := 4 * x.srcFA + 2 * x.srcFR0 + 2 * x.srcFR1
      let space := lhRunSphSkelBSpace x.B x.pcs x.srcFA x.srcFR0 x.srcFR1
      let liftedPtrs := (List.range 8).map fun j => hp + 26 + (x.slots.take j).flatten.length
      let lifted := (List.range 8).map fun j => (x.slots.getD j []).map (res.2.2.getD j id)
      ⌜args = [pSkelEnc, pPieces, pSides, pOtns, x.srcFA, x.srcFR0, x.srcFR1, hp, pOut] ∧
        hp ≤ ret ∧ ret ≤ hp + space ∧
        pSphEnc + res.1.encode.length ≤ ret ∧
        hp + 16 ≤ ret ∧
        (∀ j < 8, liftedPtrs.getD j 0 + (x.slots.getD j []).length ≤ ret) ∧
        Assn.list pSphEnc res.1.encode *
          Assn.list (hp + 8) liftedPtrs *
          lhRunListArrAssn liftedPtrs lifted *
          (Assn.block hp 8 * Assn.block (hp + 16) 10 * Assn.block (hp + 26 + totSlots) 1 *
            pasteJunk) ≤ Assn.block hp (ret - hp)⌝ *
      Assn.list pSkelEnc x.B.encode *
      lhRunPieceMapsAssn x.piecePtrs x.pcs *
      Assn.list pPieces x.piecePtrs *
      Assn.list pSides (x.pcs.map fun pc => pc.2.2) *
      Assn.list pOtns x.otnPtrs *
      lhRunListArrAssn x.otnPtrs x.slots *
      Assn.list pSphEnc res.1.encode *
      Assn.list (hp + 8) liftedPtrs *
      lhRunListArrAssn liftedPtrs lifted *
      Assn.block hp 8 *
      Assn.block (hp + 16) 10 *
      Assn.block (hp + 26 + totSlots) 1 *
      Assn.free ret (hp + space + x.rem - ret) *
      Assn.list pOut [pSphEnc, res.2.1 0, res.2.1 32, hp + 8] *
      pasteJunk

end

private lemma lhRun_listArrAssn_contig (base : ℕ) (xs : List (List ℕ)) :
    Assn.list base xs.flatten =
      lhRunListArrAssn
        ((List.range xs.length).map fun j => base + (xs.take j).flatten.length) xs := by
  induction xs generalizing base with
  | nil => simp [lhRunListArrAssn]; rfl
  | cons a rest ih =>
    simp only [List.length_cons, List.flatten_cons, List.range_succ_eq_map, List.map_cons,
      List.map_map, List.take_zero, List.flatten_nil, List.length_nil, Nat.add_zero]
    rw [Assn.list_append, lhRunListArrAssn]
    congr 1
    rw [ih (base + a.length)]
    congr 1
    apply List.map_congr_left
    intro j _
    simp only [Function.comp_apply, List.take_succ_cons, List.flatten_cons, List.length_append]
    wr_omega

private lemma lhRun_lifted_take_flatten_len (slots : List (List ℕ)) (fs : List (ℕ → ℕ))
    (h8 : slots.length = 8) (j : ℕ) (hj : j < 8) :
    (((List.range 8).map fun k => (slots.getD k []).map (fs.getD k id)).take j).flatten.length =
      (slots.take j).flatten.length := by
  have hlen : ∀ k < 8, ((slots.getD k []).map (fs.getD k id)).length = (slots.getD k []).length :=
    fun _ _ => List.length_map _
  rw [List.length_flatten, List.length_flatten, ← List.map_take, List.take_range]
  have hmin : min j 8 = j := Nat.min_eq_left (by wr_omega)
  rw [hmin, List.map_map]
  have h1 : (List.range j).map ((List.length ∘ fun k => (slots.getD k []).map (fs.getD k id))) =
      (List.range j).map (fun k => (slots.getD k []).length) := by
    apply List.map_congr_left; intro k hk
    simp only [Function.comp_apply, List.length_map]
  rw [h1]
  have h2 : (slots.take j).map List.length = (List.range j).map (fun k => (slots.getD k []).length) := by
    apply List.ext_getElem (by simp [h8]; wr_omega)
    intro k hk1 hk2
    simp only [List.getElem_map, List.getElem_take, List.getElem_range]
    have hks : k < slots.length := by simp [h8] at hk1; wr_omega
    simp [List.getD_eq_getElem?_getD, hks]
  rw [h2]

set_option maxHeartbeats 600000 in
/-- Verification of `lhRunSphereSkelB`. -/
public theorem lhRunSphereSkelB_meets {w : ℕ} {p : Program} {fn packP pasteRingP : ℕ}
    (hfn : p.procs[fn]? = some (lhRunSphereSkelB packP pasteRingP))
    (hPack : Meets w p packP ((lhRunPackSphTrackSpec w).withCost fun x _ =>
      lhRunPackSphTrackCost x.srcFA x.srcFR0 x.srcFR1))
    (hPaste : Meets w p pasteRingP ((lhRunPasteRingSpec w).withCost fun x _ =>
      lhRunPasteRingCost x)) :
    Meets w p fn ((lhRunSphereSkelBSpec w).withCost fun x _ =>
      lhRunSphSkelBCost x.B x.pcs x.srcFA x.srcFR0 x.srcFR1) := by
  sep_enter x with hVal
  rcases x with ⟨B, pcs, slots, srcFA, srcFR0, srcFR1, piecePtrs, otnPtrs, rem⟩
  obtain ⟨hP8, hS8, hPP8, hOP8, hPcsFst, hSlotLens, hPasteVal, hB32, hSlotLe, hPPFit, hOFit,
    hBFit, hpP, hpS, hpO, hhpFit, hpOut, hTotFit, hw32⟩ := hVal
  change pcs.length = 8 at hP8
  dsimp only [lhRunSphSkelBCost, lhRunSphSkelBSpace] at *
  wr_set totSlots := 4 * srcFA + 2 * srcFR0 + 2 * srcFR1
  wr_set pSpace := lhRunPasteRingSpace B pcs
  wr_set space := 27 + totSlots + pSpace
  have hhpFitRaw : hp + (27 + (4 * srcFA + 2 * srcFR0 + 2 * srcFR1) + pSpace) + rem < 2 ^ w :=
    hhpFit
  have hflatLen : slots.flatten.length = totSlots := by
    rw [List.length_flatten, hSlotLens]; simp only [List.sum_cons, List.sum_nil, totSlots]; wr_omega
  sep_apply (show Assn.free hp (space + rem) =
      Assn.free hp 8 * Assn.free (hp + 8) 8 *
      Assn.free (hp + 16) (10 + totSlots) *
      Assn.free (hp + 26 + totSlots) 1 *
      Assn.free (hp + 27 + totSlots) (pSpace + rem) by
    calc Assn.free hp (space + rem)
        = Assn.free hp (8 + (8 + ((10 + totSlots) + (1 + (pSpace + rem))))) := by
            congr 1; dsimp only [space]; wr_omega
      _ = Assn.free hp 8 *
            Assn.free (hp + 8) (8 + ((10 + totSlots) + (1 + (pSpace + rem)))) :=
            lhRunSph_free_peel hp 8 _
      _ = Assn.free hp 8 *
            (Assn.free (hp + 8) 8 *
              Assn.free (hp + 16) ((10 + totSlots) + (1 + (pSpace + rem)))) := by
            rw [lhRunSph_free_peel (hp + 8) 8 _, show hp + 8 + 8 = hp + 16 by wr_omega]
      _ = Assn.free hp 8 *
            (Assn.free (hp + 8) 8 *
              (Assn.free (hp + 16) (10 + totSlots) *
                Assn.free (hp + 26 + totSlots) (1 + (pSpace + rem)))) := by
            rw [lhRunSph_free_peel (hp + 16) (10 + totSlots) _,
              show hp + 16 + (10 + totSlots) = hp + 26 + totSlots by wr_omega]
      _ = Assn.free hp 8 *
            (Assn.free (hp + 8) 8 *
              (Assn.free (hp + 16) (10 + totSlots) *
                (Assn.free (hp + 26 + totSlots) 1 *
                  Assn.free (hp + 27 + totSlots) (pSpace + rem)))) := by
            rw [lhRunSph_free_peel (hp + 26 + totSlots) 1 _,
              show hp + 26 + totSlots + 1 = hp + 27 + totSlots by wr_omega]
      _ = _ := by ac_rfl)
  sep_step; sep_step; sep_step; sep_step; sep_step; sep_step
  have hPackTrFit : pTrack + (10 + (4 * srcFA + 2 * srcFR0 + 2 * srcFR1)) < 2 ^ w := by wr_omega
  sep_step from (⟨slots, srcFA, srcFR0, srcFR1, otnPtrs⟩ : LhRunPackSphTrackInput)
  have hPcsFstEq : (pcs.map fun pc => pc.1) ++ [0, 32] ++ slots.flatten =
      [2, 6, 10, 14, 18, 22, 26, 30, 0, 32] ++ slots.flatten := by
    rw [hPcsFst]; rfl
  sep_apply (show Assn.list (hp + 16) ([2, 6, 10, 14, 18, 22, 26, 30, 0, 32] ++ slots.flatten) =
      Assn.list (hp + 16) ((pcs.map fun pc => pc.1) ++ [0, 32] ++ slots.flatten) by
    rw [hPcsFstEq])
  have hPcsLeB : ∀ pc ∈ pcs, pc.1 ≤ B.F := by
    intro pc hpc
    have hmem : pc.1 ∈ [2, 6, 10, 14, 18, 22, 26, 30] := by
      rw [← hPcsFst]; exact List.mem_map.mpr ⟨pc, hpc, rfl⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem; wr_omega
  have hExtLeB : ∀ z ∈ ([0, 32] : List ℕ), z ≤ B.F := by
    intro z hz; simp only [List.mem_cons, List.not_mem_nil, or_false] at hz; wr_omega
  have hTrackLen : lhRunPasteTrackLen pcs [0, 32] slots = 10 + totSlots := by
    unfold lhRunPasteTrackLen; rw [hP8, hflatLen]; simp
  have hPasteTrFit : pTrack + lhRunPasteTrackLen pcs [0, 32] slots < 2 ^ w := by
    rw [hTrackLen]; dsimp only [totSlots]; wr_omega
  have hPasteHpFit : pOutPtr + 1 + lhRunPasteRingSpace B pcs + rem < 2 ^ w := by
    dsimp only [pSpace] at hhpFitRaw; wr_omega
  have hSlotLe' : ∀ i (hi : i < pcs.length), ∀ z ∈ slots.getD i [], z ≤ (pcs[i]'hi).2.1.F :=
    fun i hi => hSlotLe i (by wr_omega)
  have hPPFit' : ∀ i (hi : i < pcs.length),
      piecePtrs.getD i 0 + 1 + 4 * (pcs[i]'hi).2.1.F < 2 ^ w :=
    fun i hi => hPPFit i (by wr_omega)
  sep_step from (⟨B, pcs, [0, 32], slots, piecePtrs, rem⟩ : LhRunPasteRingInput)
  have hhp2_lo : pOutPtr + 1 ≤ hp2 := by assumption
  have hhp2_hi : hp2 ≤ pOutPtr + 1 + lhRunPasteRingSpace B pcs := by assumption
  have hhp2_hi' : hp2 ≤ hp + lhRunSphSkelBSpace B pcs srcFA srcFR0 srcFR1 := by
    dsimp only [lhRunSphSkelBSpace, pSpace, totSlots] at *; wr_omega
  wr_set res := letterPasteRingDet B pcs
  wr_set lifted := (List.range 8).map fun j => (slots.getD j []).map (res.2.2.getD j id)
  wr_set liftedPtrs := (List.range 8).map fun j => hp + 26 + (slots.take j).flatten.length
  have hLiftedPtrsPack : ((List.range 8).map fun j => pTrack + 10 + (slots.take j).flatten.length) =
      liftedPtrs := by
    apply List.map_congr_left; intro j _; wr_omega
  sep_apply (show Assn.list (hp + 8)
        ((List.range 8).map fun j => pTrack + 10 + (slots.take j).flatten.length) =
      Assn.list (hp + 8) liftedPtrs by rw [hLiftedPtrsPack])
  have hTrackBuf : lhRunPasteTrackBuf B pcs [0, 32] slots pcs.length =
      (pcs.map fun pc => res.2.1 pc.1) ++ [res.2.1 0, res.2.1 32] ++ lifted.flatten := by
    unfold lhRunPasteTrackBuf lhRunPasteTrackActive
    have hdrop : slots.drop pcs.length = [] := List.drop_eq_nil_of_le (by rw [hS8, hP8])
    rw [hdrop, List.flatten_nil, List.append_nil]
    have hpref : lhRunPastePref B pcs pcs.length = res := by
      simp [lhRunPastePref, letterPasteRingDet, res]
    rw [hpref, hP8]
    simp only [List.map_cons, List.map_nil, lifted, List.flatMap]
  have hTrackLen8 : (pcs.map fun pc => res.2.1 pc.1).length = 8 := by simp [hP8]
  have hLiftedFlatLen : lifted.flatten.length = totSlots := by
    rw [List.length_flatten, ← hflatLen, List.length_flatten]
    have hEq : lifted.map List.length = slots.map List.length := by
      apply List.ext_getElem (by simp [lifted, hS8])
      intro k hk1 hk2
      have hk8 : k < 8 := by simp [lifted] at hk1; exact hk1
      simp only [List.getElem_map, lifted, List.getElem_range, List.length_map,
        List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by wr_omega : k < slots.length),
        Option.getD_some]
    rw [hEq]
  have hLiftedPtrsEq : liftedPtrs =
      (List.range lifted.length).map fun j => (hp + 26) + (lifted.take j).flatten.length := by
    have hL8 : lifted.length = 8 := by simp [lifted]
    rw [hL8]
    apply List.map_congr_left; intro j hj
    have hj8 : j < 8 := List.mem_range.mp hj
    rw [lhRun_lifted_take_flatten_len slots res.2.2 hS8 j hj8]
  have hLiftedAssn : Assn.list (hp + 26) lifted.flatten = lhRunListArrAssn liftedPtrs lifted := by
    rw [lhRun_listArrAssn_contig, ← hLiftedPtrsEq]
  sep_apply (show Assn.list (hp + 16) (lhRunPasteTrackBuf B pcs [0, 32] slots pcs.length) =
      Assn.list (hp + 16) (pcs.map fun pc => res.2.1 pc.1) *
      Assn.list (hp + 24) [res.2.1 0, res.2.1 32] *
      lhRunListArrAssn liftedPtrs lifted by
    rw [hTrackBuf, List.append_assoc, Assn.list_append, Assn.list_append, hTrackLen8]
    rw [show hp + 16 + 8 = hp + 24 by wr_omega,
      show hp + 24 + [res.2.1 0, res.2.1 32].length = hp + 26 by simp, hLiftedAssn]
    ac_rfl)
  sep_apply (show Assn.free pOut 4 = Assn.list pOut [0, 0, 0, 0] by rfl)
  sep_step; sep_step; sep_step
  have hpSphEq : pSphEnc = pFinal := by simpa using hpSphEnc
  have hfOpenEq : fOpen = res.2.1 0 := by simpa using hfOpen
  have hfOutEq : fOut = res.2.1 32 := by
    have hidx : pTrack + 9 - (hp + 24) = 1 := by wr_omega
    simpa [hidx] using hfOut
  rw [hpSphEq] at *; rw [hfOpenEq] at *; rw [hfOutEq] at *
  sep_step; sep_step; sep_step; sep_step
  have hpOutListEq : (((([0, 0, 0, 0].set 0 pFinal).set 1 (res.2.1 0)).set 2 (res.2.1 32)).set 3 (hp + 8)) =
      [pFinal, res.2.1 0, res.2.1 32, hp + 8] := rfl
  sep_apply (show Assn.list pOut (((([0, 0, 0, 0].set 0 pFinal).set 1 (res.2.1 0)).set 2 (res.2.1 32)).set 3 (hp + 8)) =
      Assn.list pOut [pFinal, res.2.1 0, res.2.1 32, hp + 8] by rw [hpOutListEq])
  have hPasteBlk' : Assn.list pFinal res.1.encode * junk ≤
      Assn.block (hp + 27 + totSlots) (hp2 - (hp + 27 + totSlots)) := by
    have hhp1Eq : pOutPtr + 1 = hp + 27 + totSlots := by wr_omega
    rw [← hhp1Eq]; assumption
  have hBlkLens : Assn.list hp (slots.map List.length) ≤ Assn.block hp 8 :=
    Assn.list_le_block (by simp [hS8])
  have hBlkHdr : Assn.list (hp + 16) (pcs.map fun pc => res.2.1 pc.1) *
      Assn.list (hp + 24) [res.2.1 0, res.2.1 32] ≤ Assn.block (hp + 16) 10 := by
    have h3 : Assn.list (hp + 16) (pcs.map fun pc => res.2.1 pc.1) ≤ Assn.block (hp + 16) 8 :=
      Assn.list_le_block hTrackLen8
    have h4 : Assn.list (hp + 24) [res.2.1 0, res.2.1 32] ≤ Assn.block (hp + 24) 2 :=
      Assn.list_le_block rfl
    have h10 : Assn.block (hp + 16) 8 * Assn.block (hp + 24) 2 = Assn.block (hp + 16) 10 :=
      lhRunSph_block_add_eq (by wr_omega)
    rw [← h10]; gcongr
  have hBlkOutPtr : Assn.list (hp + 26 + totSlots) [pFinal] ≤ Assn.block (hp + 26 + totSlots) 1 :=
    Assn.list_le_block rfl
  have hjunk_le : Assn.list pFinal res.1.encode *
      Assn.list (hp + 8) liftedPtrs *
      lhRunListArrAssn liftedPtrs lifted *
      (Assn.block hp 8 * Assn.block (hp + 16) 10 * Assn.block (hp + 26 + totSlots) 1 * junk) ≤
      Assn.block hp (hp2 - hp) := by
    have h2 : Assn.list (hp + 8) liftedPtrs ≤ Assn.block (hp + 8) 8 :=
      Assn.list_le_block (by simp [liftedPtrs])
    have h5 : lhRunListArrAssn liftedPtrs lifted ≤ Assn.block (hp + 26) totSlots := by
      rw [← hLiftedAssn]; exact Assn.list_le_block hLiftedFlatLen
    have hall : Assn.block hp 8 * Assn.block (hp + 8) 8 *
        Assn.block (hp + 16) 10 *
        Assn.block (hp + 26) totSlots * Assn.block (hp + 26 + totSlots) 1 *
        Assn.block (hp + 27 + totSlots) (hp2 - (hp + 27 + totSlots)) =
        Assn.block hp (hp2 - hp) := by
      rw [lhRunSph_block_add_eq (by wr_omega), lhRunSph_block_add_eq (by wr_omega),
        lhRunSph_block_add_eq (by wr_omega), lhRunSph_block_add_eq (by wr_omega),
        lhRunSph_block_add_eq (by wr_omega)]
      congr 1; wr_omega
    rw [← hall]
    calc _ = Assn.block hp 8 * Assn.list (hp + 8) liftedPtrs *
          Assn.block (hp + 16) 10 *
          lhRunListArrAssn liftedPtrs lifted *
          Assn.block (hp + 26 + totSlots) 1 *
          (Assn.list pFinal res.1.encode * junk) := by ac_rfl
      _ ≤ _ := by gcongr
  have hLiftedFit : ∀ j < 8, liftedPtrs.getD j 0 + (slots.getD j []).length ≤ hp2 := by
    intro j hj
    have hjL : j < liftedPtrs.length := by simp [liftedPtrs, hj]
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hjL, Option.getD_some]
    simp only [liftedPtrs, List.getElem_map, List.getElem_range]
    have htake : (slots.take j).flatten.length + (slots.getD j []).length ≤ slots.flatten.length := by
      have hjS : j < slots.length := by wr_omega
      have h1 : slots.take (j + 1) = slots.take j ++ [slots[j]'hjS] := List.take_succ_eq_append_getElem hjS
      have h2 : (slots.take (j + 1)).flatten.length ≤ slots.flatten.length := by
        conv_rhs => rw [← List.take_append_drop (j + 1) slots]
        rw [List.flatten_append, List.length_append]; wr_omega
      rw [h1, List.flatten_append, List.length_append, List.flatten_singleton] at h2
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hjS, Option.getD_some]; exact h2
    wr_omega
  have hRemEq : pOutPtr + 1 + pSpace + rem - hp2 = hp + space + rem - hp2 := by
    dsimp only [space]; wr_omega
  sep_apply hBlkLens
  sep_apply hBlkHdr
  sep_apply hBlkOutPtr
  sep_apply (show Assn.free hp2 (pOutPtr + 1 + pSpace + rem - hp2) =
      Assn.free hp2 (hp + space + rem - hp2) by rw [hRemEq])
  sep_step
  dsimp only [lhRunPasteRingCost, lhRunPackSphTrackCost, lhRunSphSkelBCost, lhRunSphSkelBSpace] at *
  rw [hP8, hTrackLen]
  dsimp only [totSlots]
  sep_entail

end MinorDecomp
